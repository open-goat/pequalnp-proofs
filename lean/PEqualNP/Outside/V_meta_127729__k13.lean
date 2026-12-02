import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127729__k13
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

def A : Nat := 0xcccccccc
def B : Nat := 0xaa000000aa
def C : Nat := 0xcc00000000
def D : Nat := 0xa0a00000a0a
def E : Nat := 0xc0c00000000
def F : Nat := 0xccc00000000
def G : Nat := 0x22220000aaaa
def H : Nat := 0x33cc0000ff00
def I : Nat := 0x3c3c0000f0f0
def J : Nat := 0x444400000000
def K : Nat := 0x44cc00000000
def L : Nat := 0x4c4c00000000
def M : Nat := 0x66660000aaaa
def N : Nat := 0x888800000000
def O : Nat := 0xaaaa0000aaaa
def P : Nat := 0xaeee0000aaaa
def Q : Nat := 0xc0c000000000
def R : Nat := 0xc4c400000000
def S : Nat := 0xcc0000000000
def T : Nat := 0xcc4400000000
def U : Nat := 0xcccc00000000
def V : Nat := 0xccee000000aa
def X : Nat := 0xccfc000000f0
def Y : Nat := 0xcece00000a0a
def Z : Nat := 0xceee00000aaa
def AA : Nat := 0xcfcc00000f00
def AB : Nat := 0xecec0000a0a0
def AC : Nat := 0xeecc0000aa00
def AD : Nat := 0xeeee0000aaaa
def AE : Nat := 0xf0f00000f0f0
def AF : Nat := 0xfccc0000f000
def AG : Nat := 0xfcfc0000f0f0
def AH : Nat := 0xff000000ff00
def AI : Nat := 0xffcc0000ff00
def AJ : Nat := 0xfff00000fff0
def AK : Nat := 0xa000a000a000a
def AL : Nat := 0xc000c00000000
def AM : Nat := 0xc000c000c000c
def AN : Nat := 0x22002200aa00aa
def AO : Nat := 0x88008800000000
def AP : Nat := 0x88008800880088
def AQ : Nat := 0xaa002200aa00aa
def AR : Nat := 0xaa008800aa0000
def AS : Nat := 0xaa00aa00aa00aa
def AT : Nat := 0xaa00aaaaaaaaaa
def AU : Nat := 0xaa22aa00aaaaaa
def AV : Nat := 0xaa88aa00aa00aa
def AW : Nat := 0xaaccee00aa00aa
def AX : Nat := 0xcc00cc00000000
def AY : Nat := 0xcc00cc00cc00cc
def AZ : Nat := 0xee00ee00aa00aa
def BA : Nat := 0xf000f000f000f0
def BB : Nat := 0xf000fc00f000f0
def BC : Nat := 0xf0ccfc00f000f0
def BD : Nat := 0xf800f800f000f0
def BE : Nat := 0xfa00fa00fa00fa
def BF : Nat := 0xfc00f800f000f0
def BG : Nat := 0xfc00fc00f000f0
def BH : Nat := 0xff00aa00ff00aa
def BI : Nat := 0xff00cc00ff0000
def BJ : Nat := 0xff00f000ff00f0
def BK : Nat := 0xff00fc00ff00f0
def BL : Nat := 0x20202020a0a0a0a
def BM : Nat := 0x404040404040404
def BN : Nat := 0x444044400000000
def BO : Nat := 0x808080800000000
def BP : Nat := 0x808080808080808
def BQ : Nat := 0xa000a000a000a00
def BR : Nat := 0xa0a0a0a0a0a0a0a
def BS : Nat := 0xa0a0a0aaaaaaaaa
def BT : Nat := 0xa0a2a2a0a0aaaaa
def BU : Nat := 0xa0a8a8a0a0a0a0a
def BV : Nat := 0xa0acece0a0a0a0a
def BW : Nat := 0xaaa0aaa0aaa0aaa
def BX : Nat := 0xc000c000c000c00
def BY : Nat := 0xc0c0c0c00000000
def BZ : Nat := 0xc0c0c0c0c0c0c0c
def CA : Nat := 0xccc0ccc00000000
def CB : Nat := 0xccc0ccc0ccc0ccc
def CC : Nat := 0xe0e0e0e0a0a0a0a
def CD : Nat := 0xeee0eee0aaa0aaa
def CE : Nat := 0xf000f000f000f00
def CF : Nat := 0xf00cfcc0f000f00
def CG : Nat := 0xf020f020f0a0f0a
def CH : Nat := 0xf0a0f0a0f0a0f0a
def CI : Nat := 0xf0c0f0c0f000f00
def CJ : Nat := 0xf0f000c0f0f0000
def CK : Nat := 0xf0f0a0a0f0f0a0a
def CL : Nat := 0xf0f0c0c0f0f0000
def CM : Nat := 0xf0f0f000f0f0f00
def CN : Nat := 0xf0f0f0f00000000
def CO : Nat := 0xfff0aaa0fff0aaa
def CP : Nat := 0xfff0ccc0fff0000
def CQ : Nat := 0x2222222222222222
def CR : Nat := 0x22222222aaaaaaaa
def CS : Nat := 0x22aa22aaaaaaaaaa
def CT : Nat := 0x2a2a2a2a2a2a2a2a
def CU : Nat := 0x2a2a2a2aaaaaaaaa
def CV : Nat := 0x3030303030303030
def CW : Nat := 0x30303030f0f0f0f0
def CX : Nat := 0x30307070f0f0f0f0
def CY : Nat := 0x30f030f030f030f0
def CZ : Nat := 0x3232323232323232
def DA : Nat := 0x32323232fafafafa
def DB : Nat := 0x3300330033003300
def DC : Nat := 0x33003300ff00ff00
def DD : Nat := 0x33007700ff00ff00
def DE : Nat := 0x33223322ffaaffaa
def DF : Nat := 0x33303330fff0fff0
def DG : Nat := 0x33330022ffff00aa
def DH : Nat := 0x33330222ffff0aaa
def DI : Nat := 0x33332020ffffa0a0
def DJ : Nat := 0x33332222ffffaaaa
def DK : Nat := 0x33333030fffff0f0
def DL : Nat := 0x33333222fffffaaa
def DM : Nat := 0x33333300ffffff00
def DN : Nat := 0x33336c6cffffa0a0
def DO : Nat := 0x33cc33ccff00ff00
def DP : Nat := 0x33ff22aaffffaaaa
def DQ : Nat := 0x3c3c3c3cf0f0f0f0
def DR : Nat := 0x3f3f2a2affffaaaa
def DS : Nat := 0x4444444400000000
def DT : Nat := 0x4444444444444444
def DU : Nat := 0x444444cc00000000
def DV : Nat := 0x44444c4c00000000
def DW : Nat := 0x4444c4c400000000
def DX : Nat := 0x4444cc4400000000
def DY : Nat := 0x444c444c00000000
def DZ : Nat := 0x44c444c400000000
def EA : Nat := 0x44cc44cc00000000
def EB : Nat := 0x44ee44ee00aa00aa
def EC : Nat := 0x4c444c4400000000
def ED : Nat := 0x4c4c4c4c00000000
def EE : Nat := 0x4c4c4c4c4c4c4c4c
def EF : Nat := 0x5050505050505050
def EG : Nat := 0x5444544450005000
def EH : Nat := 0x5454545450505050
def EI : Nat := 0x5500550055005500
def EJ : Nat := 0x5555000055550000
def EK : Nat := 0x5555444455550000
def EL : Nat := 0x555f444c555f0000
def EM : Nat := 0x55ff00aa55ff00aa
def EN : Nat := 0x55ff44cc55ff0000
def EO : Nat := 0x575700005f5f0000
def EP : Nat := 0x5f554c445f550000
def EQ : Nat := 0x5f5f4c4c5f5f0000
def ER : Nat := 0x66666666aaaaaaaa
def ES : Nat := 0x77770000ffff0000
def ET : Nat := 0x77772222ffffaaaa
def EU : Nat := 0x77776464ffffa0a0
def EV : Nat := 0x8888888800000000
def EW : Nat := 0x8888888888888888
def EX : Nat := 0x888888aa000000aa
def EY : Nat := 0x88888a8a00000a0a
def EZ : Nat := 0x8888a8a80000a0a0
def FA : Nat := 0x88a888a800a000a0
def FB : Nat := 0x88aa88aa00aa00aa
def FC : Nat := 0x88aaccee00aa00aa
def FD : Nat := 0x88cc88cc00000000
def FE : Nat := 0x8a8a8a8a0a0a0a0a
def FF : Nat := 0x8c8c8c8c00000000
def FG : Nat := 0xa0a0a0a0a0a0a0a0
def FH : Nat := 0xa0a0a2a2a0a0aaaa
def FI : Nat := 0xa0a0a8a8a0a0a0a0
def FJ : Nat := 0xa0a0ececa0a0a0a0
def FK : Nat := 0xa0aaa0aaa0aaa0aa
def FL : Nat := 0xa0aaeceea0aaa0aa
def FM : Nat := 0xa2a2a2a2a2a2a2a2
def FN : Nat := 0xa2a2a2a2aaaaaaaa
def FO : Nat := 0xa8a8a8a8a0a0a0a0
def FP : Nat := 0xa8a8a8a8a8a8a8a8
def FQ : Nat := 0xa8a8ececa0a0a0a0
def FR : Nat := 0xaa00aa00aa00aa00
def FS : Nat := 0xaa00aa22aa00aaaa
def FT : Nat := 0xaa00aa88aa00aa00
def FU : Nat := 0xaa00eeccaa00aa00
def FV : Nat := 0xaa0aaa0aaa0aaa0a
def FW : Nat := 0xaa22aa22aaaaaaaa
def FX : Nat := 0xaa88aa88aa00aa00
def FY : Nat := 0xaaa0aaa0aaa0aaa0
def FZ : Nat := 0xaaa0eeecaaa0aaa0
def GA : Nat := 0xaaa8aaa8aaa0aaa0
def GB : Nat := 0xaaaa00aaaaaa00aa
def GC : Nat := 0xaaaa0a0aaaaa0a0a
def GD : Nat := 0xaaaa2222aaaaaaaa
def GE : Nat := 0xaaaa22aaaaaaaaaa
def GF : Nat := 0xaaaa8888aaaa0000
def GG : Nat := 0xaaaaa0a0aaaaa0a0
def GH : Nat := 0xaaaaa8a8aaaaa0a0
def GI : Nat := 0xaaaaaa00aaaaaa00
def GJ : Nat := 0xaaaaaaaaaaaaaaaa
def GK : Nat := 0xaaaaffaaaaaaffaa
def GM : Nat := 0xae00ae00ae00ae00
def GN : Nat := 0xaeaeaeaeaeaeaeae
def GO : Nat := 0xaeeeaeeeaaaaaaaa
def GP : Nat := 0xb0b0b0b0b0b0b0b0
def GQ : Nat := 0xbbaabbaaffaaffaa
def GR : Nat := 0xbbbbaaaaffffaaaa
def GS : Nat := 0xc0c0c0c000000000
def GT : Nat := 0xc0c0c0c0c0c0c0c0
def GU : Nat := 0xc0c0c4c400000000
def GV : Nat := 0xc0ccc0cc00000000
def GW : Nat := 0xc444c44400000000
def GX : Nat := 0xc4c4c4c400000000
def GY : Nat := 0xc4c4c4c4c4c4c4c4
def GZ : Nat := 0xc8c8c8c800000000
def HA : Nat := 0xcc00cc0000000000
def HB : Nat := 0xcc00cc00cc00cc00
def HC : Nat := 0xcc00cc4400000000
def HD : Nat := 0xcc0ccc0c00000000
def HE : Nat := 0xcc44cc4400000000
def HF : Nat := 0xcc44cc44cc44cc44
def HG : Nat := 0xcc88cc8800000000
def HH : Nat := 0xccc0ccc000000000
def HI : Nat := 0xccc0ccc0ccc0ccc0
def HJ : Nat := 0xccc4ccc400000000
def HK : Nat := 0xcccc008800000000
def HL : Nat := 0xcccc00c000000000
def HM : Nat := 0xcccc00cc00000000
def HN : Nat := 0xcccc088800000000
def HO : Nat := 0xcccc0c0c00000000
def HP : Nat := 0xcccc808000000000
def HQ : Nat := 0xcccc888800000000
def HR : Nat := 0xcccc8888cccc0000
def HS : Nat := 0xccccc0c000000000
def HT : Nat := 0xccccc4c400000000
def HU : Nat := 0xccccc88800000000
def HV : Nat := 0xcccccc0000000000
def HW : Nat := 0xcccccc4400000000
def HX : Nat := 0xccccccc000000000
def HY : Nat := 0xcccccccc00000000
def HZ : Nat := 0xcccccccccccccccc
def IA : Nat := 0xccccfcfc0000f0f0
def IB : Nat := 0xccccffcc0000ff00
def IC : Nat := 0xcceeccee00aa00aa
def ID : Nat := 0xccfc88a800f000a0
def IE : Nat := 0xccfcccfc00f000f0
def IF : Nat := 0xccff88aa00ff00aa
def IG : Nat := 0xcececece0a0a0a0a
def IH : Nat := 0xceeeceee0aaa0aaa
def II : Nat := 0xcfcc8a880f000a00
def IJ : Nat := 0xcfcccfcc0f000f00
def IK : Nat := 0xcfcf8a8a0f0f0a0a
def IL : Nat := 0xdcdcdcdc50505050
def IM : Nat := 0xdcdcdcdcdcdcdcdc
def IN : Nat := 0xddccddcc55005500
def IO : Nat := 0xe0e0e0e0e0e0e0e0
def IP : Nat := 0xeaeaeaeaeaeaeaea
def IQ : Nat := 0xececececa0a0a0a0
def IR : Nat := 0xecececececececec
def IS : Nat := 0xeecceeccaa00aa00
def IT : Nat := 0xeeeecceeaaaa00aa
def IU : Nat := 0xeeeeeeeeaaaaaaaa
def IV : Nat := 0xeeeeeeeeeeeeeeee
def IW : Nat := 0xf000f000f000f000
def IX : Nat := 0xf000f030f000f0f0
def IY : Nat := 0xf000fcccf000f000
def IZ : Nat := 0xf030f030f0f0f0f0
def JA : Nat := 0xf0a0f0a0f0a0f0a0
def JB : Nat := 0xf0f03030f0f0f0f0
def JC : Nat := 0xf0f03c3cf0f0f0f0
def JD : Nat := 0xf0f0c0c0f0f00000
def JE : Nat := 0xf0f0f030f0f0f0f0
def JF : Nat := 0xf0f0f0f0f0f0f0f0
def JG : Nat := 0xf0f0f0fcf0f0f0f0
def JH : Nat := 0xf0f0fcfcf0f0f0f0
def JI : Nat := 0xf0f0fff0f0f0fff0
def JJ : Nat := 0xf0f0fffcf0f0fff0
def JK : Nat := 0xf0f8f0f8f0f0f0f0
def JL : Nat := 0xf0faf0faf0faf0fa
def JM : Nat := 0xf0fcf0fcf0f0f0f0
def JN : Nat := 0xf0ffc0ccf0ff0000
def JO : Nat := 0xf0fff0fcf0fff0f0
def JP : Nat := 0xf2f2f2f2f2f2f2f2
def JQ : Nat := 0xf2f2f2f2fafafafa
def JR : Nat := 0xf300f300f300f300
def JS : Nat := 0xf3f0f3f0fff0fff0
def JT : Nat := 0xf3f3a2a2ffffaaaa
def JU : Nat := 0xf444f444f000f000
def JV : Nat := 0xf4f4f4f4f0f0f0f0
def JW : Nat := 0xf4f4f4f4f4f4f4f4
def JX : Nat := 0xf500f500f500f500
def JY : Nat := 0xf5f0f5f0f5f0f5f0
def JZ : Nat := 0xf5f5c4c4f5f50000
def KA : Nat := 0xf700f700f700f700
def KB : Nat := 0xf8f8f8f8f0f0f0f0
def KC : Nat := 0xfa00fa00fa00fa00
def KD : Nat := 0xfaaafaaafaaafaaa
def KE : Nat := 0xfaf0faf0faf0faf0
def KF : Nat := 0xfafafafafafafafa
def KG : Nat := 0xfc00f800f000f000
def KH : Nat := 0xfc00fc00f000f000
def KI : Nat := 0xfccca888f000a000
def KJ : Nat := 0xfcccf888f000f000
def KK : Nat := 0xfcccfcccf000f000
def KL : Nat := 0xfcccfcccfcccfccc
def KM : Nat := 0xfcf0fcf0f0f0f0f0
def KN : Nat := 0xfcf0fcf0fcf0fcf0
def KO : Nat := 0xfcfca8a8f0f0a0a0
def KP : Nat := 0xfcfcf8f8f0f0f0f0
def KQ : Nat := 0xfcfcfcfcf0f0f0f0
def KR : Nat := 0xfcfcfcfcfcfcfcfc
def KS : Nat := 0xff003300ff00ff00
def KT : Nat := 0xff0033ccff00ff00
def KU : Nat := 0xff00cc00ff000000
def KV : Nat := 0xff00ff00ff00ff00
def KW : Nat := 0xff00ff0cff00ff00
def KX : Nat := 0xff00ff88ff00ff00
def KY : Nat := 0xff00ffc0ff00ff00
def KZ : Nat := 0xff00ffccff00ff00
def LA : Nat := 0xff00fff0ff00fff0
def LB : Nat := 0xff02ff02ff0aff0a
def LC : Nat := 0xff0aff0aff0aff0a
def LD : Nat := 0xff0cff0cff00ff00
def LE : Nat := 0xff0fcc0cff0f0000
def LF : Nat := 0xff0fff0cff0fff00
def LG : Nat := 0xff22ff22ffaaffaa
def LH : Nat := 0xff30ff30fff0fff0
def LI : Nat := 0xff33aa22ffffaaaa
def LJ : Nat := 0xff33f030fffff0f0
def LK : Nat := 0xff44ff44ff00ff00
def LL : Nat := 0xff44ff44ff44ff44
def LM : Nat := 0xff50ff50ff50ff50
def LN : Nat := 0xff55cc44ff550000
def LO : Nat := 0xff88ff88ff00ff00
def LP : Nat := 0xffa0ffa0ffa0ffa0
def LQ : Nat := 0xffaaffaaffaaffaa
def LR : Nat := 0xffc0ffc0ff00ff00
def LS : Nat := 0xffc0ffc0ffc0ffc0
def LT : Nat := 0xffccaa88ff00aa00
def LU : Nat := 0xffccf0c0ff00f000
def LV : Nat := 0xffccff88ff00ff00
def LW : Nat := 0xffccffc0ff00ff00
def LX : Nat := 0xffccffccff00ff00
def LY : Nat := 0xfff03330fff0fff0
def LZ : Nat := 0xfff0ccc0fff00000
def MA : Nat := 0xfff0ff30fff0fff0
def MB : Nat := 0xfff0ffc0fff0ff00
def MC : Nat := 0xfff0fff0fff0fff0
def MD : Nat := 0xfffcfffcfff0fff0
def ME : Nat := 0xffff0000ffff0000
def MF : Nat := 0xffff0022ffff00aa
def MG : Nat := 0xffff0088ffff0000
def MH : Nat := 0xffff00aaffff00aa
def MI : Nat := 0xffff00ccffff0000
def MJ : Nat := 0xffff00f0ffff00f0
def MK : Nat := 0xffff0444ffff0000
def ML : Nat := 0xffff0808ffff0000
def MM : Nat := 0xffff0a0affff0a0a
def MN : Nat := 0xffff0aaaffff0aaa
def MO : Nat := 0xffff0c0cffff0000
def MP : Nat := 0xffff0cccffff0000
def MQ : Nat := 0xffff0f00ffff0f00
def MR : Nat := 0xffff2222ffffaaaa
def MS : Nat := 0xffff22aaffffaaaa
def MT : Nat := 0xffff2a2affffaaaa
def MU : Nat := 0xffff3030fffff0f0
def MV : Nat := 0xffff3300ffffff00
def MW : Nat := 0xffff3330fffffff0
def MX : Nat := 0xffff33ccffffff00
def MY : Nat := 0xffff3c3cfffff0f0
def MZ : Nat := 0xffff4444ffff0000
def NA : Nat := 0xffff44ccffff0000
def NB : Nat := 0xffff4c4cffff0000
def NC : Nat := 0xffff5444ffff5000
def ND : Nat := 0xffff8888ffff0000
def NE : Nat := 0xffff88aaffff00aa
def NF : Nat := 0xffff8a8affff0a0a
def NG : Nat := 0xffffa0a0ffffa0a0
def NH : Nat := 0xffffa0aaffffa0aa
def NI : Nat := 0xffffa2a2ffffaaaa
def NJ : Nat := 0xffffa8a8ffffa0a0
def NK : Nat := 0xffffaa00ffffaa00
def NL : Nat := 0xffffaa0affffaa0a
def NM : Nat := 0xffffaa22ffffaaaa
def NN : Nat := 0xffffaa88ffffaa00
def NO : Nat := 0xffffaaa0ffffaaa0
def NP : Nat := 0xffffaaaaffffaaaa
def NQ : Nat := 0xffffc0c0ffff0000
def NR : Nat := 0xffffc0ccffff0000
def NS : Nat := 0xffffc444ffff0000
def NT : Nat := 0xffffc4c4ffff0000
def NU : Nat := 0xffffcc00ffff0000
def NV : Nat := 0xffffcc0cffff0000
def NW : Nat := 0xffffcc44ffff0000
def NX : Nat := 0xffffccc0ffff0000
def NY : Nat := 0xffffccccffff0000
def NZ : Nat := 0xffffcceeffff00aa
def OA : Nat := 0xffffececffffa0a0
def OB : Nat := 0xfffff000fffff000
def OC : Nat := 0xfffff0f0fffff0f0
def OD : Nat := 0xfffffaaafffffaaa
def OE : Nat := 0xfffffcccfffff000
def OF : Nat := 0xfffffcfcfffff0f0
def OG : Nat := 0xffffff00ffffff00
def OH : Nat := 0xffffffccffffff00
def OI : Nat := 0xfffffff0fffffff0
def OJ : Nat := 0xffffffff00000000
def n0_T : Nat := 0x606060606060606
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8,16,32,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 63 2 6 64 65 0xfff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[KF,KR],[BR,BZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 2 = n0_d1.length := by decide +kernel
def n0_d2 := [[GJ,JF,KR],[BR,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 2) (nx := n0_x1) (hintWords 2 512 [2]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0xc6]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x666066606660666
def n1_R : List Nat := [0,1,2,3]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_s0 : SliceProp true n1_R n1_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n1_B n0_B n0_L (by decide +kernel)
def n1_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n1_s0
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,32,64,0x200,0x400]
def n1_QM : List Nat := [1,8,16,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := [0]
def n1_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4 : LevelN true n1_T 4 n1_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n1_cfg (LevelN_nil true n1_T 3) rfl rfl (by decide +kernel)
def n1_x4 := toC16 n1_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len4 : 1 = n1_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 :=
  lowSearch n1_B n1_l4 (by decide +kernel)
def n2_T : Nat := 0x6a6a6a6a6a6a6a6a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,32,64]
def n2_QM : List Nat := [1,4,16,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[GJ,GT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 1 = n2_d1.length := by decide +kernel
def n2_d2 := [[GJ,GT,HZ],[GJ,GT],[BZ,GJ,HZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 1) (nx := n2_x1) (hintWords 2 512 [0]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 3 = n2_d2.length := by decide +kernel
def n2_d3 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 3) (nx := n2_x2) (hintWords 8 170 [0x5458]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0x6a006a006a006a
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n3_B n0_B n0_L (by decide +kernel)
def n3_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n3_s0
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,8,32,64]
def n3_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,1,2,3,4]
def n3_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0x6a6a6a006a6a6a
def n4_R : List Nat := [0,1,2,3,4]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s0 : SliceProp true n4_R n4_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n4_B n3_B n3_L (by decide +kernel)
def n4_Z : List SliceD := [(0xff00ff00,5,[0,1,2,4],false)]
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n4_s0
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,3,5,6,9,11,13,14,17,19,21,22],[0,2,4,7,8,10,12,15,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,8,32,64,0x200,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000]
def n4_QM : List Nat := [1,4,16,0x80,0x100,0x400,0x1000,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 4 4 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := [1,0,2,3]
def n4_d5 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l5 : LevelN true n4_T 5 n4_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55780]) n4_cfg (LevelN_nil true n4_T 4) rfl rfl (by decide +kernel)
def n4_x5 := toC16 n4_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len5 : 1 = n4_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 6 :=
  lowSearch n4_B n4_l5 (by decide +kernel)
def n5_T : Nat := 0x1818181818181818
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,16]
def n5_QM : List Nat := [1,2,4,32,64,0x80]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 63 2 6 64 65 0xfff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d2 := [[EW,IV,JF],[GJ,HZ,JP],[GJ,GP,HZ],[GJ,IR,JF],[CT,HZ,JF],[FP,HZ,JF],[CZ,GJ,JF],[BR,EF,HZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2 : LevelN true n5_T 2 n5_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 8 = n5_d2.length := by decide +kernel
def n5_d3 := [[EW,GJ,HZ,JF],[GJ,HZ,IV,JF],[CQ,GJ,HZ,JF],[FG,GJ,HZ,JF],[GJ,HZ,JF,KF],[BR,GJ,HZ,JF],[CV,GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3 : LevelN true n5_T 3 n5_d3 :=
  levelStep_fast (nl := 8) (nx := n5_x2) (hintWords 16 128 [0xf76dc3a100]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 7 = n5_d3.length := by decide +kernel
def n5_d4 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 7) (nx := n5_x3) (hintWords 16 128 [0x6cbad5439210]) n5_cfg n5_l3 n5_len3 rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0x780078007800780
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n6_B n5_B n5_L (by decide +kernel)
def n6_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [0x80,0x100,0x200,0x400]
def n6_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]
def n6_d5 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l5 : LevelN true n6_T 5 n6_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xcba98765432100000000000000000]) n6_cfg (LevelN_nil true n6_T 4) rfl rfl (by decide +kernel)
def n6_x5 := toC16 n6_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len5 : 1 = n6_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 6 :=
  lowSearch n6_B n6_l5 (by decide +kernel)
def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,32,0x80]
def n7_QM : List Nat := [1,2,16,64]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d2 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2 : LevelN true n7_T 2 n7_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 1 = n7_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 :=
  lowSearch n7_B n7_l2 (by decide +kernel)
def n8_T : Nat := 0xaac0aac0aac0aac0
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n8_B n7_B n7_L (by decide +kernel)
def n8_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n8_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0]
def n8_d3 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)
def n9_T : Nat := 0x2e2e2e2e2e2e2e2e
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,32]
def n9_QM : List Nat := [1,16,64,0x80]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d2 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2 : LevelN true n9_T 2 n9_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)
def n10_T : Nat := 0x3ca03ca03ca03ca
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n10_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n10_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s2 : SliceProp true n10_R n10_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n10_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s3 : SliceProp true n10_R n10_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n10_B n7_B n7_L (by decide +kernel)
def n10_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false),(0xff,3,[1,0,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n10_s0
  · exact n10_s1
  · exact n10_s2
  · exact n10_s3
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,64,0x80,0x100,0x200]
def n10_QM : List Nat := [1,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [3,0,1,2,4,5,6,7,8]
def n10_d5 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5 : LevelN true n10_T 5 n10_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x2181276215410333020333010303]) n10_cfg (LevelN_nil true n10_T 4) rfl rfl (by decide +kernel)
def n10_x5 := toC16 n10_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len5 : 1 = n10_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 6 :=
  lowSearch n10_B n10_l5 (by decide +kernel)
def n11_T : Nat := 0xacccacccacccaccc
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n11_B n7_B n7_L (by decide +kernel)
def n11_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n11_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0]
def n11_d3 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0x3fea2a003fea2a
def n12_R : List Nat := [0,1,2,3,4]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,6,14),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0xaaaaaaaa,4,[4,1,2,3],true) :=
  mkSlice (w := 1) n12_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s2 : SliceProp true n12_R n12_T (0x3030303,3,[0,4,3],false) :=
  mkSlice (w := 0) n12_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s3 : SliceProp true n12_R n12_T (0xffff,4,[3,0,1,2],false) :=
  mkSlice (w := 0) n12_B n11_B n11_L (by decide +kernel)
def n12_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,4,[4,1,2,3],true),(0x3030303,3,[0,4,3],false),(0xffff,4,[3,0,1,2],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n12_s0
  · exact n12_s1
  · exact n12_s2
  · exact n12_s3
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,3,5,9,11,13,14,15,16,17,18,19,20,21],[0,2,4,6,7,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,32,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n12_QM : List Nat := [1,4,16,64,0x80,0x100,0x400,0x1000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 15 15 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [2,0,4,1,3,5,6,7,8,9,10,11,12,13,14]
def n12_d6 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l6 : LevelN true n12_T 6 n12_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x1ed112c1b2a212918272625223332044401040404020402]) n12_cfg (LevelN_nil true n12_T 5) rfl rfl (by decide +kernel)
def n12_x6 := toC16 n12_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len6 : 1 = n12_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 7 :=
  lowSearch n12_B n12_l6 (by decide +kernel)
def n13_T : Nat := 0xaea0aea0aea0aea
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n13_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d3 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x2c2c2c2c2c2c2c2c
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32]
def n14_QM : List Nat := [1,2,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[HZ,IO],[IM,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2 := [[HZ,IV,JF],[CQ,HZ,JF],[FG,HZ,JF],[EF,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 512 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 256 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x6a206a206a206a2
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n15_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n15_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n15_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n0_B n0_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,1,2)]),(1,[]),(0,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(3,[]),(2,[]),(3,[(1,0,2)]),(1,[(1,0,1)]),(1,[(2,0,1),(2,2,3)]),(3,[(2,0,2)]),(3,[(2,1,2),(2,0,2)]),(2,[(2,0,1)]),(3,[(2,0,2),(2,1,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(1,1,3)]),(1,[(3,0,2)]),(1,[(1,1,2)]),(2,[(0,0,2)]),(1,[(3,1,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[1,5,7,9,10],[0,2,3,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,32,0x80,0x200,0x400]
def n15_QM : List Nat := [1,4,8,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 20 20 2047 5 11 2048 0x100200400801 0x7fffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [2,6,1,5,0,9,4,10,12,19,11,3,14,13,8,16,15,17,18,7]
def n15_d2 := [[BZ,GN,JX],[BZ,FM,JX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [11]) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3 := [[BQ,BZ,GJ,KV],[BR,BZ,GJ,LC],[BR,BZ,GJ,JX],[BZ,GJ,JX,KV],[BZ,GJ,JX],[BR,BZ,GN,KV],[BR,BZ,FM,KV],[BZ,CE,FR,GJ],[BZ,GJ,JY,KV],[BZ,GJ,JF,KA],[BZ,GJ,GM,JF],[BM,FM,JF,KV],[BZ,CE,GJ,JR],[BZ,FK,GJ,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 32 102 [0x4d5b462eb45ad29]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 14 = n15_d3.length := by decide +kernel
def n15_d4 := [[GJ,HZ,JF,KC,KV],[BQ,GJ,HZ,JF,KV],[BR,GJ,HZ,JF,LC],[BR,GJ,HZ,JF,JX],[GJ,HZ,JF,JX,KV],[GJ,HZ,JF,JX],[BR,BZ,GJ,KV],[BR,CE,GJ,HZ,KV],[GJ,HZ,JF,KE,KV],[BZ,FR,GJ,JF,KV],[CE,FR,GJ,HZ,JF],[GJ,HZ,JF,JY,KV],[BZ,EI,GJ,JF,KV],[BP,BZ,GJ,JF,KV],[BZ,GJ,GN,JF,KV],[BM,BZ,GJ,JF,KV],[BZ,FM,GJ,JF,KV],[BX,BZ,GJ,JF,KV],[BZ,GJ,JF,JR,KV],[BZ,CE,GJ,KV],[FK,GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 14) (nx := n15_x3) (hintWords 64 85 [0x2101b00685480004080101245a0437df1007810d974020c19c25c6c26d418f28234d69961759550318105830924930a5ca296155254242]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 21 = n15_d4.length := by decide +kernel
def n15_d5 := [[GJ,HZ,JF,KF,KV],[BR,GJ,HZ,JF,KV],[FR,GJ,HZ,JF,KV],[EI,GJ,HZ,JF,KV],[BZ,GJ,JF,KV],[CE,GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 21) (nx := n15_x4) (hintWords 64 85 [0x208508609f09008108209e14539d38214508208655c18e04138515b19a18410428a1820866585c51455950821010440c60850940840420881881c2082082182,0x1451469c64d34c579b1851851530414e80825671800061a00007466861861a60009410419238a114c810142]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 6 = n15_d5.length := by decide +kernel
def n15_d6 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6 : LevelN true n15_T 6 n15_d6 :=
  levelStep_fast (nl := 6) (nx := n15_x5) (hintWords 32 102 [0x325298252843808421b94b63568608421]) n15_cfg n15_l5 n15_len5 rfl (by decide +kernel)
def n15_x6 := toC16 n15_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len6 : 1 = n15_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 :=
  lowSearch n15_B n15_l6 (by decide +kernel)
def n16_T : Nat := 0xacecacecacecacec
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n16_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := []
def n16_d3 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0xaefcaefcaefcaefc
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n17_B n7_B n7_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n17_s0
  · exact n17_s1
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n17_QM : List Nat := [1,2,0x100,0x1000,0x4000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,1]
def n17_d3 := [[EI,HZ,JF,KV],[GJ,JF,KR,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 2 = n17_d3.length := by decide +kernel
def n17_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 2) (nx := n17_x3) (hintWords 4 256 [0x78]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)
def n18_T : Nat := 0x1a1a1a1a1a1a1a1a
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,16]
def n18_QM : List Nat := [1,4,32,64,0x80]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 31 3 5 32 0x421 0x7fff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := []
def n18_d1 := [[GJ,GP],[IP,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1 : LevelN true n18_T 1 n18_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 2 = n18_d1.length := by decide +kernel
def n18_d2 := [[GJ,IV,JF],[DT,GJ,JF],[GJ,GT,JF],[CV,GJ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2 : LevelN true n18_T 2 n18_d2 :=
  levelStep_fast (nl := 2) (nx := n18_x1) (hintWords 2 512 [2]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 4 = n18_d2.length := by decide +kernel
def n18_d3 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 4) (nx := n18_x2) (hintWords 4 256 [0xe4]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)
def n19_T : Nat := 0x1e1e1e1e1e1e1e1e
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,16]
def n19_QM : List Nat := [1,32,64,0x80]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 15 4 4 16 0x1111 0xffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := []
def n19_d1 := [[IV,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1 : LevelN true n19_T 1 n19_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 1 = n19_d1.length := by decide +kernel
def n19_d2 := [[GJ,IV,JF],[IV,JF],[CQ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2 : LevelN true n19_T 2 n19_d2 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 512 [0]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 3 = n19_d2.length := by decide +kernel
def n19_d3 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 3) (nx := n19_x2) (hintWords 8 170 [0x5458]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)
def n20_T : Nat := 0x3ec03ec03ec03ec
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n20_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n20_B n14_B n14_L (by decide +kernel)
def n20_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n20_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,2,1,4,3,5]
def n20_d3 := [[GJ,JF,KL,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
def n20_d4 := [[GJ,HZ,IW,JF,KV],[GJ,HZ,JF,KV,MC],[BA,GJ,HZ,JF,KV],[CE,GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 1) (nx := n20_x3) (hintWords 8 170 [0xa09042cc1]) n20_cfg n20_l3 n20_len3 rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 4 = n20_d4.length := by decide +kernel
def n20_d5 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5 : LevelN true n20_T 5 n20_d5 :=
  levelStep_fast (nl := 4) (nx := n20_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)
def n21_T : Nat := 0xbcbcbcbcbcbcbcbc
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,16,32,0x80]
def n21_QM : List Nat := [1,2,64]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 7 5 3 8 0x1249 0x7fff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := []
def n21_d1 := [[EE,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1 : LevelN true n21_T 1 n21_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 1 = n21_d1.length := by decide +kernel
def n21_d2 := [[EW,HZ,JF],[DT,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2 : LevelN true n21_T 2 n21_d2 :=
  levelStep_fast (nl := 1) (nx := n21_x1) (hintWords 2 512 [1]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 2 = n21_d2.length := by decide +kernel
def n21_d3 := [[GJ,HZ,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 2) (nx := n21_x2) (hintWords 4 256 [0xe4]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0xbc00bc00bc00bc
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n22_B n0_B n0_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,16,32,0x80]
def n22_QM : List Nat := [1,2,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,3,4]
def n22_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x8bf08bf08bf08bf0
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n23_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n23_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n23_B n9_B n9_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n23_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,2,1,3,8,9,6,7,4,5]
def n23_d3 := [[GJ,HZ,KN,KV],[CY,GJ,HZ,KV],[GJ,HB,KN,KV],[CY,GJ,HB,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3 : LevelN true n23_T 3 n23_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x9898]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 4 = n23_d3.length := by decide +kernel
def n23_d4 := [[GJ,GT,HZ,JF,KV],[BZ,GJ,HZ,JF,KV],[GJ,HB,HZ,JF,KV],[GJ,HB,JF,KV],[DB,GJ,JF,KV],[GJ,HZ,IW,JF,KV],[CE,GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 4) (nx := n23_x3) (hintWords 16 128 [0x11100000dc11760ba763254]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 7 = n23_d4.length := by decide +kernel
def n23_d5 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5 : LevelN true n23_T 5 n23_d5 :=
  levelStep_fast (nl := 7) (nx := n23_x4) (hintWords 32 102 [0x2010bdc0081ac02c0a18821108421086200042]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 1 = n23_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 :=
  lowSearch n23_B n23_l5 (by decide +kernel)
def n24_T : Nat := 0x1e001e001e001e
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n0_B n0_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,16]
def n24_QM : List Nat := [1,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2,3,4]
def n24_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x11a200000]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0x1aaa1aaa1aaa1aaa
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n25_B n18_B n18_L (by decide +kernel)
def n25_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000]
def n25_QM : List Nat := [1,4,16,64,0x100,0x400,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,1,2,3,4]
def n25_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)
def n26_T : Nat := 0xbcccbcccbcccbccc
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n26_B n21_B n21_L (by decide +kernel)
def n26_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[2,3,6,7,10,11,12,13,15],[0,1,4,5,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n26_QM : List Nat := [1,2,16,32,0x100,0x200,0x4000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1,2,3,4]
def n26_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)
def n27_T : Nat := 0x8bf0f0f08bf0f0f0
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,26,27),(1,24,26),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n27_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n27_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n27_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n27_B n23_B n23_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[]),(3,[(0,1,3)]),(3,[(2,1,3)]),(3,[(3,1,3)]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[4,5,6,7,12,13,14,15,20,21,22,23,24,25,27,31],[0,1,2,3,8,9,10,11,16,17,18,19,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def n27_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x80000,0x4000000,0x10000000,0x20000000,0x40000000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 13 13 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [1,5,0,2,6,3,4,7,8,9,10,11,12]
def n27_d6 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6 : LevelN true n27_T 6 n27_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x555555555cba9555580706650505504032111112111111111210011]) n27_cfg (LevelN_nil true n27_T 5) rfl rfl (by decide +kernel)
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 1 = n27_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 7 :=
  lowSearch n27_B n27_l6 (by decide +kernel)
def n28_T : Nat := 0x1eee1eee1eee1eee
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n28_B n19_B n19_L (by decide +kernel)
def n28_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n28_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [1,0,2,3]
def n28_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55780]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)
def n29_T : Nat := 0x1eee00001eee
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n29_B n3_B n3_L (by decide +kernel)
def n29_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n29_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 10 10 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,3,4,5,6,7,8,9]
def n29_d5 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5 : LevelN true n29_T 5 n29_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x987654111320000000]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)
def n30_T : Nat := 0x2ac02ac02ac02ac0
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n30_B n14_B n14_L (by decide +kernel)
def n30_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n30_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,1,2]
def n30_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)
def n31_T : Nat := 0x3ececec03ececec
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n31_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n31_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n31_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n31_B n20_B n20_L (by decide +kernel)
def n31_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,4,2],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,5,6,7,10,11,13,14,15,18,19,21,22,23,24,25],[0,1,4,8,9,12,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n31_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 8 8 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,2,3,1,4,5,6,7]
def n31_d6 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6 : LevelN true n31_T 6 n31_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xdb6db6feb1b6d2492492492000000200000040]) n31_cfg (LevelN_nil true n31_T 5) rfl rfl (by decide +kernel)
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 1 = n31_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 :=
  lowSearch n31_B n31_l6 (by decide +kernel)
def n32_T : Nat := 0xbccc0000bccc
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n32_B n3_B n3_L (by decide +kernel)
def n32_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,6,7,10,11,12,13,15],[0,1,4,5,8,9,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n32_QM : List Nat := [1,2,16,32,0x100,0x200,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 10 10 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [1,0,2,3,4,5,6,7,8,9]
def n32_d5 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x9876540003211111111]) n32_cfg (LevelN_nil true n32_T 4) rfl rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)
def n33_T : Nat := 0xaac0eac0aac0eac0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,14,30)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n33_B n16_B n16_L (by decide +kernel)
def n33_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[6,7,9,11,13,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n33_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 1 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0]
def n33_d4 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0x788078807880788
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n18_B n18_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n34_QM : List Nat := [1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,1,2]
def n34_d4 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x6e606e606e606e6
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n35_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n35_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n35_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n35_B n0_B n0_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0xcccc,3,[3,0,2],true),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,1)]),(2,[]),(2,[(3,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,32,64,0x80,0x200,0x400]
def n35_QM : List Nat := [1,8,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,1,2,5,3,4,6]
def n35_d3 := [[CT,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [3]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4 := [[EW,GJ,HZ,JF,KV],[FG,GJ,HZ,JF,KV],[BR,GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 16 128 [0x6504821]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 3 = n35_d4.length := by decide +kernel
def n35_d5 := [[GJ,HZ,JF,KV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 3) (nx := n35_x4) (hintWords 16 128 [0x5020202c2b101019181217]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0x6aea6a006aea6a
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaaaaaa,4,[4,1,2,3],true) :=
  mkSlice (w := 1) n36_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n36_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n36_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n36_B n3_B n3_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaaaaaa,4,[4,1,2,3],true),(0xcccccccc,6,[0,2,3,4],false),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(3,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,3,5,6,9,11,13,14,15,17,19,21,22],[0,2,4,7,8,10,12,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,32,64,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000]
def n36_QM : List Nat := [1,4,16,0x80,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 12 12 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [1,0,2,3,4,5,6,7,8,9,10,11]
def n36_d6 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xb00000000a987000011111111111112020262524232121]) n36_cfg (LevelN_nil true n36_T 5) rfl rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 1 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 :=
  lowSearch n36_B n36_l6 (by decide +kernel)
def n37_T : Nat := 0x3fc040003fc040
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,7,15),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n37_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n37_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n37_B n25_B n25_L (by decide +kernel)
def n37_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0xff00ff,5,[4,0,1,2],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[6,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,7,8,9,10,11,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [64,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n37_QM : List Nat := [1,2,4,8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 15 15 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,2,3,1,5,6,4,7,8,9,10,11,12,13,14]
def n37_d6 := [[GJ,HZ,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x2222edcb2222a9872222665543333000100000200100000100000]) n37_cfg (LevelN_nil true n37_T 5) rfl rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)
def n38_T : Nat := 0xb330c640fff00a0
def n38_R : List Nat := [0,1,2,3,4,5]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,32,34),(2,1,5),(3,5,13),(4,0,16),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555555555555555,6,[4,1,5,2,3],false) :=
  mkSlice (w := 0) n38_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaaaaaaaaaaaaaa,7,[4,1,5,3,2],false) :=
  mkSlice (w := 1) n38_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xf0f0f0f0f0f0f0f,7,[3,0,4,1,5],false) :=
  mkSlice (w := 0) n38_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xf0f0f0f0f0f0f0f0,6,[0,4,1,5,3],false) :=
  mkSlice (w := 4) n38_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0xff00ff00ff00ff,7,[2,4,0,1,5],false) :=
  mkSlice (w := 0) n38_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0xff00ff00ff00ff00,6,[0,4,1,5,2],false) :=
  mkSlice (w := 8) n38_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s6 : SliceProp true n38_R n38_T (0xffff0000ffff0000,5,[2,1,5,3,0],true) :=
  mkSlice (w := 16) n38_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s7 : SliceProp true n38_R n38_T (0x22222222,3,[4,2,3],false) :=
  mkSlice (w := 1) n38_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s8 : SliceProp true n38_R n38_T (0x4444444444444444,5,[4,5,2,3],false) :=
  mkSlice (w := 2) n38_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s9 : SliceProp true n38_R n38_T (0x8888888888888888,6,[4,3,5,2],false) :=
  mkSlice (w := 3) n38_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s10 : SliceProp true n38_R n38_T (0x5000500050005,4,[4,1,5],false) :=
  mkSlice (w := 0) n38_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s11 : SliceProp true n38_R n38_T (0xa0a0a0a0a0a0a0a,4,[3,4,1,5],false) :=
  mkSlice (w := 1) n38_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s12 : SliceProp true n38_R n38_T (0x5050505050505050,5,[4,1,5,3],false) :=
  mkSlice (w := 4) n38_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s13 : SliceProp true n38_R n38_T (0xaa55aa55aa55aa55,7,[4,1,5,0,2],false) :=
  mkEqSlice (src := 0) (dst := 3) n38_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s14 : SliceProp true n38_R n38_T (0x5500550055005500,5,[4,1,5,2],false) :=
  mkSlice (w := 8) n38_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s15 : SliceProp true n38_R n38_T (0xaaaa0000aaaa,6,[1,5,3,2],false) :=
  mkSlice (w := 1) n38_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s16 : SliceProp true n38_R n38_T (0xaaaa0000aaaa0000,4,[2,1,5,3],true) :=
  mkSlice (w := 17) n38_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s17 : SliceProp true n38_R n38_T (0x5555555500000000,5,[1,4,2,3],false) :=
  mkSlice (w := 32) n38_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s18 : SliceProp true n38_R n38_T (0xaaaaaaaa00000000,6,[4,3,1,2],false) :=
  mkSlice (w := 33) n38_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s19 : SliceProp true n38_R n38_T (0xc0c0c0c0c0c0c0c,6,[3,0,4,5],false) :=
  mkSlice (w := 2) n38_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s20 : SliceProp true n38_R n38_T (0xc0c0c0c0c0c0c0c0,5,[0,4,5,3],false) :=
  mkSlice (w := 6) n38_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s21 : SliceProp true n38_R n38_T (0xcc00cc00cc00cc,6,[2,4,0,5],false) :=
  mkSlice (w := 2) n38_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s22 : SliceProp true n38_R n38_T (0xcc00cc00cc00cc00,5,[0,4,5,2],false) :=
  mkSlice (w := 10) n38_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s23 : SliceProp true n38_R n38_T (0xcccc0000cccc,7,[5,0,3,2],false) :=
  mkSlice (w := 2) n38_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s24 : SliceProp true n38_R n38_T (0xcccc0000cccc0000,4,[2,5,3,0],true) :=
  mkSlice (w := 18) n38_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s25 : SliceProp true n38_R n38_T (0xcccccccc,4,[4,0,2,3],false) :=
  mkSlice (w := 2) n38_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s26 : SliceProp true n38_R n38_T (0x3333333300000000,4,[4,0,2,3],false) :=
  mkSlice (w := 32) n38_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s27 : SliceProp true n38_R n38_T (0xcccccccc00000000,5,[2,4,0,3],true) :=
  mkSlice (w := 34) n38_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s28 : SliceProp true n38_R n38_T (0xf000f000f000f,5,[4,0,1,5],false) :=
  mkSlice (w := 0) n38_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s29 : SliceProp true n38_R n38_T (0xf000f000f000f0,5,[0,4,1,5],false) :=
  mkSlice (w := 4) n38_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s30 : SliceProp true n38_R n38_T (0xf000f000f000f00,5,[0,4,1,5],false) :=
  mkSlice (w := 8) n38_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s31 : SliceProp true n38_R n38_T (0xf0f00f0ff0f00f0f,7,[0,1,5,3,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s32 : SliceProp true n38_R n38_T (0xf0f00000f0f0,5,[0,1,5,3],false) :=
  mkSlice (w := 4) n38_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s33 : SliceProp true n38_R n38_T (0xf0f0f0f00000000,6,[3,0,4,1],false) :=
  mkSlice (w := 32) n38_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s34 : SliceProp true n38_R n38_T (0xf0f0f0f000000000,5,[0,4,1,3],false) :=
  mkSlice (w := 36) n38_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s35 : SliceProp true n38_R n38_T (0xff000000ff,5,[2,1,5,0],false) :=
  mkSlice (w := 0) n38_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s36 : SliceProp true n38_R n38_T (0xff00ff00000000,6,[2,4,0,1],false) :=
  mkSlice (w := 32) n38_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s37 : SliceProp true n38_R n38_T (0xff00ff0000000000,5,[0,1,4,2],false) :=
  mkSlice (w := 40) n38_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s38 : SliceProp true n38_R n38_T (0xffff00000000,7,[1,0,3,2],false) :=
  mkSlice (w := 32) n38_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s39 : SliceProp true n38_R n38_T (0xffff000000000000,4,[2,1,3,0],true) :=
  mkSlice (w := 48) n38_B n16_B n16_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555555555555555,6,[4,1,5,2,3],false),(0xaaaaaaaaaaaaaaaa,7,[4,1,5,3,2],false),(0xf0f0f0f0f0f0f0f,7,[3,0,4,1,5],false),(0xf0f0f0f0f0f0f0f0,6,[0,4,1,5,3],false),(0xff00ff00ff00ff,7,[2,4,0,1,5],false),(0xff00ff00ff00ff00,6,[0,4,1,5,2],false),(0xffff0000ffff0000,5,[2,1,5,3,0],true),(0x22222222,3,[4,2,3],false),(0x4444444444444444,5,[4,5,2,3],false),(0x8888888888888888,6,[4,3,5,2],false),(0x5000500050005,4,[4,1,5],false),(0xa0a0a0a0a0a0a0a,4,[3,4,1,5],false),(0x5050505050505050,5,[4,1,5,3],false),(0xaa55aa55aa55aa55,7,[4,1,5,0,2],false),(0x5500550055005500,5,[4,1,5,2],false),(0xaaaa0000aaaa,6,[1,5,3,2],false),(0xaaaa0000aaaa0000,4,[2,1,5,3],true),(0x5555555500000000,5,[1,4,2,3],false),(0xaaaaaaaa00000000,6,[4,3,1,2],false),(0xc0c0c0c0c0c0c0c,6,[3,0,4,5],false),(0xc0c0c0c0c0c0c0c0,5,[0,4,5,3],false),(0xcc00cc00cc00cc,6,[2,4,0,5],false),(0xcc00cc00cc00cc00,5,[0,4,5,2],false),(0xcccc0000cccc,7,[5,0,3,2],false),(0xcccc0000cccc0000,4,[2,5,3,0],true),(0xcccccccc,4,[4,0,2,3],false),(0x3333333300000000,4,[4,0,2,3],false),(0xcccccccc00000000,5,[2,4,0,3],true),(0xf000f000f000f,5,[4,0,1,5],false),(0xf000f000f000f0,5,[0,4,1,5],false),(0xf000f000f000f00,5,[0,4,1,5],false),(0xf0f00f0ff0f00f0f,7,[0,1,5,3,2],false),(0xf0f00000f0f0,5,[0,1,5,3],false),(0xf0f0f0f00000000,6,[3,0,4,1],false),(0xf0f0f0f000000000,5,[0,4,1,3],false),(0xff000000ff,5,[2,1,5,0],false),(0xff00ff00000000,6,[2,4,0,1],false),(0xff00ff0000000000,5,[0,1,4,2],false),(0xffff00000000,7,[1,0,3,2],false),(0xffff000000000000,4,[2,1,3,0],true)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
  · exact n38_s4
  · exact n38_s5
  · exact n38_s6
  · exact n38_s7
  · exact n38_s8
  · exact n38_s9
  · exact n38_s10
  · exact n38_s11
  · exact n38_s12
  · exact n38_s13
  · exact n38_s14
  · exact n38_s15
  · exact n38_s16
  · exact n38_s17
  · exact n38_s18
  · exact n38_s19
  · exact n38_s20
  · exact n38_s21
  · exact n38_s22
  · exact n38_s23
  · exact n38_s24
  · exact n38_s25
  · exact n38_s26
  · exact n38_s27
  · exact n38_s28
  · exact n38_s29
  · exact n38_s30
  · exact n38_s31
  · exact n38_s32
  · exact n38_s33
  · exact n38_s34
  · exact n38_s35
  · exact n38_s36
  · exact n38_s37
  · exact n38_s38
  · exact n38_s39
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[(0,1,2)]),(24,[]),(39,[]),(0,[(0,1,2)]),(7,[]),(11,[]),(0,[]),(16,[]),(6,[]),(20,[]),(34,[]),(1,[(0,1,2)]),(3,[]),(5,[]),(1,[]),(12,[]),(14,[]),(32,[]),(22,[]),(15,[]),(9,[]),(18,[]),(23,[]),(28,[]),(2,[]),(11,[(0,2,3)]),(27,[]),(5,[(0,2,3)]),(14,[(0,1,2)]),(32,[(0,1,2)]),(3,[(0,2,3)]),(4,[]),(37,[]),(35,[]),(12,[(0,1,2)]),(15,[(0,0,1)]),(35,[(0,1,2)]),(19,[]),(21,[]),(38,[]),(16,[(0,1,2)]),(2,[(0,3,4)]),(4,[(0,3,4)]),(28,[(0,2,3)]),(29,[(0,2,3)]),(23,[(1,0,2)]),(23,[(2,0,2)]),(30,[(0,2,3)]),(33,[]),(36,[]),(23,[(2,1,2)]),(15,[(2,0,2),(0,0,1)]),(8,[]),(23,[(0,0,1)]),(17,[]),(25,[]),(26,[]),(5,[(0,0,2)]),(5,[(0,0,2),(0,2,3)]),(37,[(0,0,1)]),(23,[(3,0,1)]),(29,[]),(30,[]),(2,[(3,1,3)]),(5,[(3,0,2)]),(30,[(3,0,2)]),(37,[(3,0,1)]),(2,[(3,1,3),(0,3,4)]),(5,[(3,0,2),(0,2,3)]),(30,[(0,2,3),(3,0,2)]),(5,[(0,2,3),(3,0,2)]),(30,[(3,0,2),(0,2,3)]),(19,[(3,0,1)]),(19,[(2,1,3)]),(1,[(0,1,2),(1,4,5)]),(15,[(0,0,1),(1,3,4)]),(4,[(0,3,4),(3,2,3)]),(4,[(3,2,3),(0,3,4)]),(23,[(1,0,3),(3,2,4)]),(9,[(1,2,3),(3,1,4)]),(15,[(0,0,1),(3,3,4)]),(1,[(0,1,2),(1,3,5)]),(15,[(0,0,1),(1,2,4)]),(1,[(0,1,2),(2,3,5)]),(23,[(2,0,2),(1,3,4)]),(15,[(0,0,1),(3,2,4)]),(19,[(3,0,3)]),(1,[(0,1,2),(1,3,4)]),(15,[(0,0,1),(1,2,3)]),(1,[(1,3,4),(0,1,2)]),(1,[(1,3,4)]),(15,[(1,2,3)]),(18,[(1,1,3)]),(3,[(0,2,3),(1,0,4)]),(5,[(0,2,3),(3,0,5)]),(28,[(0,2,3),(3,1,4)]),(15,[(1,2,3),(0,0,1)]),(1,[(1,0,4)]),(3,[(0,2,3),(1,0,1)]),(5,[(0,2,3),(0,0,5)]),(1,[(0,1,2),(1,0,4)]),(2,[(0,3,4),(1,2,5)]),(0,[(3,3,4),(0,1,2)]),(15,[(2,2,3),(0,0,1)]),(2,[(0,3,4),(3,2,5)]),(2,[(0,3,4),(2,2,5)]),(27,[(3,0,3)]),(3,[(1,0,1)]),(15,[(2,2,3)]),(0,[(3,3,4)]),(20,[(1,0,1)]),(34,[(1,0,1)]),(1,[(1,0,4),(0,1,2)]),(28,[(0,2,3),(0,1,4)]),(2,[(0,3,4),(3,1,5)]),(2,[(0,3,4),(0,2,5)]),(15,[(0,0,1),(2,3,4)]),(0,[(0,1,2),(3,3,4)]),(3,[(1,0,1),(0,2,3)]),(1,[(2,3,4),(0,1,2)]),(1,[(0,1,2),(1,0,5)]),(19,[(1,2,3),(0,1,4)]),(3,[(2,0,4)]),(5,[(1,0,4)]),(22,[(1,0,3)]),(20,[(2,0,3)]),(32,[(2,0,3)]),(3,[(0,2,3),(2,0,4)]),(5,[(0,2,3),(1,0,4)]),(3,[(2,0,4),(0,2,3)]),(10,[(0,1,2)]),(5,[(1,0,4),(0,2,3)]),(32,[(2,0,3),(0,1,2)]),(13,[(0,1,2)]),(34,[(2,0,3)]),(13,[]),(2,[(0,3,4),(0,1,5)]),(2,[(0,3,4),(2,1,5)]),(3,[(0,2,3),(1,4,5)]),(3,[(0,2,3),(3,4,5)]),(23,[(2,1,3)]),(38,[(2,1,3)]),(0,[(0,1,2),(0,3,4)]),(19,[(1,1,2)]),(33,[(1,1,2)]),(0,[(0,3,4)]),(3,[(1,0,4)]),(5,[(2,0,4)]),(32,[(1,0,3)]),(20,[(1,0,3)]),(32,[(0,1,2),(1,0,3)]),(15,[(0,0,1),(0,3,4)]),(3,[(1,0,4),(0,2,3)]),(5,[(2,0,4),(0,2,3)]),(32,[(1,0,3),(0,1,2)]),(34,[(1,0,3)]),(23,[(2,1,2),(0,3,4)]),(32,[(0,1,2),(2,0,3)]),(3,[(2,0,4),(1,1,5)]),(0,[(0,3,4),(0,1,2)]),(8,[(0,2,3)]),(17,[(0,2,3)]),(29,[(1,0,1)]),(28,[(0,2,3),(1,0,1)]),(29,[(1,0,1),(0,2,3)]),(29,[(0,2,3),(1,0,1)]),(9,[(0,1,3)]),(18,[(0,1,3)]),(3,[(2,0,1)]),(20,[(2,0,1)]),(3,[(2,0,1),(0,2,3)]),(34,[(2,0,1)]),(0,[(2,1,2)]),(3,[(2,2,3)]),(29,[(2,2,3)]),(14,[(2,1,2)]),(32,[(2,1,2)]),(4,[(2,3,4)]),(15,[(2,0,1)]),(12,[(2,1,2)]),(1,[(2,1,2)]),(28,[(1,0,1)]),(28,[(1,0,1),(0,2,3)]),(23,[(3,2,3),(2,1,2)]),(23,[(2,0,2),(2,1,2)]),(0,[(2,3,4),(0,1,2)]),(9,[(3,1,3)]),(18,[(3,1,3)]),(0,[(2,3,4)]),(19,[(0,0,1)]),(33,[(0,0,1)]),(30,[(0,2,3),(0,0,4)]),(5,[(0,2,3),(1,4,5)]),(5,[(0,2,3),(3,4,5)]),(4,[(0,3,4),(0,2,5)]),(19,[(3,0,1),(2,3,4)]),(15,[(0,0,2),(0,0,1)]),(15,[(0,0,1),(0,2,4)]),(15,[(0,0,1),(2,2,4)]),(38,[(2,1,2)]),(23,[(2,1,2),(3,0,4)]),(23,[(2,1,2),(0,0,4)]),(23,[(2,1,2),(1,0,4)]),(4,[(0,3,4),(1,2,5)]),(23,[(2,1,2),(2,0,4)]),(4,[(0,3,4),(3,2,5)]),(30,[(0,2,3),(3,0,4)]),(23,[(2,1,2),(3,2,3)]),(23,[(2,1,2),(2,0,2)]),(0,[(0,1,2),(2,3,4)]),(15,[(3,2,3),(0,0,1)]),(30,[(2,2,3)]),(5,[(2,2,3)]),(2,[(2,3,4)]),(33,[(3,0,1)]),(1,[(0,1,2),(2,0,5)]),(27,[(1,1,2)]),(9,[(1,2,3),(0,1,4)]),(5,[(0,2,3),(1,1,4)]),(12,[(0,1,2),(2,0,3)]),(19,[(0,1,3),(1,2,4)]),(21,[(0,2,3),(1,1,4)]),(12,[(0,1,2),(1,3,4)]),(32,[(0,1,2),(1,3,4)]),(32,[(0,1,2),(3,3,4)]),(12,[(0,1,2),(3,3,4)]),(12,[(2,0,3),(0,1,2)]),(1,[(0,1,2),(2,3,4)]),(32,[(2,1,3)]),(5,[(2,2,4)]),(12,[(2,1,3)]),(5,[(1,1,4)]),(12,[(2,0,3)]),(9,[(0,1,3),(1,0,3)]),(18,[(0,1,3),(1,0,3)]),(9,[(1,1,3)]),(1,[(2,3,4)]),(9,[(2,1,3)]),(18,[(2,1,3)]),(9,[(1,0,3)]),(18,[(1,0,3)]),(10,[]),(15,[(0,1,3),(0,0,1)]),(23,[(1,2,3)]),(3,[(2,2,4)]),(34,[(2,2,3)]),(21,[(3,0,3)]),(33,[(3,0,3)]),(19,[(1,0,3)]),(5,[(2,3,4)]),(21,[(1,0,3)]),(23,[(1,0,3)]),(23,[(2,0,3)]),(18,[(1,0,2)]),(19,[(0,1,3)]),(21,[(0,2,3)]),(21,[(2,2,3)]),(9,[(1,2,3)]),(23,[(1,0,3),(0,1,4)]),(22,[(1,2,3)]),(20,[(2,2,3)]),(20,[(1,2,3)]),(23,[(2,0,2),(1,0,3)]),(22,[(2,2,3)]),(23,[(2,0,3),(1,0,2)]),(9,[(1,1,2)]),(35,[(0,1,2),(2,0,4)]),(4,[(0,3,4),(2,2,5)]),(27,[(0,0,3)]),(15,[(0,2,3),(0,0,1)]),(15,[(0,0,1),(0,2,3)]),(12,[(1,0,3),(0,1,2)]),(23,[(0,0,3)]),(23,[(0,0,3),(1,2,4)]),(3,[(0,2,3),(3,0,1)]),(3,[(3,0,1),(0,2,3)]),(14,[(0,1,2),(1,3,4)]),(23,[(3,0,3)]),(3,[(0,2,3),(1,1,4)]),(14,[(0,1,2),(3,3,4)]),(31,[(0,1,2)]),(23,[(3,0,3),(1,2,4)]),(23,[(3,2,3),(2,0,2)]),(35,[(0,1,2),(1,0,4)]),(23,[(2,0,2),(2,3,4)]),(23,[(2,0,2),(3,2,3)]),(23,[(3,2,3)]),(23,[(3,2,3),(1,0,4)]),(23,[(3,2,3),(2,0,4)]),(12,[(0,1,2),(1,0,3)]),(3,[(1,1,4),(0,2,3)]),(5,[(1,1,4),(0,2,3)]),(5,[(0,0,1),(0,2,3)]),(15,[(0,2,3)]),(38,[(1,2,3)]),(12,[(1,0,3)]),(3,[(1,1,4)]),(20,[(1,1,3)]),(22,[(1,1,3)]),(31,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[4,3,2,1,2,3,4]],[5,7,16,17,18,19,20,21,22,23,24,25,26,27,34,37,38,42,43,48,49,52,53,56,57,59],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,28,29,30,31,32,33,35,36,39,40,41,44,45,46,47,50,51,54,55,58,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [32,0x80,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x400000000,0x2000000000,0x4000000000,0x40000000000,0x80000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x800000000000000]
def n38_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x800000000,0x1000000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 300 300 274877906943 26 38 274877906944 0x4000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [4,3,30,25,34,27,43,0,28,29,6,9,12,44,15,40,13,5,36,11,18,35,23,16,47,26,8,14,20,17,61]
def n38_d3 := [[DN,EV,JF,KV],[EM,HY,IX,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 2 = n38_d3.length := by decide +kernel
def n38_d4 := [[EV,HP,JF,KV,OA],[EU,HY,JF,KV,NG],[L,DI,EV,JF,KV],[DN,GJ,HY,JF,KV],[CP,GJ,HY,KV,MM],[AS,BR,CP,HY,ME],[BR,CP,HY,KV,NP],[BA,EA,JF,NP,NY],[FR,HY,IX,NP,NY],[AS,EJ,HY,IX,NY],[AX,CO,GJ,HY,OC],[GJ,HQ,JF,KG,NY],[BF,GJ,HQ,JF,NY],[BW,HQ,JF,KV,NY],[GJ,JF,KJ,KV,NY],[CP,GJ,HQ,JF,KV],[FY,HQ,JF,KV,NY],[BT,HQ,JF,KV,NY],[FS,HQ,JF,KV,NY],[GJ,HQ,JO,KV,NY],[GJ,HQ,IX,KV,NY],[FQ,HY,JF,KV,NJ],[BW,HN,JF,KV,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 2) (nx := n38_x3) (hintWords 512 56 [0x25b2d114b2592c]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 23 = n38_d4.length := by decide +kernel
def n38_d5_0 := [[EV,HY,JF,KV,NG,NY],[U,EV,HY,JF,KV,NG],[CE,GJ,HY,KV,NG,NY],[U,CE,GJ,HY,KV,NG],[EV,HP,HY,JF,KV,NG],[EV,HY,JF,KV,NG,OA],[L,EV,HY,JF,KV,NG],[DI,EV,HY,JF,KV,NG],[DS,HP,HY,JF,KV,NG],[DI,DS,HY,JF,KV,NG],[CE,DS,HY,KV,NG],[DI,GJ,HP,HY,JF,KV],[GJ,HP,HY,JF,KV,OA],[CE,GJ,HP,HY,KV,NG],[CE,GJ,HY,KV,NG,OA],[L,DI,GJ,HY,JF,KV],[L,CE,GJ,HY,KV,NG],[DI,GR,HY,JF,KV,NG],[DI,EY,HY,JF,KV,NG],[CE,DI,GJ,HY,KV,NG],[AB,CE,GJ,HY,KV,ME],[EV,FJ,HY,JF,KV,ME],[U,EQ,GJ,HY,JF,KV],[L,EQ,GJ,HY,JF,KV],[FJ,GJ,HY,JF,KV,NY],[FJ,GJ,HY,JF,KV,OA],[CE,FJ,GJ,HY,KV,ME],[GJ,HY,IW,KV,MM,NY],[GX,HY,JF,KV,ME,MH],[BR,HY,JF,KV,MH,NY],[AS,HY,JF,JZ,KV,ME],[AS,BR,HY,IW,ME,NY],[AS,BV,HY,JF,KV,ME],[U,AS,BR,HY,IW,ME],[HY,JF,JZ,KV,NP,NY],[BR,HY,IW,KV,NP,NY],[BR,HY,JD,KV,NP,NY],[Y,GJ,HY,IW,KV,ME],[BV,GJ,HY,JF,KV,NY],[BR,CP,GJ,HY,KV,ME],[EA,JF,KV,NP,NY],[BA,EA,HY,JF,ME,NP],[EN,HY,JF,KV,NP,NY],[BA,FR,HY,JF,NP,NY],[BI,FR,HY,JF,NP,NY],[BA,EA,GJ,JF,ME,NY],[U,BA,EA,GJ,JF,ME],[BA,EN,GJ,HY,JF,ME],[FU,GJ,HY,JF,KV,NY],[FR,GJ,HY,IX,ME,NY],[GJ,HK,IC,JF,KV,ME],[DG,GJ,HE,JF,KV,ME],[AS,GJ,HK,JF,KV,NY],[EV,HY,JF,KV,MH,NY],[GJ,HK,JF,KV,NY],[EB,HE,HY,JF,KV,ME],[AW,EV,HY,JF,KV,ME],[GJ,HY,IW,JF,LN,ME],[BA,GJ,HY,JF,LN,ME],[AW,GJ,HY,JF,KV,NY],[AS,CP,GJ,HY,JF,ME],[AS,GJ,HY,IX,ME,NY],[ET,HY,JF,KV,ND],[FO,HQ,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 23) (nx := n38_x4) (hintWords 512 56 [0xc98a648e0c86662191127660190c864324b330743203974bc382b339985e62158725f2c00198cc190ccb65c2897070e22238cb25b2c3319ccc620d00c4423,0x6c00c321c9a89262190c80008239a08a66b89a0896f33528126604020884533120900804024ca6330]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5_1 := [[GJ,HQ,HY,JF,KH,ME],[BG,GJ,HQ,HY,JF,ME],[GJ,HY,IW,KO,KV,ME],[GJ,HY,IW,JF,LI,ME],[AX,GJ,JF,KK,ME,NP],[AX,CO,GJ,HY,JF,ME],[AX,GJ,HY,IW,NP,OC],[GJ,HY,JF,KV,LJ,NP],[FB,HQ,HY,JF,KV,ME],[GJ,HQ,JF,KP,KV,NY],[CX,GJ,HQ,JF,KV,NY],[GJ,HQ,JF,KV,LV,NY],[DD,GJ,HQ,JF,KV,NY],[GJ,HQ,IW,JF,KV,NY],[GJ,HQ,JF,KV,MC,NY],[BA,GJ,HQ,JF,KV,NY],[CE,GJ,HQ,JF,KV,NY],[GJ,HQ,JD,JF,KV,NY],[CL,GJ,HQ,JF,KV,NY],[GJ,HQ,JF,KU,KV,NY],[BI,GJ,HQ,JF,KV,NY],[BW,HY,JF,KV,NP,NY],[CO,GJ,HY,JF,KV,NY],[CP,GJ,HY,JF,KV,NP],[FY,HY,JF,KV,NP,NY],[FV,HY,JF,KV,NP,NY],[BT,HY,JF,KV,NP,NY],[FS,HY,JF,KV,NP,NY],[GJ,HY,JO,KV,NP,NY],[GJ,HY,IX,KV,NP,NY],[GJ,HQ,HY,JF,KG,ME],[BF,GJ,HQ,HY,JF,ME],[BW,HQ,HY,JF,KV,ME],[GJ,HY,JF,KJ,KV,ME],[GJ,HQ,JF,KK,KV,ME],[GJ,HQ,HY,JF,KV,OB],[FY,HQ,HY,JF,KV,ME],[BW,DJ,HY,JF,KV,ME],[DJ,GJ,HY,JF,KV,OB],[GJ,HY,JF,KI,KV,ME],[GJ,JF,KI,KK,KV,ME],[CO,GJ,HY,KV,OC],[DK,GJ,HY,IW,KV,NP],[GJ,HY,ID,JF,KV,ME],[GJ,HY,II,JF,KV,ME],[ER,HY,JF,KV,ND],[M,EV,HY,JF,KV,ND],[AD,GJ,HY,JM,KV,ME],[AD,GJ,HY,IZ,KV,ME],[AD,CA,GJ,JF,KV,ME],[DS,HY,JF,KV,NJ],[AX,DS,GJ,IW,KQ,ME],[GJ,HY,JF,KH,ME,MZ],[BG,GJ,HY,JF,ME,MZ],[GJ,HY,JM,KV,ME,MZ],[GJ,HY,IZ,KV,ME,MZ],[AX,GJ,HY,JF,JU,ME],[GJ,JF,KK,KV,ME,MZ],[CA,GJ,JF,KV,ME,MZ],[DQ,GJ,HY,KV,ME,MY],[I,DQ,GJ,HY,KV,ME],[GJ,HQ,HY,JF,KV,NJ],[U,FO,HY,JF,KV,NJ],[FO,HQ,HY,JF,KV,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_1 : LevelN true n38_T 5 n38_d5_1 :=
  levelStep_fast (nl := 23) (nx := n38_x4) (hintWords 512 56 [0xa04d0453f01cf808039e888073c9dcc9b6db0200e73409fcf8513d140a2793b0001275391436051389b8a1b0d801b683936114d83c8e0d810448e6c089b022,0xe0a0501c0e0a0501c140a0c4031408c4600018891d3652065c41971065c4196d86432d86f001b0190c86678030000000de0007a74199c80d0338114dc441c,0x3605028018680741000a05003600704422]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5_2 := [[J,FO,HY,JF,KV,NJ],[FO,FQ,HY,JF,KV,ME],[U,FO,HY,IW,KV,ME],[AG,AX,GJ,HY,IW,ME],[U,BG,GJ,HY,IW,ME],[CA,GJ,KQ,KV,ME,MP],[DO,GJ,HY,JF,ME,MX],[H,DO,GJ,HY,JF,ME],[DC,GJ,HY,JM,ME,MI],[DO,GJ,HY,JM,ME],[DO,GJ,HY,IZ,ME],[DO,GJ,HY,JF,ME,MI],[AX,GJ,HY,IY,JF,ME],[FB,FC,HY,JF,KV,ME],[GJ,HY,IY,JF,KV,NY],[U,BW,HY,JF,KV,NY],[U,CP,GJ,HY,JF,KV],[BW,HY,JF,KV,MN,NY],[BI,BW,HY,JF,ME,NY],[F,CP,GJ,HY,JF,KV],[EL,GJ,HY,JF,KV,ME],[BA,BI,CL,GJ,HY,ME],[EP,GJ,HY,JF,KV,ME],[EK,GJ,HY,JO,KV,ME],[GJ,HY,JC,KV,ME],[GJ,HY,JF,KT,KZ,ME],[GJ,HY,JF,KT,ME],[GJ,HY,IY,JF,KV,OE],[FZ,GJ,HY,JF,KV,ME],[FL,GJ,HY,JF,KV,ME],[Z,BW,HY,JF,KV,ME],[BW,HY,JF,KV,ME,NS],[BW,HN,HY,JF,KV,ME],[BW,DH,HY,JF,KV,ME],[GJ,JF,KK,KV,ME,NC],[P,CA,GJ,JF,KV,ME],[CA,GJ,JF,KV,ME,MK],[GJ,HU,HY,JF,KV,OB],[DL,GJ,HY,JF,KV,OB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_2 : LevelN true n38_T 5 n38_d5_2 :=
  levelStep_fast (nl := 23) (nx := n38_x4) (hintWords 512 56 [0xc8000019a100c32810186618000c8ac07420c86432c0158b0562c01d05b141]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := (n38_d5_0 ++ (n38_d5_1 ++ n38_d5_2))
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := (LevelN_append n38_l5_0 (LevelN_append n38_l5_1 n38_l5_2))
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 167 = n38_d5.length := by decide +kernel
def n38_d6_0 := [[GJ,GX,HY,JF,KV,ME],[GJ,HE,HY,JF,KV,ME],[GJ,HY,JF,KV,ND],[FO,HY,JF,KV,ME],[BG,GJ,HY,JF,ME],[GJ,HY,JM,KV,ME],[AX,DT,GJ,JF,KQ,KV,ME],[BG,DT,GJ,HY,JF,ME],[BY,DT,GJ,JF,KV,LX,ME],[DT,GJ,HY,JM,KV,ME],[DS,HY,JF,KV,LP,ME],[GJ,HY,JF,KV,LP,ME,NY],[U,GJ,HY,JF,KV,LP,ME],[EV,HY,JF,KV,ME,NG],[GJ,HY,JF,KV,NG,NY],[U,GJ,HY,JF,KV,NG],[GJ,HP,HY,JF,KV,ME,NG],[GJ,HP,HY,JF,KV,ME],[L,GJ,HY,JF,KV,ME],[DI,GJ,HY,JF,KV,ME,NG],[CE,GJ,HY,KV,ME,NG],[EV,HY,JF,KV,NG],[DS,HY,JF,KV,NG],[GJ,HP,HY,JF,KV,NG],[GJ,HY,JF,KV,NG,OA],[L,GJ,HY,JF,KV,NG],[DI,GJ,HY,JF,KV,NG],[CE,GJ,HY,KV,NG],[AB,GJ,HY,JF,KV,ME],[CE,GJ,HY,IQ,KV,ME],[ED,GJ,HY,JF,KV,ME,NB],[GJ,HY,JF,KV,ME,NB],[ED,GJ,HY,JF,KV,ME,NY],[EV,FG,HY,JF,KV,ME,NY],[U,EV,FG,HY,JF,KV,ME],[CE,DS,FG,HY,KV,ME],[EQ,GJ,HY,JF,KV,ME,NY],[EQ,GJ,HY,JF,KV,ME],[FG,GF,HY,JF,KV,ME,NY],[U,FG,GJ,HY,JF,KV,NY],[CE,FG,GJ,HY,KV,ME,NY],[CL,FG,GJ,HY,KV,ME,NY],[U,FJ,GJ,HY,JF,KV,ME],[FJ,GJ,HY,JF,KV,ME],[U,CE,FG,GJ,HY,KV,ME],[GJ,HY,JF,KV,LC,ME,NY],[U,GJ,HY,JF,KV,LC,ME],[GJ,HJ,HY,JF,KV,ME],[GJ,HY,JF,KV,MM,NY],[R,GJ,HY,JF,KV,ME],[GJ,HY,IW,KV,ME,MM],[GJ,HT,HY,JF,KV,ME],[GX,HY,JF,KV,LQ,ME],[BR,HY,JF,KV,ME,MH],[AS,GX,HY,JF,KV,ME],[AS,BR,HY,JF,KV,ME,NY],[U,AS,BR,HY,JF,KV,ME],[AS,BR,HY,IW,ME],[GX,HY,JF,KV,ME,NP],[BR,HY,JF,KV,NP,NY],[BR,HY,IW,KV,ME,NP],[O,GX,HY,JF,KV,ME],[GJ,HY,JF,KV,ML],[Y,GJ,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 1389 (hintWords 32 102 [0x21084210842141ce821ce421084a9ce0401002008079cef785e1785e1781e02900549ce028ca018043000001806018d2738d0328c6318c0308c2318c6318c63,0x120280a01004001004014050080200000108424a52910842210841084221084294a528842108a5294a5295084204210842109024a52942108108420842108421,0x1ff0bde31fc73f8fe3f8fffffffffffff08484203e001000483e0400a020040000000009f2109f4ffe92084427c8422d04ffd05417e3294a5108421084210920,0xe7398e838cff3a4ef38ce739ce139d0739887f9ce71ffe749ce707ce339c277bce97bfe10ffe8421002108421119cd7ffa842108421fbdef31ca7314a739886,0x10847fe9ffd3ff93e4ffc84213e4fa08739ce049ce90bc0739cc729c6711c0779c6701ce0480e138006014030086738c0301ce73fd273a7ff3e4e74bdff09ce7,0xfffffe308c287bfe41bc7f20c9f1fdefffd08f8c841bc6f1fc6818fe3f8c6108508420842108421104fffff42108210840842108421084210fc21f843ff94a8,0x3e6420c3ffc673843f1fc7f0ffe7f9cff7bfe7398e838cff3fcef38ce73a0e839cc7310ff39cc71ffe7f9ce7ffce339c277bcff7bfffffce7fffe6420c3ffc67,0x1ff94a847ffff889fffc9f41084213fff9df939cc729c6711c0709de719d08423ffffd084209f27c9f27fe4f909f27c9f41084f93fff93fff9fe7ffffffffff,0x302f9c67f93e339ce7fffff19fe7087e6294c311c634a40119c3f19d2427fe4ffc9fffc9f18c84afd21f93f50e7f54fce039ca73984738d27380e019cef79d27,0xe9f9d2739c077bce2124002804939c0519403008600000300c0f69c6719ced298437fffffffffffc21f9cff198a530ce218061004e30a4ff1fc8739c7ffffff,0x231fc6318c63f8c6340c6318c0339d0000927381002806010ce7000601807f1946318c6310d234fd0d18c6318c6318c0739cc729c6719c0719c6739c2739c47,0x7ffffe36b5ad18fe3fb7e31fc7ffffff6fffffffff18fff907ff37cdff865f90c7ffffe847fe1087e318c610843f1ffe31908447fff18c3f084280bdff0fc63,0x1ffa52843fe108c6140c6108fe81fc6318c63f8d3f47c6318c6318c63087e9fffe9fa53fffc290fd324bde000c2818c6318c6000c631a4631fc631806d68dad,0x27e938ce7398e538ce2380e13bce33a0e7408e710842124e7020080080203ce77bc2f0bc2f0bc0f]) (hintWords 512 56 [0x98188e066331a8d52f97198cc663319cc46234cbcd12d3118a5c65324b0c66396cb0c4572f178bc5e2f978be5e2f978be5e2e97488542793c9e4e05110884c,0x34cee6e743a1a4d335999ce6e62314f8c93d9e1a2766899188e6629d194d33832196633939cde70699b988c47339cd2605f9b1ca6b342f97cbe62314ce6531,0x9750a8879a1140a050a1996853633978bc6a33198ef2da09c65869a01a8cc6635198cc6a3319a806825cfe793a9c998cc66334d8cc6631188ec763a988eb3f,0x472391c8e4727d3e9f4fa391d4da6265034ba55250281422110281a4265329942525389da425ce4964751e8f2f3351a8c6825d1097413451688503b998cc6a,0x151552a9548e4c98a9ea431188c550a79e0f14e3c28d094da5a111c8e4727d3e8e])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6_1 := [[GJ,HY,IG,IW,KV,ME],[CE,GJ,HY,IG,KV,ME],[GJ,HY,JF,LB,ME],[GJ,GX,HY,JF,KV,ME,NT],[GJ,HY,JF,KV,ME,NT],[GJ,GX,HY,JF,KV,ME,NY],[GJ,HY,JF,JZ,KV,ME,NY],[GJ,HY,JF,JZ,KV,ME],[U,BR,GJ,HY,JF,KV,NY],[BR,GJ,HY,IW,KV,ME,NY],[BR,GJ,HY,JD,KV,ME,NY],[U,BV,GJ,HY,JF,KV,ME],[BV,GJ,HY,JF,KV,ME],[U,BR,GJ,HY,IW,KV,ME],[GJ,HY,JF,KV,NK,NY],[K,GJ,HY,JF,KV,ME],[EA,HY,JF,KV,ME,NP],[FR,HY,JF,KV,NP,NY],[BA,FR,HY,JF,ME,NP],[O,EA,HY,JF,KV,ME],[U,GJ,IS,JF,KV,ME],[AC,GJ,HY,JF,KV,ME],[EA,GJ,HY,JF,KV,ME,NA],[GJ,HY,JF,KV,ME,NA],[EA,GJ,HY,JF,KV,ME,NY],[EA,GJ,JF,KV,ME,NY],[U,EA,GJ,JF,KV,ME],[BA,EA,GJ,HY,JF,ME],[EN,GJ,HY,JF,KV,ME,NY],[EN,GJ,HY,JF,KV,ME],[U,FR,GJ,HY,JF,KV,NY],[BA,FR,GJ,HY,JF,ME,NY],[BI,FR,GJ,HY,JF,ME,NY],[U,FU,GJ,HY,JF,KV,ME],[FU,GJ,HY,JF,KV,ME],[U,BA,FR,GJ,HY,JF,ME],[EV,HY,JA,KV,ME],[GJ,HY,IC,JF,KV,ME,MH],[GJ,HE,HY,JF,KV,ME,MH],[AS,GJ,HY,JF,KV,MH,NY],[AS,GJ,HK,HY,JF,KV,ME],[AS,GJ,HY,JF,KV,ME,NZ],[T,AS,GJ,HY,JF,KV,ME],[AS,DG,GJ,HY,JF,KV,ME],[EV,HY,JF,KV,ME,MH],[GJ,HY,JF,KV,MH,NY],[GJ,HK,HY,JF,KV,ME,MH],[GJ,HK,HY,JF,KV,ME],[T,GJ,HY,JF,KV,ME],[DG,GJ,HY,JF,KV,ME,MH],[GJ,HW,HY,JF,KV,ME],[GJ,HY,JK,KV,ME],[GJ,HY,JF,KV,ME,MG],[GJ,HY,JF,KV,MG],[AO,GJ,HY,JF,KV,ME,NY],[GJ,HE,HY,IC,JF,KV,ME],[AS,DS,HY,IC,JF,KV,ME],[V,AS,GJ,HY,JF,KV,ME],[V,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,MF],[AS,DS,HE,HY,JF,KV,ME],[AS,GJ,HY,JF,KV,ME,NW],[GJ,HE,HY,JF,KV,ME,NW],[GJ,HY,JF,KV,ME,NW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_1 : LevelN true n38_T 6 n38_d6_1 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 1041 (hintWords 32 102 [0x4738d27380e019cef19d2718ca52944210842108a24a529294a510842084210842108421084214a4a5fffffffc631086310fe328c6318d0d18c7f18c6318c63,0xf239ce03bde7fbfe348d3f48fe319ce11946618c671846019c63f845f39ce837c7ffbfe3f8cff09ce330ca319c631812348fe318ce318c274fd27000e729ce6,0x72ffc6418fe418c6320c21fc884fca52ffff2ffe4f7a53f04a40007e0213f200000fc81f000800240007c60f800039ce6394e3388e03bce339ce139ce739887,0x2529492048000048e039ca73984738d27380e019cef79c1200127048e7398e538ce2380e13bce33a532c98c424a410909292104225287ffe108001f842108fe3,0x7ffffed183213fff294a5209ce1314e3188430252008ce1f84e94cbff2109fffc42fffff22108423f29024048000900c00100000020000063109f9042097e40,0x21785273c8f2cfc21787e8fa3fffffff27fe8a82a0403e0ffc1ff810802100403e04201f4026807e5f94a5209ce119ca6188430042009c6104be1f9ce7c9be4,0xa7390e791cff380e73bcef39df2fbdff087e0ffc8421339affe10865f084280848f7865fca4120867f29886987ff098bf083e00c8012fc3238532f824738247,0x2000007380a4024e70140500c0219ce000c0301ce7f80f20bc0739cc729c6711c070bce719ce03fce0480e138006014030086738c0301ce7fc8ff784e709ce7,0xa52fce7014050100403ce77bc2f0bc2f0bc0f01ce539ca539ca239c6439c8939c1f39c0339def39de5294a21084210842124090140500802000200802008020,0xe9380a6987ff39c3f3843ff9ce539ca5388e7190ff39c1f38ce779def0fcefc9ce6394e3388e0384ef38cff386613fce10842108421f83e93fd2539ca439c85,0x7394e7308e71a4e701c0339def]) (hintWords 512 56 [0xab56ab3555cae572b95cae6b559aa2a9545e5cd5d6f55ac55cf078ab0c8f1542f556a8a35198a9a8ea9532a550a9d3e968ea3d4a954e33198cc663319aa29f,0x6314d8a652a955916229326c549b098cc663b0b213b5f63316c084af582bf5e3198d108838a2110714718cc6714422110634456ab95cac576af5b5cd66b95b,0xcc62b14a763291498cc6])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6_2 := [[GJ,HE,HY,JF,KV,ME,NY],[GJ,HE,HY,IW,JF,ME],[BA,GJ,HE,HY,JF,ME],[AS,EV,HY,JF,KV,ME,NY],[U,AS,EV,HY,JF,KV,ME],[AS,EB,HY,JF,KV,ME],[AS,DS,HY,IW,JF,ME],[AS,BA,DS,HY,JF,ME],[AR,GJ,HY,JF,KV,ME,NY],[AS,GJ,HY,JF,KV,LN,ME],[GJ,HY,JF,KV,LN,ME,NY],[GJ,HY,JF,KV,LN,ME],[AS,GF,HY,JF,KV,ME,NY],[U,AS,GJ,HY,JF,KV,NY],[AS,GJ,HY,IW,JF,ME,NY],[AS,BA,GJ,HY,JF,ME,NY],[AS,GJ,HY,JF,KU,ME,NY],[AS,BI,GJ,HY,JF,ME,NY],[U,AW,GJ,HY,JF,KV,ME],[AS,AW,GJ,HY,JF,KV,ME],[AW,GJ,HY,JF,KV,ME],[U,AQ,GJ,HY,JF,KV,ME],[U,AS,GD,HY,JF,KV,ME],[U,AS,GJ,HY,IW,JF,ME],[U,AS,BA,GJ,HY,JF,ME],[EV,HY,JF,KV,ND,NP],[ET,EV,HY,JF,KV,ME],[EV,HY,JF,KV,NP,NY],[CU,HY,JF,KV,ME,NP],[GJ,HY,JF,KV,NP,NQ],[DR,GJ,HY,JF,KV,ME],[CK,GJ,GS,HY,KV,ME],[FO,HY,JF,KV,ME,NP],[GJ,JF,KQ,KV,LX,ME,NP],[AX,GJ,JF,KQ,KV,ME,NP],[GJ,HQ,HY,JF,KQ,KV,ME],[GJ,HY,IW,KQ,KV,ME,NP],[GJ,HY,JF,KH,ME,NP],[BG,GJ,HY,JF,ME,NP],[GJ,HY,JF,KO,KV,ME],[GJ,HY,JF,KV,MO,NP],[GJ,HY,JF,JT,KV,ME],[BY,GJ,JF,KV,LX,ME,NP],[FE,HY,JF,KV,ME,NP],[GJ,HY,JF,KV,MU,NP],[GJ,HY,IK,JF,KV,ME],[CW,GJ,HQ,HY,JF,KV,ME],[GJ,HY,JF,KV,NP,NU],[DP,GJ,HY,JF,KV,ME],[BH,GJ,HA,HY,JF,ME],[FX,HY,JF,KV,ME,NP],[GJ,HQ,HY,JF,KV,LX,ME],[GJ,HY,JF,KV,LX,NP,OC],[GJ,HY,JF,KV,LT,ME],[FW,HY,JF,KV,ME,NP],[GJ,HY,JM,KV,ME,NP],[GJ,HY,IZ,KV,ME,NP],[GJ,HY,JF,KV,MI,NP],[GJ,HY,JF,KV,LI,ME],[AX,GJ,HY,IW,JF,ME,NP],[AX,GJ,HY,JF,KV,NP,OC],[FB,HY,JF,KV,ME,NP],[GJ,HY,IF,JF,KV,ME],[DC,GJ,HQ,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_2 : LevelN true n38_T 6 n38_d6_2 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 1083 (hintWords 32 102 [0x6418c6319063f8c6320c631fc7f18c8327c9fffffff8421afc3f0cc35948320ffffad641cfe4217ffffffe4294b8263052e098c60422631ffffe4c7fffffce0,0x3e1fa3e6f9ce7397ff91ce720c7ffb47ffbc64f8c7f97dfff87e7fa3f391ce7384e708ce5308621ffe90240309c213a466984ff49fe9f8c63f8c6318c7f1fc7f,0x1fa8000900097bc8400000fd400400010001f00080000000a000210800001f001350200023deff8fef193e33cce7ffffff84e7098a338c4218021004e308667,0x214041f180e768c0318c0318c6019ce61946618ce3180e018c6339c273e0e339ce7180e701ce719c63f8c6300c2818c6318c0000c631846308c630000425400,0x13f49124213fff91054150841088212469193211044fff3fffd3f9492449084f93fff930617c880111fffc8307fe690c610a1084088227fe4467fffa7e90a521,0x3ff11c03000e31800900c1f00007384e7388e7f9ce001cef39cef793ef7805f384e4118a537fe4f80e21a7e3398000249f2246118481fffe421044113ffcffff,0xef7ffef783e4ffc6339cc328cc319c7ff806238c0318c67384e7c1ce319fe3c9c8738ce738c7f18c7f1850318c6320f23ffc6318c2318463183e601ce201406,0xa521084cfffff85211843f183ff39c63000084000000c6031400014a0ffff20481ff800001ce6014e618803000e00006918007384e739ce6f9da701ce039cef,0x6318d031a063180042800810004ffc84000000000000080013e0000012808421000000000002018420000a7394072a04310fff31cc0000611851f18c9f47c21,0x28007e3023fff9c7f20da6ffcdf47ca4200e7294e0408601a3e001c0300c0001ce139ce539fe7380073bce73bde843de01a0a328c661a06318c6300c6000063,0x7d1ff83ff31ce6314e01884397c0029ca094bffffe4308c320ffe10fd1f4108421099ffff2fc829]) (hintWords 512 56 [0x685a58a825cb3eccb9b423a9765471e2ce82b35958a65422e4bc5e2f2113e8e2f211085e2f205025eb1d90c6c2b0ae572b95cae5729f4fa391c8e472391c55,0x31188c56e6c294c46225188c44f27db5b0623113cc4626cb66d8d851988c4d9b75b6d8d8b5b00c4622512ad6d83128daf6a31da9734d473198d6763592ce55,0x3198ca653ba360c4dab95ccc572b8dc2df6f31188c46229360c4d829944a4d82898948a45229104b65218946a56c12904746c20946823a361146231188c462,0x6c146e8a552b6146a352a94a682])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6_3 := [[GF,HY,JF,KV,NP,NY],[GJ,HQ,HY,JF,KV,NY],[GJ,HQ,JF,KV,NY],[GJ,HY,IW,JF,KV,NP,NY],[GJ,HY,JF,KV,MC,NP,NY],[BA,GJ,HY,JF,KV,NP,NY],[CE,GJ,HY,JF,KV,NP,NY],[GJ,HY,JD,JF,KV,NP,NY],[CL,GJ,HY,JF,KV,NP,NY],[GJ,HY,JF,KU,KV,NP,NY],[BI,GJ,HY,JF,KV,NP,NY],[GJ,HY,JF,KV,ND,NY],[GJ,HQ,HY,JF,KP,KV,ME],[CX,GJ,HQ,HY,JF,KV,ME],[GJ,HQ,HY,JF,KV,LV,ME],[DD,GJ,HQ,HY,JF,KV,ME],[GJ,HQ,HY,JF,KV,ND],[GJ,HQ,HY,IW,JF,KV,ME],[GJ,HQ,HY,JF,KV,MC,ME],[BA,GJ,HQ,HY,JF,KV,ME],[CE,GJ,HQ,HY,JF,KV,ME],[DJ,GJ,HY,IW,JF,KV,ME],[DJ,GJ,HY,JF,KV,MC,ME],[BA,DJ,GJ,HY,JF,KV,ME],[CE,DJ,GJ,HY,JF,KV,ME],[BW,HY,JF,KV,ME,NP],[GJ,HY,JF,KK,KV,ME,NP],[GJ,JF,KK,KV,ME,NP],[CA,GJ,JF,KV,ME,NP],[GJ,HY,JF,KV,NP,OB],[CO,GJ,HY,JF,KV,ME],[GJ,HY,IW,KV,NP,OC],[FY,HY,JF,KV,ME,NP],[FV,HY,JF,KV,ME,NP],[GJ,HY,IE,JF,KV,ME,NP],[GJ,HY,JF,KV,MJ,NP],[GJ,HY,IJ,JF,KV,ME,NP],[DK,GJ,HY,JF,KV,NP],[GJ,GU,HY,JF,KV,ME],[GJ,HC,HY,JF,KV,ME],[CO,GJ,HZ,KV,OC,OJ],[GJ,HR,HY,JF,KV,ND],[EV,HY,JF,KV,ME,MR],[BD,GJ,HY,JF,ME],[GJ,HY,JF,KV,LO,ME,NY],[U,GJ,HY,JF,KV,LO,ME],[EV,GJ,HY,JF,KV,ND,NY],[EV,HY,IU,JF,KV,ND],[U,GJ,HY,JF,KV,ND],[ER,EV,HY,JF,KV,ME],[ER,HY,JF,KV,ME],[GJ,HY,IU,JM,KV,ME],[GJ,HY,IU,IZ,KV,ME],[AX,GJ,HY,IU,IW,JF,ME],[BW,HY,IU,JF,KV,ME],[CA,GJ,IU,JF,KV,ME],[CD,GJ,HY,JF,KV,ME],[GJ,HY,IU,JF,KV,OB],[DS,HY,JF,KV,LG,ME],[CG,GJ,HY,KV,ME],[GJ,GS,HY,JV,KV,ME],[GJ,HA,HY,JF,LK,ME],[CU,DS,HY,JF,KV,ME],[DS,FO,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_3 : LevelN true n38_T 6 n38_d6_3 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 1221 (hintWords 32 102 [0x3fff9fef27feff909f3fcff07e5ffbfe73ffe73ffffffebfafc1f07c1f03ce77bfeffbfeffbc0f0541f07c1f07c1fa80e7781e07bce721cf539cef3bdf24bde0,0x1507c0807c0401cef7bc0f07fe0017e0fa0c007fe018bfff9060003e73a0e7f90e7f9ea73fce079cef79d1ffffff7fff27c887ffc897a7fffffef27fe97a484,0x63f8c7f97c6318c2318463180464e000118a368c03008064d7e0cfc0628863c8063f90c530802c03e42980368fe4300403141faffe0f90a618860f8fe001fe7,0x7f1ff03f8c66199a318c6618c6318c63f8c7f18c0318000180601ffe319b231fe5ffc86318c6318c63f8c7f1fc63c9cff49c9918ff2ffc611fc61f8c6818c63,0x3e318c6418c631908318c6418ff21cbff90c7f18fe318fe338ce630c653886338c791806318c2319ce7384e7c1fe739cc33b4e339ce391fe73fce738ce31fc63,0xe738c6740fe738ce738c6818c6869cfff9c8308c2518c631907ff8c631846308c63004252885ff90681ffe9fa42908c21f80031a0831fc6320fe318c7f1fc9f,0x3ef07ffffffffffe3f8fe3f8fe3f8c4b8014c7380a72806010c001806018cc738cc328c6718c0318c6327fff493e4fffe4fffff39c2127c3839fe309ce139ce5,0x9f001ef00400aa64729c3f29cf52ffe2108494a52210844f93e2f8be4f93e5294a517c42114a52fca5f803f00084200000000003de0fffff07c1f07c07ffc0f,0x104fd4150640806404002a0a8100f8080f8000056a007ea002008010040001507c00200000000701ce139ce739fe741fe721c0779cff79cff020002001502000,0x3e3f8fe330c6318c6300c0318c03f8fe3f8d0318c6308c631806d37f24f8fe3f8ca340c6318c6300c6318c6019080f812028100100800000000008aa2a4a92a4,0x1f07c1f000001084210be210802103e007def00403f807ff8060000000000339de3f8cc318c63f8c631fc63f8c7f18ce748ca310c6318c231980318c6308c63,0x110840c617fde10fc6318fe14ffe942108208440843f1fc6818c0378c2318c0318ca6001ef28063000631806f68c6300c8320c6318ca529520480a02801f]) (hintWords 512 56 [0xbadadbadc3c602b189c461dbb7fbf141b862bed430c62be5eeaea5c298af584c1e0af2d8a7e07017fbf5f6f97bbd5e5af78bbddaea783c1e0f0d86c361b0d7,0xb92932b82b8a116c826d64b1ea34138582e051b7981946c5c1bea34164f1cd8b82093391c66072591be5eef590c7de71d8dc61e1badcbc376e977bb373178a,0x68b45a26300804020100804020200805d4a274ba72aea74ba544e8743a1d0e8cb188c4a531188e8743a188c474cc3632ea569614c4622ce4308626d654c596,0xcf178944a259292e6633198cc753a9d4e45e6736a1e828620b3ae060c3508998642f390acda090482cc98dbadc3c66b32516114972b95cae572b9])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6_4 := [[AX,DS,GJ,JF,KQ,KV,ME],[DS,GJ,HY,IW,KQ,KV,ME],[DS,GJ,HY,JF,KH,ME],[BG,DS,GJ,HY,JF,ME],[DS,FN,HY,JF,KV,ME],[BY,DS,GJ,JF,KV,LX,ME],[CS,DS,HY,JF,KV,ME],[DS,FW,HY,JF,KV,ME],[DS,GJ,HY,JM,KV,ME],[DS,GJ,HY,IZ,KV,ME],[AX,DS,GJ,HY,IW,JF,ME],[DS,FB,HY,JF,KV,ME],[GJ,HY,JF,JU,KV,ME],[BW,DS,HY,JF,KV,ME],[DS,GJ,JF,KK,KV,ME],[CA,DS,GJ,JF,KV,ME],[DS,GJ,HY,JF,KV,OB],[DS,FY,HY,JF,KV,ME],[DS,FK,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,MT],[CU,GJ,HY,JF,KV,ME,NY],[GJ,HY,JF,KV,LR,ME,NY],[U,GJ,HY,JF,KV,LR,ME],[U,GJ,HY,JF,KV,NQ],[DQ,GJ,HY,KV,ME],[GJ,GS,HY,JH,KV,ME],[GJ,HY,JF,KV,ME,NJ],[GJ,HY,JF,KV,NJ],[U,FO,GJ,HY,JF,KV,ME],[FO,HY,JF,KH,ME],[BG,FO,HY,JF,ME],[FO,HY,JF,KV,ME,NJ],[FO,HY,JF,KV,NJ],[EO,FO,HY,JF,KV],[U,FO,HY,JF,KV,ME],[FO,HY,IW,KV,ME],[CE,FO,HY,KV,ME],[EH,HY,JF,KH,ME],[BG,EH,HY,JF,ME],[AX,EH,HY,JF,KV,ME],[GJ,HY,JF,KQ,KV,ME,MI],[U,AX,GJ,JF,KQ,KV,ME],[AX,GJ,HY,IW,KQ,ME],[AG,AX,GJ,HY,JF,KV,ME],[U,GJ,HY,IW,KQ,KV,ME],[U,GJ,HY,JF,KH,ME],[U,BG,GJ,HY,JF,KV,ME],[U,BG,GJ,HY,JF,ME],[CA,GJ,HY,KQ,KV,ME],[CA,GJ,KQ,KV,ME],[BG,GJ,HY,IW,ME],[AG,GJ,HY,IW,KV,ME],[GJ,GV,HY,KQ,KV,ME],[GA,HY,JF,KV,ME],[BG,GJ,HY,JM,ME],[GH,HY,JF,KV,ME],[BK,GJ,HY,JF,ME],[GJ,HV,HY,JF,KQ,KV,ME],[GJ,HY,JF,KV,ME,NI],[FN,GJ,HY,JF,KV,ME,NY],[GJ,HY,JF,KV,LD,ME,NY],[U,GJ,HY,JF,KV,LD,ME],[GJ,HY,JF,KV,LX,ME,MO],[AX,GJ,HY,JF,KV,ME,MO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_4 : LevelN true n38_T 6 n38_d6_4 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 1616 (hintWords 32 102 [0x100010007bc2318c03003e87bc2018c03008000009f21084f913ffa4821108427d04ffd05417f927c9f21084f913ffa4d8f98821108427d1f01106c7fff47c64,0x10421081087ffca0cd37c84f906340fe318c0318fe3f8cc818ca518c6318c0318c84203e00100000120f81002808010000000847bc2018c0307c050000021240,0x7f1fc661fc7f18c6318c7f1fc681fc6318c611bc6118c6118c631a4e71886518fe318c7ff8c6030cc3f8fe31846318c631fc631a10f784631843f0cbff923ff,0x1ef1fc630e7ff294420843f78fe318fe318de738cc618f1f18cc318da318fe318fe3f8c63f8fe330c78f8c6318da318c631806018c63004601e73f1fc7918c63,0xd8c180610080010e039c2739ce7c0ce7380e7198e53800539cc530c2019ce101ce729ce819ce319c073800719ce338c6018def08c630e529420420843f20d03,0x2f085e10fde1fbc2f084e729ce841ce811ce3f9ce4223e7381273a4e339c277a4ef39cef7842f7846039da010000c1b0648320303000100401004000004ffe9,0x4242108210846fdbf1084210842689294a7ed6b5bf10842c88842108421084108422108449c3ff8427f9d073a3e73909f27d04f9cff4210827fe44bce70bd0f,0x104ffc8908501084210843f087e108421085084210842044113e4f9088cff3f4ffe948529084214043f78442109294a442108842108410842210844210840842,0x3e8ffd08fb51f47d1f4fd29ca53f4e7e847fe217d290ffe127c9f411084209ff90210a02108421084214210827fe44a5290a4284211f27c84f93e827ffffa108,0x1ad6fc421088421084210421088421108421294a50842084f909f27c9f27c9f10842408421085f10be84210d6fdadf88424ffe9421086a3ed6b5bf423e847d1f,0xe731e45919e86b41ff800007c004bde0683e30004200c0018003108424a529108422108410842210846b5ad68842109ad6b484211bf6fc4210842109294a7ed,0x329fa539308464a49ff90a6697e0314a629cc74c929ca6524e4d8918c21192927fe4f83fffa4ff1180731fed6b5ad319ad6a10d435bff98c66e0c621240ffcc2,0xc822088411a822088214a528842294a5f94a5f95a669bedfb7ed6fda607c1f07c1f683e06ffe0f80c0680c630000035bf07c0603406001a000002014c000129,0xa5294a5294a51084210842289294a4a529442108210842108421084210844230040300c200000135a2127ff6b5a4235a2114ad68cdffb5a66b4c9ffd266b5ad,0x4f13c8f214e72944210845294a57bca839d0239c4210848124e74a10840842105e709def0bc2f0bc2f0bc22108494a52210844210821084421085294a2288a5,0x49ce0f88a7398e937da729ca7398a6004073840739ca73a04738fe701ce001c673bcef0bde02cb000010239c4939d221084f39def]) (hintWords 512 56 [0x41339c1a660a099cdfd2b01108486a661da466c399c822994d8c633194f3fa44717a15a32f688aa8a2793c9fa127978bccd6cb65b2d9d0335b39f443373ec0,0x256b6271389c4e251231188c4626c6b1b1ab3b1d8c59e31188956bd5360c471389c4e24a25128c4623136352763b18b3c6234ea34ee32f164c05767209b50f,0x70433604f27ec1b2d9d86ba15af346bf3f0c34300aa5f459c8be5f2f97ccc6633198cc663a9d4e271d7430e271472391c8e472391c8e4fa7f5daa389c4e271,0x195be62866bd1c8ed84311c8e45a2d168b70b85c2e145b85c1b1])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6_5 := [[U,GJ,HY,JF,KV,MO],[BY,DQ,GJ,HY,KV,ME],[U,BY,GJ,JF,KV,LX,ME],[AI,BY,GJ,HY,JF,KV,ME],[BY,GJ,HY,JF,KV,ME,MI],[AX,BY,GJ,JF,KV,ME,NY],[GJ,HY,JF,KV,ME,NF],[U,FE,GJ,HY,JF,KV,ME],[U,GJ,HY,JF,KV,LH,ME],[CE,GJ,HY,KV,ME,MU],[U,CE,CW,GJ,HY,KV,ME],[GJ,HY,JF,KV,ME,MS],[CS,GJ,HY,JF,KV,ME,NY],[U,GJ,HY,JF,KV,NU],[DO,GJ,HY,JF,ME],[BA,GJ,HA,HY,JF,ME,NY],[GJ,HA,HY,JF,KZ,ME],[U,BA,GJ,HA,HY,JF,ME],[GJ,HY,JF,KV,ME,NN],[U,FX,GJ,HY,JF,KV,ME],[GJ,HS,HY,JF,KV,LX,ME],[GJ,HY,JF,KV,LU,ME],[AI,GJ,HY,JF,JJ,KV,ME],[GJ,HY,JF,KV,ME,NM],[FW,GJ,HY,JF,KV,ME,NY],[GJ,HY,JM,KV,ME,MI],[AX,DC,GJ,HY,JM,ME],[AX,GJ,HY,JM,KV,ME,NY],[GJ,HY,IW,JM,ME],[GJ,HY,JM,KV,ME,NY],[U,GJ,HY,JM,KV,ME],[GJ,HY,IZ,KV,ME,MI],[AX,DC,GJ,HY,IZ,ME],[AX,GJ,HY,IZ,KV,ME,NY],[GJ,HY,IZ,KV,ME,NY],[U,GJ,HY,IZ,KV,ME],[AX,DC,GJ,HY,JF,ME,MI],[U,GJ,HY,JF,KV,MI],[CJ,GJ,HY,JF,KV,ME,MI],[GJ,HY,JG,KV,ME],[AX,DO,GJ,HY,JF,ME],[AX,GJ,HY,IW,JF,ME,NY],[AX,BA,GJ,HY,JF,ME,NY],[U,AX,GJ,HY,IW,JF,ME],[U,AX,BA,GJ,HY,JF,ME],[AX,GJ,JF,KK,ME],[AX,GJ,HY,IW,ME,OC],[GJ,HY,JF,KV,LJ,ME],[GJ,HY,JF,KV,ME,NE],[U,FB,GJ,HY,JF,KV,ME],[FB,HY,JF,KV,ME,NE],[U,FB,HY,JF,KV,ME],[U,GJ,HY,JF,JH,KV,NY],[U,GJ,HY,JB,JF,KV,NY],[U,GJ,HY,JF,KV,KZ,NY],[U,GJ,HY,JF,KS,KV,NY],[U,GJ,HY,IW,JF,KV,NY],[U,GJ,HY,JF,KV,MC,NY],[U,BA,GJ,HY,JF,KV,NY],[U,CE,GJ,HY,JF,KV,NY],[BW,GJ,HY,JF,KV,ME,NY],[BW,HY,JF,KV,ME,NY],[CA,GJ,HY,JF,KV,ME,NY],[CA,GJ,JF,KV,ME,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_5 : LevelN true n38_T 6 n38_d6_5 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 962 (hintWords 32 102 [0x13f318c631806394e62846138ce7394e740ce718ce41a4e707ce339c671c81f39c123984601cc737cc0000490240603400000000180701ce139ce739c4701cef,0x8020080000097ff2335a6018a040008380e709ce7398e739da039de0080073840739ca73a04738c8701ce001ce339c2779ce77bc217bc09318a5318424ffff,0x719cef3bde019ce539cbff80e510862198e6061bff8c230b641f84f239ce539d07408e7190f239c1f38ce779de5694c001ce50000d37da669a40c80c068008,0x1ad6b4c421082f885f110846908421080ffdad0150007cc000000fb400014a5294a230b18c17090240007ca02008000001000e7080f239ca73a04738c8701ce0,0x7cc0000a5294a5c0da3c63e0f8000c60681a0004a52000120300a0c00400000000000298a6118584a529481200100400042109ad335a6114494a52210846,0x40101e73bde5795e2789e0780e719c07384e739ce729c073bffff800007fe0300a0183e30000318000298a6f8da3ffffff83e0ffc681a00007d26300a801800,0xcd337ed34bfffe7f9f9bedfe3f8f98c6c1bf86ffffffd256e52669bed37e4933659924c600005903e0f9800fb40000000000c029ce511ce21084249ce0280a0,0xff39ce539d08388e7190ff39c1239c67384ef39cef7842f78407397ff29ca26e1a2188b81b5a201c1ffffe308c26335ad6fdad6a112fb5b86b70631092ce64d,0x3e3ffffffc8611865f418611865f19ce149c4317ce0cfde33fcc590c5296652c9bff3188434a41ffc210fd1f4210421084267f9fcbf20c8210a02123c21ffc21,0x3e6f9be3f8c7f1fc0094920483fff801f91c1ffc91ff9be691be3]) (hintWords 512 56 [0x8a30180c0604518114606e23bb7db6d769b7851a0ca6832994cb0a8542a146532c2b6d0a32a391d1b32ed36bb46d369148a2894a35b3d91a8cc66411d2308a,0x305828b45b85c265863821865ddef9329940a050884426ed09bdc0ef377ba3198ca7b93198ca7746c14ca65329369b48b45c72e70cb930229708a4522914])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6_6 := [[GJ,HY,JF,KV,NY,OB],[CP,GJ,HY,JF,KV,ME,NY],[CP,GJ,HY,JF,KV,ME],[BI,GJ,HY,IW,JF,ME,NY],[FY,GJ,HY,JF,KV,ME,NY],[GJ,HH,HY,JF,KV,ME,NY],[GJ,HY,JD,KV,MC,ME,NY],[GJ,HY,JF,KV,LZ,ME,NY],[FV,GJ,HY,JF,KV,ME,NY],[GJ,HD,HY,JF,KV,ME,NY],[GJ,HY,JF,KV,LE,ME,NY],[BA,CL,GJ,HY,KV,ME,NY],[BA,GJ,HY,JF,KU,ME,NY],[BA,BI,GJ,HY,JF,ME,NY],[FK,GJ,HY,JF,KV,ME,NY],[GJ,GV,HY,JF,KV,ME,NY],[GJ,HY,JF,JN,KV,ME,NY],[BT,GJ,HY,JF,KV,ME,NY],[GJ,HY,JF,KV,MB,ME,NY],[FH,GJ,HY,JF,KV,ME,NY],[GJ,HY,JF,KV,LF,ME,NY],[BI,CL,GJ,HY,JF,KV,ME],[AU,GJ,HY,JF,KV,ME,NY],[FS,GJ,HY,JF,KV,ME,NY],[BI,GJ,HY,JO,KV,ME,NY],[GJ,HY,JO,KV,ME,NY],[BI,GJ,HY,IX,KV,ME,NY],[GJ,HY,IX,KV,ME,NY],[GJ,HY,JO,KV,ME],[U,GJ,HY,JF,KV,KX,ME],[U,GJ,HY,JF,KV,KY,ME],[Q,GJ,HY,JH,KV,ME],[GJ,HY,JF,JH,KV,KZ,ME],[C,GJ,HY,JF,JH,KV,ME],[U,FI,GJ,HY,JF,KV,ME],[U,GJ,HY,IW,JH,KV,ME],[U,BB,GJ,HY,JF,KV,ME],[U,GJ,HY,JF,KV,KW,ME],[E,GJ,HY,JB,KV,ME],[E,GJ,HY,JF,KV,KZ,ME],[U,BU,GJ,HY,JF,KV,ME],[U,GJ,HY,JF,KV,MA,ME],[U,CE,GJ,HY,JB,KV,ME],[U,GE,HY,JF,KV,ME],[S,GJ,HY,JF,KZ,ME],[U,FT,GJ,HY,JF,KV,ME],[U,GJ,HY,JG,KV,ME],[U,GJ,HY,JE,KV,ME],[C,GJ,HY,JF,KS,ME],[U,AV,GJ,HY,JF,KV,ME],[U,GJ,HY,IY,JF,KV,ME],[GJ,HY,IY,JF,KV,ME],[F,GJ,HY,JF,KV,ME],[U,BW,GJ,HY,JF,KV,ME],[U,BW,HY,JF,KV,ME],[U,GJ,JF,KK,KV,ME],[U,CA,GJ,JF,KV,ME],[U,GJ,HY,JF,KV,OB],[U,GJ,HY,JF,KV,LY,ME],[U,FY,GJ,HY,JF,KV,ME],[U,BC,GJ,HY,JF,KV,ME],[U,FV,GJ,HY,JF,KV,ME],[U,CF,GJ,HY,JF,KV,ME],[U,FK,GJ,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_6 : LevelN true n38_T 6 n38_d6_6 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 687 (hintWords 32 102 [0x3ff9ce149f1f39cf9f993294a5fffe5ffcbff97fe33fce634845388a3f88ff18d3f4981208c61fffff19d3f4c8e739cc73e0ff39ce6f9ce339ce03a5e719cef,0x3e197ce70a4ff917e210e4219ced2b7e1f9ce349c47398a6187e339c2938b0948129f853f39c293ff0639ce5698e7fb4673fc7f29883f8ce70a4e239c5f488df,0x4212529494a52884211084214a5288421108427fe5314df1fc7ffffffffffff8d0347fffffca64fd25695a2c0b094a529fa53f27c89ffcadffc3f91ce149e55,0xef3bce239ce6388e62846138ce639cc7ffce0398e539ce76946769ce019ce9387e33fce6f8843148b217ce769fe9380e6394e7398e539ce1f94a52884210842,0xd2300611852704be3f87e13fce73fe4739c07380e739cc729c67f9c0779c67380e739da729f0711c0779de70483f09e4739fff380e739c0739ce63a0e6390e0,0x26594e652c9bff34a43ffc7f18fff97ff2f9bff30fff1ffe118c2118c2138ce701ce7388e539467388e701de719e5231a473fc62394433887f97fff90fe0,0x7e13fce209c671fc213fce23c8e731ce739ce63fce339dbf39d2779c674800000240303e030c006fc0300c6000066]) (hintWords 512 56 [0x329963989b4d76186a3570cd58835194ab8762b178265281970c77e1707830c34e14d459c270219be706f1c0658660ed15332efccb0c706f0cb0c70195b516,0xe436a2cc145b01808a45379bc9ddda7776994ca0502844271dbfba6fee1bfba6fb198dc63414b8dc5e21a09668341a38852861a0ca6532996150a85432150c,0x1df9259])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6_7 := [[GJ,GW,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,MN],[BW,HY,IH,JF,KV,ME],[BW,GW,HY,JF,KV,ME],[BW,HY,JF,KV,ME,MN],[AF,GJ,HY,JF,KV,ME],[EG,GJ,JF,KK,KV,ME],[AF,GJ,JF,KK,KV,ME],[CA,GJ,HY,JF,KV,ME,MP],[GJ,HY,JF,KV,ME,MP],[CA,GJ,GO,JF,KV,ME],[BN,CA,GJ,JF,KV,ME],[CA,GJ,JF,KV,ME,MP],[F,CA,GJ,JF,KV,ME],[GJ,HY,JF,KV,OB,OD],[GJ,HY,JF,KV,OB,OE],[F,GJ,HY,JF,KV,OB],[DK,GJ,HY,IW,KV,ME],[DY,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,NO],[GJ,HY,JF,KV,ME,NX],[GJ,HY,JF,KV,ME,MW],[GJ,HX,HY,JF,KV,ME],[DZ,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,NL],[FA,HY,JF,KV,ME],[X,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,NV],[GJ,HL,HY,JF,KV,ME],[EC,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,NH],[AA,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,NR],[CE,DK,GJ,HY,KV,ME],[DV,GJ,HY,JF,KV,ME],[DK,GJ,HS,HY,JF,KV,ME],[GJ,HS,HY,JF,KV,LW,ME],[DW,GJ,HY,JF,KV,ME],[EZ,HY,JF,KV,ME],[DU,GJ,HY,JF,KV,ME],[EX,HY,JF,KV,ME],[DX,GJ,HY,JF,KV,ME],[GB,HY,IT,JF,KV,ME],[DX,GB,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_7 : LevelN true n38_T 6 n38_d6_7 :=
  levelStep_fast (nl := 167) (nx := n38_x5) (hintZip n38_h 1149 (hintWords 32 102 [0x6308c2308c6308c6318c7f1fc7f1a06318c6118c6308ce729ce819ce319f273824738ce709c6739c6308c630a4e71a06518c6318061184631806318c2318c63,0x3e3ffc7f18ff9cfc7f1e46318c7f1fc7f1fc7f18c6318c6791ce7398e538ce2380e7318e779c67187e31a06318c63f8c7f97c6318c2318463187e3f8d03f8c63,0x300c7f1fc6630c78f8c6618c6d18c6318063f8fe3f8fe318c6318c0300c6301ce539cc239c6749ce6380e7380673bde7f8e40003e9383ff967f994b26ffcdf,0x24339def39cf83fce731ccd38ce731c633fce7fc8e719ce718fe318fff000000480607c061800df806018c000001f37cdf1fc63f8fe007fff07c1fffc7f18c63,0x1e17bc24204010000939c08014630086000063035a217fff6b5bff908d68ccd297ed6885ff9e4739ce63fce619cedf9cf23bce339cf83fce731cdf39c6791ce7,0x6318c67380a0124e70140500c0219cef78c0301ce539cc239c66308e7024e339de7394e7308e71a4e701c0339def39ce539d07408e71fce4464e7024e339de7,0xe0394ef38cff47d042108427fe826739ca3ff410842042108421084210842108427394e740ce718ce41e4e707ce339c6718c611846318c6939c681946318c60,0xe339c2779ce77bc217bc2420100024e70206500c021800018c07381a939c06014030086738c0301ce539cc239c6d3a4e701c0339def3b4ed6e4e7398e538ce2,0x1ef79ce343caf1bc4303de319d29210c629442ffda2108e729ce6c1c4738d27380e019cef79f0749ce731ca719c4701c4779c6739ca73a10711ce3f9f2738127,0x1ef79ce343ca31bc4303de319d084208421084211044a529421082108408421084210842108421085e308c6318de738d0328c6318c0318c673000739c087bc2f,0x1ef39deffbd0f23c8843c2f7bde17810f785ef081ef7bce71a06578de2181e17bc6379fe8fa0842109ff92529491ffa08421021084210842108421084217bc2f,0x210f785ef085ef7bce77a1ff791e4785ef]) (hintWords 512 56 [0x51a09c0c145b05828b45b85c2e070381c065d8a099ce0e83079ee060b85c1b132b7dbec06037dbe8a45379bc826737f9cde6037933cde66f509cb4cf290899,0x249243198cc6633198ccc663118cc6633198cc6d23142a150c8565a188e4736a2cda8b36ba5d1])) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6 : List (List Nat) := (((n38_d6_0 ++ n38_d6_1) ++ (n38_d6_2 ++ n38_d6_3)) ++ ((n38_d6_4 ++ n38_d6_5) ++ (n38_d6_6 ++ n38_d6_7)))
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := (LevelN_append (LevelN_append (LevelN_append n38_l6_0 n38_l6_1) (LevelN_append n38_l6_2 n38_l6_3)) (LevelN_append (LevelN_append n38_l6_4 n38_l6_5) (LevelN_append n38_l6_6 n38_l6_7)))
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 492 = n38_d6.length := by decide +kernel
def n38_d7_0 := [[BR,GJ,HY,JF,KV,ME],[AS,GJ,HY,JF,KV,ME],[EV,GJ,HY,JF,KV,ME],[CR,GJ,HY,JF,KV,ME],[GJ,HY,JF,KQ,KV,ME],[BY,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,LX,ME],[AX,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,MC,ME],[BP,GJ,HY,JF,KV,ME],[AP,GJ,HY,JF,KV,ME],[GJ,HZ,JF,KV,ND,OJ],[AS,EW,HY,JF,KV,ME],[CR,EW,HY,JF,KV,ME],[GJ,HY,JF,JW,KV,ME],[GJ,HY,JF,KV,LL,ME],[AS,DT,HY,JF,KV,ME],[CR,DT,HY,JF,KV,ME],[DT,GJ,HY,JF,KQ,KV,ME],[BY,DT,GJ,HY,JF,KV,ME],[DT,GJ,HY,JF,KV,LX,ME],[AX,DT,GJ,HY,JF,KV,ME],[DT,GJ,HY,JF,KV,MC,ME],[GJ,HY,JF,KV,LP,ME],[GJ,HY,JF,KV,ME,NG],[CE,GJ,HZ,KV,ME,NG,OJ],[GJ,HY,JF,KV,NG],[CE,GJ,HZ,KV,NG,OJ],[GJ,HY,IQ,JF,KV,ME],[ED,GJ,HY,JF,KV,ME],[EV,FG,HY,JF,KV,ME],[DS,FG,HY,JF,KV,ME],[FG,GJ,HY,JF,KV,ME,NY],[U,FG,GJ,HY,JF,KV,ME],[CE,FG,GJ,HY,KV,ME],[AS,HY,JF,KF,KV,ME],[GJ,GZ,HY,JF,KV,ME],[DA,GJ,HY,JF,KV,ME],[GJ,HY,JF,KF,KV,LX,ME],[AX,GJ,HY,JF,KF,KV,ME],[GJ,HY,JF,KC,ME],[BE,GJ,HY,JF,KV,ME],[BE,GJ,HY,JF,ME],[GJ,GX,HZ,JF,KV,ME,OJ],[GJ,GY,HY,JF,KV,ME,OJ],[GJ,GY,HY,JF,KV,ME],[GJ,HY,JF,KV,LC,ME],[AK,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,MM],[GJ,HZ,IW,KV,ME,MM,OJ],[D,GJ,HY,JF,KV,ME],[BR,HY,JF,KV,LQ,ME],[BR,HZ,JF,KV,ME,MH,OJ],[AS,BR,HY,JF,KV,ME],[AS,BR,HZ,IW,ME,OJ],[BR,HY,JF,KV,ME,NP],[BR,HZ,IW,KV,ME,NP,OJ],[O,BR,HY,JF,KV,ME],[GJ,GX,HY,HZ,JF,KV,ME],[BO,GJ,HY,JF,KV,ME],[BR,GJ,HY,IG,JF,KV,ME],[GJ,HY,IG,JF,KV,ME],[BL,GJ,HY,JF,KV,ME],[BR,GJ,GX,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_0 : LevelN true n38_T 7 n38_d7_0 :=
  levelStep_fast (nl := 492) (nx := n38_x6) (hintZip n38_h 4473 (hintWords 32 102 [0x250848108441087e108721084210a1084086218843120694a52842103108630852308c2140c2208c2308c61185230852308503084a3084411fc610e46108423,0x10840104c20aa421083f5084204042028420204201042098401080a529484210a529485956b2294a52108490421084a1084210842120433084210a4210d421,0x84a82a0401002008000401004010040198401004090043500428004250042400422004330802102108410842108425415020080100400021980200850009001,0x201001034cd30849108491085f2884217cc2108421084213442109294a4cd6b5a61184210842f888421084212622082210be20884210884211084208421084,0xa5c94cd6b5a6421084142529425294a54210842108699a61084210842481203340d6805f1084200080200802004010000024420244201842014420084230801,0xa529406681ad00100400a02810040000024a507ca5014a5f98a5103e2294a03140101408004052fca52a4a5294a5295a66984529445314a529659cc8a6294a5,0x20f8020084021184211845294a2288421084210842114424a52930842108c2294a510842210842082210822294a51084221084294a5699a6294a5c1640c80b9,0x20000090841f084050848108041083e0083e00802102108408421084212409020080080200021480200850008801004200000908409084080840508402087e0,0x35fd7c1ff82fad5c1ff81dad39ce73bfffffffffc1fd6bff07c1f07c1fffc1fd6bff57d5f57d5fffc05294a421085294a42fc1f0140501004000200802008020,0x120020086610040104c21003e8fa08421084ffc84afff547fe821084904210850108421084210902198421084210fc21404240842108421c84210843c08421,0x1b91844217c63108632112320c8468c93110611886208c4418c4310c64191084208421084212a0c8100400802002008020080200826100020080010fc0100428,0x318114a5114c5294a5c16b5ad725094a5f94a529718c610842105094a509505294a542108421086b5ad1092310923108a3108c310c431086268c421a5294b5ad,0x107c339827f07e9fa13e4f929fffe95ad6b4ffe9f213f29ce729d29ffd29f21084f843f9ce74a06b40d29ff9024a06940e6819d2852d4a52a4a5294a529718,0x4f93f320c23f9024213e9ffd26c60df27c42188449906410884f90845a2a8a92a4a9104fd415064080640404c1304c0804c040040004c00f86a008281a003f,0x68295066b4c8fa108a03e300064010002000907c06060040080000000055ef07c08010031fc001cc6004c600801f00043011efa93e8213ff213e007f2318c03,0x1f020050180d00000000157bc0807c6007c801801f00073180131802007c0028c087bea0010641a3e80201fca3e3a7c34f8c3fffd08fcbff97d1f294652a268,0x2528425084a1091013103f40508091efa8c64210681e404013f320c23f903ff9084fa7ff4989f10862110c41a0a541042213e421168fa000003e807c0040012,0x84325e13cce17fde13fce17bc2f0bd214bc35785ff094a6294a6294a52842121886288a5288b3298a5294a5298bffffe6294a5298a6294a529884320280a0a1,0x3feffbffc217bdefffffffffffdfbbff77ddffb9ce77ddfbb82139506394e6321063a0e630886388e631086390e637c8827cd9ffcf93fff54fcff3d526420c6,0x2fffffffffffffffffbdef7fbbee77ddf77ddf77feefb9df77ddf77ddfbb9cefbbfffbbe8320c4310df2209f37ffff99083188437c3f0a028093e1f903ff87ff,0x1020c8310c437c8827cc9fff39ca7e631505418c630882218dfce7e642108318c4218c1087e1f85014048120733f8433fff210e7e10ff210fffffdef7bdef7,0x21084210844108661084210fc2108506418862188821be0f80c8021003180430001004010040100401000204ffe0ffd20318a02a0c031840110c00840104c13,0x3fff8ff5ffc68f8fe81ce63ffc79f8e6398fe340c62188630843f98d08420842108421104afff5421082108408421ffc21084214042408421087210842108421,0x3fff8467ffd064189f10c46f8fff4a53f4d67518461f87ff7a52fafffff84e3c9fe1f8ea9f9fe7fa65ffc9effff3f4a51f47c8320fe4193e3ad6b5fa11f19083,0x3e427c8427fff213e42fca4f909ff93e217c82209042104417c82213e4213ff4d7e97a52fafea9f9fe7fa65ffc9ef07f204a7ff32106188434a42318423fffe7,0xc008260083e6f989f27e4427c9fffcc427c9f27c9ff9081087f5afcdff9884fffe427fe421035205a4f90842103f20481205084213ffa5084209f27c9f27fe4,0xb9280cd30022100df1080101813004096d5a248922689a90540d07c1f1004202535056a9019a5017e601be10084600840054930101f24c0498040f926004c00,0xa81147f435052a0bf4344310d08419004032d6ffff47c61187ff320c84212dab4491244d13520a81a0c83e2008400100401004008049801300120ad6a04a4c0,0x93990df24e6424c42992649901f048052801f4010d02100000000001f403e0000004012f78100f80021804301400f8c0010803000031810f7a4006fdb212065,0xa2134a9ad52d294a52b4a6108c822088294a5290a4108882208d294ad294a2108c508842295a5295a5294252950509526918461184611935aa4dff98c211935,0xb0000000231003e0046208f75a8da308c631882318fe3f8c6318c63188b02c26b54e042c24932104224c93234ad2b4422b4ad290a8294ad294ad288c230845,0x6b188621ac6107c6b07c63f878308fe1e0c2b18c6b18c0304c611ac611813f001a8000621800062c00ffc6bf83e01afff02c0502c020001f5000018060f83e0,0xa310ca619442188451a7ff4b4a51946d294a52b4a31086308c2818465184630846108c6318c230a1a868862188621a41f0340800c021ad7f1ad691ad6519506,0x6118c6318461294a51084210842114424a529294a51084208421084210842108421484214842128422087e108721084210946d2946d294a52842110c4399443,0x2308c6318c631647ffffff7f46318c6318c62109ca831ca7335073b44331c4730c42388e348862f8d29f9f274a5293fce96a10d1884348c2799c23184e70bc61,0x103ffc72184680a10340c23405a81fc611a02839d0239c4210848124e74a10840842105e709def0bc2f0bc2f0bc2909d0109ca109c410fc213e4213842f8fefe,0x21404240842108421084210843f0842152bf1ffe31ffdd7fffffffd5f8c55f5295757fff50ea840d1f47d01087e3f8d0340c7f41868f8fe81feb5fa063423ff,0x3fffffff8fbdefc63f8fe3f8ffdf8c7f1ffffffffffffbffffffffc63ffa3e8f93e427c9fffd0427ffffa3ff413ff24821084280842108424087e1084210843f,0x2318c4210a10340fe8fa3e330c661ffe3ffc69f8fff1cc639a529fa53f423e3ffc7348d23084690864308d214a47f184690ffffffbd1f7a3ef47de8fffffffff,0x84f93e8225294a108413ff22421084210a02108424087e1084214842108501090210842108421084210fc210863fbfef1fc6318c6318fe3ffffffbfe318c631,0x20085000880100420000154842107d21084080840508402087e100420581605810018043008004ffe0300a058040f800007c1f0016300c00000000210847c9f,0x2318c731847318463084610886348d2340d0318c6318c211846318c6318c6318c2308c2308c7f18c6108c2118c6842102108421084902408020020080008520,0x2108421084214842148421fa021087e50842110439087e10850d4344310fe218be348ff9c8d2930ca828ccd30c4310cc34e7296a10d1884210c2108c2308c23,0x8631a4691a06818c63184611846318c6318c6318c2308c2308c6108c6100f231fc63421081084210842409294a508420421082108421]) (hintWords 512 56 [0x190c8743a190080402010080434008d00401970d868010080402010081c04070381c0e070381c0e01038cc6432968565815170a6622d14cc0542997cba5b2c,0x23944a2521a1444134281346834998989a25991289434251289634250289234218d068442211c8e442212088442391c8c4622914844421cb6583c1d0e8743a,0x128968030129b84a6e361b4da6d369b0d66ba00a67f3e9ecf2773a3219272609c4dcc1362b8d088442c95cb0570515a64442a8966a341a14e6851221108844,0x25128606f378c04a6e129bcdd47180944a6e129b84a30369b4da6d369b44a6d369acd66b359acd66d359b68e29a35168943321905229a11c0e141181bcda6d,0xa6d46a06532994cb3a329966f4c32994be5fa79c8be5f391c8e542391c8e536391c8e45f3953a9b419ccbca14c284fa974aa48a497482592c964a25128952f,0x40a05048140a00ff58aa198cc663353ccc663351e806633198cd4933198ea75ac1a2a74e344ecd0689c1a0cb53344f8d1573455aa668aa996a865a9d48f078,0x502804029600804021a0d258341a0a854852a8a91680410a4a48215209148a28a01008944a091082442091080402050281402050a8140a050081422110683,0x4ca650281b1584529349a4d3c9e1a0d2c2361a0d9387e0381c68994c974ba292e975349a4ca653098b057d228f47d79208faf576b95bad565188c054b06834,0x3b1dacca13f218fca03ea810c7db2a8540a03ea80fa7e3ea45229148a45229148a45229148a45229148a45229148a4522914ca65028140a65036542592c684,0xe42ab74bedb6cb5cb2d52c0080414341a2a954aa552a9556914a45449335a994d6853a9944a552a94c46231188c462b459d48a4])) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7_1 := [[GJ,GX,HY,JF,KV,ME],[BR,GJ,HY,JF,KV,ME,NY],[U,BR,GJ,HY,JF,KV,ME],[BR,GJ,HY,IW,KV,ME],[BR,CE,GJ,HY,KV,ME],[GJ,HY,JF,KV,LM,ME],[GJ,HY,IL,JF,KV,ME],[FF,GJ,HY,JF,KV,ME],[EF,EV,HY,JF,KV,ME],[GJ,HY,JF,KE,KV,ME],[GJ,HY,JF,KV,ME,NK],[FR,HY,JF,KV,ME,NP],[BA,FR,HZ,JF,ME,NP,OJ],[O,FR,HY,JF,KV,ME],[GJ,HY,IS,JF,KV,ME],[EA,GJ,HY,JF,KV,ME],[FR,GJ,HY,JF,KV,ME,NY],[U,FR,GJ,HY,JF,KV,ME],[BA,FR,GJ,HY,JF,ME],[EV,HY,JF,KV,LQ,ME],[GJ,HY,JF,KQ,KV,LQ,ME],[BY,GJ,HY,JF,KV,LQ,ME],[GJ,HG,HY,JF,KV,ME],[DE,GJ,HY,JF,KV,ME],[GJ,HY,JA,KV,ME],[CH,GJ,HY,JF,KV,ME],[CH,GJ,HY,KV,ME],[GJ,HE,HZ,JF,KV,ME,OJ],[GJ,HF,HY,JF,KV,ME,OJ],[GJ,HF,HY,JF,KV,ME],[GJ,HY,JF,JL,KV,ME],[AS,GJ,HY,JF,KV,ME,MH],[GJ,HY,JF,KV,ME,MH],[B,GJ,HY,JF,KV,ME],[GJ,HE,HY,HZ,JF,KV,ME],[AO,GJ,HY,JF,KV,ME],[AS,GJ,HY,IC,JF,KV,ME],[GJ,HY,IC,JF,KV,ME],[AN,GJ,HY,JF,KV,ME],[AS,GJ,HE,HY,JF,KV,ME],[GJ,HE,HY,JF,KV,ME],[AS,EV,HY,JF,KV,ME],[AS,DS,HY,JF,KV,ME],[AS,GJ,HY,JF,KV,ME,NY],[U,AS,GJ,HY,JF,KV,ME],[AS,GJ,HY,IW,JF,ME],[AS,BA,GJ,HY,JF,ME],[GJ,HY,JF,JY,KV,ME],[GJ,HY,IN,JF,KV,ME],[FD,GJ,HY,JF,KV,ME],[EV,HY,JF,KV,ME,NP],[GJ,GS,HY,JF,KV,ME,NP],[GJ,HY,JF,KQ,KV,ME,NP],[BY,GJ,HY,JF,KV,ME,NP],[CW,GJ,HY,JF,KV,ME,NP],[GJ,HA,HY,JF,KV,ME,NP],[GJ,HY,JF,KV,LX,ME,NP],[AX,GJ,HY,JF,KV,ME,NP],[DC,GJ,HY,JF,KV,ME,NP],[GJ,HY,JF,KV,NP,NY],[GJ,HQ,HY,JF,KV,ME],[DJ,GJ,HY,JF,KV,ME],[GJ,HY,IW,JF,KV,ME,NP],[GJ,HY,JF,KV,MC,ME,NP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_1 : LevelN true n38_T 7 n38_d7_1 :=
  levelStep_fast (nl := 492) (nx := n38_x6) (hintZip n38_h 4718 (hintWords 32 102 [0xff3a5324fd2f7fd394fd286a1a2188621886907c0d02003100421a53f1ffe9199a5195061986218866184201fc3f1847f0fc61f8c63f8c6100c2098c2398c23,0x3f54bde949ce9927e97bc09c83e94fcc84186210d2908c610853f19fe3f8427fa5064184910c5ff8d3f4a53f4a46118529fa7ffaa5ef4ffe309c3938c290d529,0x5f1085f98842fa108435a36b4621093ffa508421a81b5ad68c68ffc7f1fd1ffa07ffa0681cda818c7f1fc68ffc7f197ff28fff6a06347fe3fa1034fd29fa529,0x8421084210850944509485294a5210842126421084421084a52942108213e927c84fa09f27c9f108424084210842f884410be217d22f8842f9442f885ff8be4,0x840541501b00c600420084010c00100401004010049908008040204132000401005298a5298a5294a5294842104509445214a529485ad6b5314a5294c5294a5,0x2a0a80d80630021004200040100401004010800100049080a9080310a0290802104011020310010080400418360c421084210842540422404214052180120802,0x8131024104221042208441090240a3e8f9084210842541507c08010040108021004010041004404c8024c042008801080084209808001080c1b062108421084,0x3e79190831884325e13cce17bc27385ef0bc2f0bc2f0bc28320c211842118421144210a66108421084210846108210a529499083184210846108421108149024,0x3e427c84f93e824bf39ce7294bf297d08ffc84ffe729264192432920890a481fc8329042139506394e6320c7398c2218e2398c421c873110434a5f3e4f294a47,0x252921084108422421084210a02108424087e108421904210842508421084210842108435084218fe31fffffffddf8ba31fba318c5d10842547ca8fa3e8f93e4,0x26008106418862188821932fe7394c8c62a0a8318c61104431a5fce73231908318c421086084320fc280a02409033f8433f843f087e10a108410842108421092,0x12f7fd2997ff29673295648320c4310c4fa09f34be0ffc06301060188021000f87e0083e1f802008020080010265f07fe9018c501506018c2008860042008260,0x1273a5effa532f8252fe640aca5f314a631086948339842197e47fcbe109ff247ca629a4621886fca5297e529866194bf2fbe527fff209c393c8320d5323fcf2,0x10802108021004201f40088034809a00419072ffe432106327fe3f8c6318fe3f93e4f8c5f1107f27c84f94bf40d03220681a06320c8319104fca52fca527ca4f,0x85290bf310441105fc108d00338c7fff18c60183e4310c42126418468207fff901542008fa3e808424f93e822000fa3e827fe8a82a0c800800100f83e0202b2,0x13000c0082600801f024041004007c040000007c6000c0400000203e00024f783e00086028c02000c02808018c0d180680031fc248423df2110451904317f04,0x2b5026a6004a501b2600b2201b0528039018139cc01016a5ad715c60a5c541507ca02941807c09ad415aa406f840529806c0802f980528008020050200802260,0x6418465314dff9bff318a5356b5a98a531bff34d13422652cd06fa27344e689fd05a96b5c57182971505419280a50601900100400a04010044e6004c1902415,0x302c09a228b02c0882208a629842c0c42c0c4228c4268d294a4c529b0310842c0c64190651908310c4320c641930310b03108c3088a3108421e0621606210462,0x10a001ff829f07c00a7fe0580a0a0040003ea000000000000000000b4f801f00005003bad0291802206440000000882202b4ad4d6a9694ad49264414a499264,0x81204b42d09826094297f4f83e0a00a0c0080a53e0a51205d0a029680a5040110c0083e0a03e000401004010040100000980205802007fe0050a006080a7c00,0xe10842f790240fc3f0c821298a610b0210b0210a651084230842c0842108a210842104214a529314a6c084210b02c0842108812048128482084420844108821,0xfffd647f9e5229658213124bc2799fff0be4f09cf20be4f0be417fc35786af0bfe1084a5294a521084210a4fffffafe520842108641084257bc212542990641,0xb239e45294a42109279ce1795e17842f0848f0d5e17843509ca109021388213fc213e4213842f084e5298e539a4529ca790886388e6c108721f0429719ffcf9,0x200802008020000154842107fe108405087e408420f8821083e100420a7e80a028028280200050013ff8280280c0103e0000000000000000014e7290e7214a5,0x3f90873f087f9084a497ff2294a52108429421f84a1084249fc2108421f84210fc3f094240903ff87e10842108425294a421085294a42fc1f014050100400020,0x21084290843f08425084810844108721084212fcbf26098214b84fff9ce53f364a5294d936044110d8fe73fc94a52e704260210fc3f0a025090240e67f0867f,0x260080a42965ffc8a52948421021f84a000424f84210cfe1084210fc3f0800409021087e10073f08425294a421085294bfce7e5294a421081084210842108439,0x2120421084210872108421087e108425f97e4c1304f94bfc7c1f07ca02941801009ffc1ffa406f940529806c080221801080010040100401004010002098020,0x27394cd3ffcd3f908427c210d6a1ad4339ffe4093e1fe439f867f9fd1f410842109ff9095ffea8ffd042109f90421084214042108421084240866108421f8428,0x2a5f94c5ffcc4310dffca52fcab3acc330fc3f97ff293df2fd6bffffe138727f87e1aa6a7f9fe97bfe94fff9cfe52fd7f527c9f27fffffeb5ad7fffffe427e53,0x839e0831fc7f193e4f93e317fe227c78213e4f909f213fffcabf94a527be5fad7e939d2f7fd29f833904a55f98a53188434a410fe739d4210ffff3ffff084ff,0x7f193e51946428ca328ca328c8518cbf2fca317c4528fe5f94bf217e518bf3294a32606420f181e30329472ffe581908418f18c60721fc64f8fe4f8c83f8c83,0xc3108c3088a31090310c431086240c421a5294a108418621084618c4218c8448c832110321061188611906310c6320c841907ffffe32107f1fc64f8c8320c7f,0x48400c8004050200102108434cd32108421150210900505015080210200906048150210042006681ad020c00200802008020084002028020400080010842042,0x1f01013f82a9ad41faa41240112011204901398108421a66990842240a8108021003340d6800844c08021080200802100020004a100aa100420a02a02032040,0x31800018c60f8c6638e6719863aa467f9c6390d0318c0318c6348c7f18c601fc6398c6308428401009a2a8a926007e6425484a9104fe40098015a83f507c08,0x91806900084c1b06110533904717fe4213e721fe927d0427e4411044ffc9f0033fffd3fffc631806049124213e4990611fc81fffe41930319be318c6618c63,0x6638e6719863aa467f9c6390d0318c83f8c6398c6301300018401001f013ff000000001f180030000020004f8000f80023826700800aa407f9c009010020063,0x6ffff20000000000403e0018e099c06002a901fe70024018083000000024007fe0002401807200064c0c6618c6318fe3c8c7fffc6018c6318d231fc631ffe3,0x403e3003e400c00f800398c00420a82cce829cbffa1073a4a82a000699a6ffc8320f3ffffff44900403ff92248422681847f4050847fe8023e028006019a0,0x248923fffffffffe4639a6791a4649ce90006420d08f864398e41020a02801f021a001bff47c00000004000007c000010002100003e0014e099c05002a901fe7,0x273ffff3fce7ffce7f93e721fff39fffffff5fd7e0f9cffffc1f07c1f07c1f784e7f85fffbfeffbfff7ffff7ffef03fe0420a6299a669bffcffff97d0040252,0x33398039024139cc01056b5ad6b5afffffd6b507ebfa83e0f83e0f8135a841fafea901be5017e601be200be604e6004c1304c1304c13980130012008260083e7,0x3e307c7f18c631a4631cbe3f8c6318fe31cc6318ff5ad6b5ad6bfffff5a82b506419064190026098260982609ce6004c1902401ad409a9805c9406c9802c8806,0x44ffc8420d03fffff4ffe02012449084990611fc81413fff9064c0ca31986668c631986318ff218c681fc6331c7338cc31d5233fce3190631fc63fcbff90fe3,0x84110463904711be421ce92a0a818c44]) (hintWords 1024 51 [0x8e5948e2388e2389f27c8e5788e2388e2388e27d6c27d795d164568685d15d5e1775d0295d9755d1671e1635cd72571595c4655c55d5c16f5a566589601c872,0xba5f8bb2e8bb2dcba28ca328ca328ca328ca35f8a35f4b62d8b62d8325f17b5e8711c4711986619866198661d47519866198661996d198661d4755e57523968,0xb92e4b92e5872e4b92e58f62868619806297b6398d6298c62d8a5f478625885e8656158461c2a619856117f5f02a0a97b60d826058014451144511457f2f0ba,0x12d00802008c34b4290a4290a4290a429640c2208c2208500a4c11748212c820a829208c0300961745d1286318cbf2fd902206318c632fc6363d8b2e57e2e4b9,0x5369595329a4690c66452d68da3155a2685a00a59f4b4c3004010819e6759c66d9a6642a0c96166197659956519364991120c40c8320292d080201200a00802,0x1a8691b118c6318c636c1af18c630c9980a8cd315ae6b4c56b0cd3159c6adaa335966a4cc6a1a83159268da31485269ccb318c6698c6318c614c5314c530a853,0x19c659c06fdbe6e5bd0a9bc6edba6e5b80c8781e1636bdb76d9b5655b466593194656b1a21785e338ce6cc5e179b2338cd1785e334ce3385e178ce3385e1c872,0x82209c6714d2711bb348cf2e4b96ccb92e4b92e4b96b8b92e4b9345c36e88e239652388e6c89f27c8e2388e2388e6b49f27c8e711c36e5646c0681a1b9709c1,0xa529482771db28ca5209da1d0d828c82765d875c291886275862755d474c4a18862749d1188627404a129cf361ce734a5730621884a72dca724a372088209c7,0x781e0785f47859c781e0781e1c7294a514c537acd828ca3294a514c827a8537a42a155e879dce799e5791e3789e11445278051145df148d8759cd77851145dd,0x20520a0480e02806007fdfe7f5ee7b5eb77dda73d2e7f1fb7e9f97e0784b9f71e1f67d4781e1f47cc781e1f27c5f07bcd71e0787b8787b4d8360d8360787b078,0x15c6218a02164597f9f020a0c188621660b82a09805fd7bde77420881e0628d68])) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7_2 := [[BA,GJ,HY,JF,KV,ME,NP],[CE,GJ,HY,JF,KV,ME,NP],[GJ,HY,JF,KV,NP,OC],[CK,GJ,HY,JF,KV,ME],[BH,GJ,HY,JF,KV,ME],[BW,HZ,JF,KV,ME,NP,OJ],[CB,GJ,JF,KV,ME,NP,OJ],[GJ,HZ,JF,KV,NP,OB,OJ],[CO,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,IW,KV,NP,OC,OJ],[FY,HZ,JF,KV,ME,NP,OJ],[FV,HZ,JF,KV,ME,NP,OJ],[GJ,HZ,JF,KV,MJ,NP,OJ],[N,GJ,HY,JF,KV,ME],[G,GJ,HY,JF,KV,ME],[O,EV,HY,JF,KV,ME],[BS,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,LS,ME],[GJ,GT,HY,KQ,KV,ME],[AM,GJ,HY,JF,KV,ME],[AY,CN,GJ,HY,JF,KV,ME],[BZ,GJ,HY,KQ,KV,ME],[BZ,GJ,HY,JF,KV,LX,ME],[AX,BZ,GJ,HY,JF,KV,ME],[AT,GJ,HY,JF,KV,ME],[GJ,HY,JF,KN,KV,ME],[GJ,HB,HY,JF,LX,ME],[GJ,HZ,JM,KV,ME,OJ],[AY,GJ,HY,JF,KQ,KV,ME],[AY,BY,GJ,HY,JF,KV,ME],[AY,GJ,HY,JF,LX,ME],[GJ,HY,HZ,JF,KV,ND,OJ],[FO,HZ,JF,KV,ME,OJ],[BG,GJ,HZ,JF,ME,OJ],[GJ,HY,HZ,JM,KV,ME,OJ],[GJ,HI,HY,JF,KV,ME,OJ],[GJ,HY,HZ,JF,KV,ND],[FO,HY,HZ,JF,KV,ME],[AX,GJ,HZ,JF,KQ,KV,ME],[BG,GJ,HY,HZ,JF,ME],[BY,GJ,HZ,JF,KV,LX,ME],[AX,BY,GJ,HZ,JF,KV,ME],[GJ,HY,HZ,JM,KV,ME],[GJ,HH,HY,HZ,JF,KV,ME],[GJ,HI,HY,JF,KV,ME],[CR,EV,HY,JF,KV,ME],[GJ,HY,JF,KB,KV,ME],[GJ,HY,JF,KV,LO,ME],[EV,GJ,HY,JF,KV,ME,ND],[EV,GJ,HY,JF,KV,ND],[GJ,HY,JF,KV,ME,ND],[GJ,HY,JF,KV,ND],[ES,EV,GJ,HY,JF,KV],[EV,HY,IU,JF,KV,ME],[EV,GJ,HY,JF,KV,ME,NY],[U,EV,GJ,HY,JF,KV,ME],[GJ,GS,HY,IU,JF,KV,ME],[BY,GJ,HY,IU,JF,KV,ME],[GJ,HA,HY,IU,JF,KV,ME],[AX,GJ,HY,IU,JF,KV,ME],[CC,GJ,HY,JF,KV,ME],[AZ,GJ,HY,JF,KV,ME],[GJ,HY,IU,IW,JF,KV,ME],[GJ,HY,IU,JF,KV,MC,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_2 : LevelN true n38_T 7 n38_d7_2 :=
  levelStep_fast (nl := 492) (nx := n38_x6) (hintZip n38_h 4191 (hintWords 32 102 [0x44124e720c642009f00523f8d21f8c851946330d0318c631a0631fc63fffe8f8c631a0631fd0318c6868c6538da719463aa467f9c6320c6300fe3f8c6398c63,0x3e4390e4f9cfffffff1ffe320c273902f4907f1906420fe3f8c7f1906421085314c22088237c9f4909f40c83fffff4ffe449124213e44fc9f27c98f9047160e4,0x1294b5ad68c4217c6320c8320c8418c4318c832186112462118621146210843f8c42c8c4208c4320c2321c273fc9f390e7263e7c1fe427c8321cff20c9f1ffe3,0x305294b82cab5914a52fcb8c63124210841505294a52a108c211342108418a12d4a5294a531445114a5f94a5c94a5094a52cd05284ad6b5a248c421884313469,0x3f18c7f104411ffe3f8c6d1b7a318c6d18c631046318fe31fc62007c00046208823f8fe2afc6378c6318c7fffffff8c7f1046318aa3154631016a5294b8c6318,0x1dffc63ffc7ffffffffc7f18fe31fc631fc7f104751d5ad18c34c8c7518fe208c6315463afebfad6b4ad6bfafeb5ab475ed475ad47fffffffd6bf1feb5a8ea31,0x22e8ffffffe208c6315462a8c620ffd4a8418cffdd1bc7ffffffff801d5755152be004637747ff8fe318c5d1fc6318fe3ffffffffe318ba31746318c5ce8c631,0xe721084254e7020080100403ce77bc2f0bc2f0bc0f07ea13a0213942139021388213d420085fad2b5ad435ad463abc7ffffff1fea3ad6a31bc631fc5508c631,0x214042408421084210d421084210d421085073a08739084212a73d508420842102f384ef785e1785e1abc2f086a13a0213942139021388213d421085e839d04,0x610a06120c6308c6018123087e308503084a30848308c4308fe308383080211a1084108421084256b5aa1084108422421084210a02108421084810cc2198421,0xa6294a5294a55ad6b114a511565294a5597ffffcc5114a5314a52956b5ad0842105094a5094a52950842108421084208320c8320fe0f81004006020c610fc61,0x91080910805108421180207c020040201001060d8309625896b12d69064060600b32d605816b02da05ad620001f000802008022c0202c800000000005298a5,0x2d600001207c1f300052800b00000000000241f02c0b008000000000002000a007c0010005294a2108421084212409014050080200080200a02804010000,0xd4308a029682a02852d294337f86b7e86fd0d6b5a2108421084212409035a06b402f880401004010401004200000100406880210262108021081f1000200800,0x20084146d0000000df8240f83f4000a50028000000680000000907c1407cc0008400000000002000a007c0010014fd12000a82350d405018fb7ed01004937ed,0x84210842082210822108422108442108210842108421240f8100400802024008021400200840109001f800008120087e008500084a00848008440087e008380,0x2860341405014a5280a00a0003200200801408020080000000000a5294108c2108c2108a21085ca08421084210842a0842109294a694a50c2108423084210884,0x425acd8fb5adf931f203bd00210042108018c0318c6318c6318b02c00ffd60581608020060180000000380e040100300c000002d0b4699a6a50a535240c8286,0xb000000000907c0b02c0200000034000000010005003e0008005fd72594ab2fccb5afed5800dfe3f8599605838b020085a138fe16b32cc21004259560faf02,0x3e0f80a529718c60a529705c83202e4b8c031800100400a028100400000140504ca5280a5280a028325000a0280000016b0031f02c000481f07cc0014a0,0x18c632ec5ad6b5ffeb5ad6b5def7bb18c6294a5294a5294a5294a5294a5295fffc00fa000f901f07fff07ffffffe0f8100f8080ffebad03e0b83e0703ff00000,0x77bdeb18c6318c62d6b5afff5ad6b5ad8c631ce739ce7398c631ce73a10842108420c6318c8421084210ef7bdbdef7bdef76318c6318c,0x2850016202d600020062c0037c0bf80c002fff02c0502c020001f600000000000000027e0050a002c405ad6007c005800b02c0b0140b008000741f0501002c0c,0x3e14050120441fac215ac21f87e147fff27fff2209fffffffffffffd0047fe0ffc8027fe0affe0f8100f8080ffc00ffc20080200803f007fff8400000004fc00,0x3ffffc00ffffffffffffc1fc7c1f6fc1ff83ffffffffffffffffffffe86a1a25896b1205f5ad7f5ad695ad684210d5ad621084b5a7394b5086ac425afebfa43f,0x1ff83fffffffffffffffffffc4b12d6bfad6b4ad6b108425ad39ca56212d7f5a49f2104227d6422d6427c9f250b42d162588b4594ab594b42d0a42a0bffffff,0x4010960483e0a00a0580405fc0020080280801009f0100b010000001fffc1f07c1f07c1f0000007c0007c0007c1f000000001f00000ffffffffff07dbf07f1f,0x200802808010080000060040b0040b5ac0b02c0502c02000a010009ffc140140b0081f0000000000000002d0b412c4b12ca25ad6bf816b4816b280a5a016b,0x400420084010040100413080010fc010042800480080219841308405a1682589625944b5a41f0500502c0202d6602d6602d65014b402d620084b0080602c06,0x5f2884217cc2108421084213441085294a5a8434c2108429884210be221029204840b481110410885f104221042210424090284210421084210950640802004,0x81205ef084a5f94a5494a52942109304c08a5288a6290a5294bffffe6294a52cca5294bf2e084c20280a0a1094a10942128424090280a0286a1a21244212442,0x10840107c20ad42140420404202042020420f84010800042108421082108421084a82a0a83e0004219d40100421fd4010a081786af4d435a84270042040501,0x9f390f5a9104fa6b33d4f3ad6bf3fcf5afd08ffc84fa5e13cce17fde13fce17bc2f0bc2f0bc2f0a10841084210842541f020080100400021f80200850009001,0x2020420f8401081084208421015a802105401f86a147d1f27c9f2209fafffffa11ff909ff87e14050120481f87e1084e5418e539be847ce83d6a2218e239be4,0x2a4a9104f82b398260421009cc0407e75054190201901001082b507ea04010020080fcfe09cc0421088020040100008500090010042100415081010810108081,0x1ef002a0f8100f808000020002600002004c079800101c004651f27c9fad6a0ad4000e433a8020afea0fd6bf7e6afad6b54d4ff3fd32ffe5f4a7ef7d728aa2a4,0x6000000000157bc1f0200407c0018c031807f1a4781986318c6318060a8de3f8d0318c831806318c6018c631d6a0002a0f801f7800faa407f9c00903e0f8120,0xc0fa0000032000000000157bc0807c6007c801fc0000003183ff07c12014060340600100002af783e01808340000000000000300c00f8120c00c010080c8c00,0xa5414256b5ad1086248c42189a34a5296b5adc8c4210c641906419083188631906448c4248c4230c4228c421086618459188411886418468f83e0900a0401a0,0x7918c8318c63f8c7318c6318c7f194a52d4b8c6305294b82d6b5ae4a5294b8c630842108294a52a10844d0842109294b5294a5294c511445294c50972529425,0x681a7ff498831088210cc4fa0a541042264040108308c3f27c8420fe31a075a8c7f78c6418c63f8d23c14633186368c6330c6618fe31cc6330c7ff8fe3f8c19,0x47bea319084]) (hintWords 1024 51 [0x21372e120a464190a5188641886282e111c070291e8780a41d87629462188701dc6218a041dc77801f2208a3188621dce38406218a037fcd27c4825fa0f83a0d,0xe93a4a229c2185021298a6828a7298a6084a71f8b529802004020083e39c01006090080100401008b5004e60f8e5390b5820860d8930d034814360d07d0d1dd,0x290a4f73dcf60c0150a4f33ccf33ccf2234152352c4b8010060f00801008010d034834360d05a0d86b1ac340d20c0d834168341acea288e78506b3a4e982cea,0x20d00200437008020dc3700401360d80080201c07304fc0a8f60c0fb0a825300c03e829300c012931028c7054c74b48b158560b8290a42d2288a3e08a22851,0xdc37034004fd00434006150043400401208340040120801004d8360340d80100478004780040a00802008020080a0286a4c00a4bc0a00438004380e03400436,0x10441103411044190438104300c040d0422c8b4110422c8b4110441132385043850540d0440c294110341104411033f902028340d0340d0340d001004dd00401,0x104410c14108b41d04415040a505415054210537d05304c141d05304c141d052288a4153437905379074150741505415054144e0284f4cc4f13d044102a40d04,0x1f77f08220882208781e0781e0822088220882871f720882208821e078869c586c78869c520852866181488285c2a2092f858f300401028541a80a4d50441104,0x10c88e2220a21154558821f2088232cc514c5032c8225ccb6c14e872191a0c2220c22208871daf535f7869a286065194822221b87a1d35d2e208822088220878,0x5815c5715c5943a2543a24884cb])) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7_3 := [[BA,GJ,HY,IU,JF,KV,ME],[CE,GJ,HY,IU,JF,KV,ME],[GJ,HY,JF,JQ,KV,ME],[GJ,HY,JF,KV,LG,ME],[CR,GJ,HY,JF,KV,ME,MR],[GJ,HY,JF,KV,ME,MR],[CR,DS,HY,JF,KV,ME],[U,CR,GJ,HY,JF,KV,ME],[GJ,HY,JF,JV,KV,ME],[GJ,HY,JF,KV,LK,ME],[DS,GJ,GS,HY,JF,KV,ME],[DS,GJ,HY,JF,KQ,KV,ME],[BY,DS,GJ,HY,JF,KV,ME],[CW,DS,GJ,HY,JF,KV,ME],[DS,GJ,HA,HY,JF,KV,ME],[DS,GJ,HY,JF,KV,LX,ME],[AX,DS,GJ,HY,JF,KV,ME],[DC,DS,GJ,HY,JF,KV,ME],[DS,GJ,HY,IW,JF,KV,ME],[DS,GJ,HY,JF,KV,MC,ME],[BA,DS,GJ,HY,JF,KV,ME],[CE,DS,GJ,HY,JF,KV,ME],[CU,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,LR,ME],[GJ,HY,JF,KV,ME,NQ],[GJ,GS,HY,KQ,KV,ME],[GJ,GS,HY,JF,KV,ME,NY],[U,GJ,GS,HY,JF,KV,ME],[FO,GJ,HY,JF,KV,ME],[FO,HY,JF,KQ,KV,ME],[FO,HY,JF,KV,ME],[EH,HY,JF,KQ,KV,ME],[EH,HY,JF,KV,ME],[BY,GJ,HY,KQ,KV,ME],[GJ,JF,KQ,KV,LX,ME],[AX,GJ,HY,JF,KQ,KV,ME],[AX,GJ,JF,KQ,KV,ME],[U,GJ,HY,JF,KQ,KV,ME],[GJ,HY,IW,KQ,KV,ME],[CE,GJ,HY,KQ,KV,ME],[GJ,HY,JF,KH,KQ,ME],[GJ,HY,JF,KH,ME],[GJ,HY,JF,KV,MD,ME],[BG,GJ,HY,JF,KQ,ME],[BG,GJ,HY,JF,KV,ME],[BG,GJ,HY,JF,ME],[GJ,HY,JF,KV,ME,OF],[AG,GJ,HY,JF,KV,ME],[GJ,HY,JF,KQ,KV,ME,OG],[FN,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,LD,ME],[AL,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,MO],[E,GJ,HY,JF,KV,ME],[BY,CW,GJ,HY,KV,ME],[BY,GJ,HY,JF,KV,LX,ME],[BY,GJ,JF,KV,LX,ME],[AX,BY,GJ,HY,JF,KV,ME],[AX,BY,GJ,JF,KV,ME],[BY,GJ,HY,JF,KV,ME,NY],[U,BY,GJ,HY,JF,KV,ME],[BY,GJ,HY,JF,KV,ME,OG],[FE,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,LH,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_3 : LevelN true n38_T 7 n38_d7_3 :=
  levelStep_fast (nl := 492) (nx := n38_x6) (hintZip n38_h 4435 (hintWords 32 102 [0x9ff9084213e4f9084abde418c84c7c8218b03208820132008c6140c631fc69194a31990318c6347c6418c6318d03a8de320c6368c6518da31946300f2318c63,0x8021a868809108091080510806108421084210421481206810098040100c0c880210001004010048008040080010802100000f910320d3ffa4c52988211046,0xe008400080200802f7fc00283e528125294a508424c131f288a50081f298a5294b82fc1904c0501406064a0294180100008028004050040008401080200fc00,0x2a2218e239be421c87a9104fcc153cce9056a7c9c190201901009784f3385ef09ce17bc2f0bc2f0d5e07fc000a00041000210800000000000000007bc0900001,0x3ef7801507c0807c04000000001500115454952548827ea0a83204032020260982604026020021002a1a8020c87e00fc0107c33983f3c802139506394e6fa0e7,0x123108a3108c31246210c42189a3108694a52d6b5a61844217c631085f18c8448c83211a324c4418462188231106310c4319064ad400001ef000e74832090120,0x7f18cc318c652d4a52a4a5a94a5294a5c6318114a5114c5294a5c16b5ad4c5094a5f94a5297e5c6318421084142529425414a52950842108421ad6b44248c42,0x3f918c601809f27e641847f20484213e44ffe936306f93e410884213e318c151bc7f1a0631807f1fc631806318fe31cc631a47f19878198631fc631806118c43,0x6818c6418e6318fe31906307c6000c802000400000483e030300f90001080000000abde0f810020063f800398c0030c01003e00086023df527d0427fe427c00,0x8055ef07c030106007c1f003e000003f801300c1207c063001f2800603400004002807f000c01801f18c031fc7f18c7918c691fc661e06318c6418c751bc7f,0x1a000000abde0403e3003e400c00f800398c0030c01003e00146043df50008320fff47d00403f947c79f867f187fffa108fa25ffcbe8fa0a5419ad32108fffe0,0x6398c7f18cc3190631a00807fffffff947d12ffe46294c66b4c847ff57bea000c841a11f0e4731fc284211f07d000001f403e00200000240f83e8000a5000c0,0x3ff4989f10862110c41a0a54104221084f8fe31a075a8c7f78c6418c7ff8fe3f8c1f1e47f1ffe318c63f8c63f8c7318c7f18c691fc6630c7828c6618c6d18c66,0x11f40fff18c631a0631a47f19903194a318c63190631d46f190631807918e6318fe31b46328c6d18ca3191efa8c64210681e404013f320c23f903ff908427c89,0x2128c2120c2310c23f8c2098c200847f220641fc84f93e427c84213e44ffe9314a6313e2108842109fabde418c8401320f848398c81c0c8220b1f2086240c63,0x45294c5294a5314c6318c6421084142529425414a52950842108421084208320c8320fe0f81004006020c610fc61184281848318c23f8c0308123087e308503,0xe6324c7398c6318c9488f53ffe9f9cff49b183192934de13cce17fde7f9defc3ccf4bccffbfe5298a5298a5314a5294a5318c6114a5114c5294a5317ffffcc5,0x3f2ffd2919064001ff7ff06c18491245968b264832030300318c907c0d300cd07f3ff88400100401004c8040c900000000000c639706394e636307c1cc2498e2,0x2198421f8421084290000002415480ff3801207c1f0000f03c1f018180186007c4018006180403d40030ce018c00060d8308621a5290241f4a7294a5273a65f,0x84210849888210842210844210811044208824113fca5084208211121087e108501085010848108441087e108721086a908421ffc2108501084a10848108441,0x1a24893f1205f6a7f94b5086fc42ffd21ffc280a0240883f0e42d6b5a2124421244217d021085f68842108421084d108424a5296b5ad6b45f1084210b2221084,0x32df885f24c8924c8d2084424c936b5ad109221092210bed10842fb442108421084268842125294b5ad6b5a2f884210859110842108427c441084211084221a8,0x3fffffffffdbfffdbffffff6b5ad108421084210920481ad035a017c40200802008200802100000080203440108131085f100000012dab4491244d13535aa5bf,0x306318cdf80c0fb408021a8fff3f4e3f86e0c637cd81084d318c4c7c9fc7f1f37cd86ffedfb4df37fffc35a6fb7ff334df37ccdf9bffc18cdfffed335bffffff,0x3e4f9be6fb7ed37dbfffccd37cdf337edffdad335bfffffffffff6ffff6fffffff1fc7db8f98c6f9b06fb7e6ffffffb7ed918a5697e66b5bf6b400fff3f3371f,0xcdfb5ad698c631bedfb5ad69924f90c4234846910217da8219a46b49f27c8939d29ffd29fc929f80094e53fca7e9024154bd2ffa7e9c9b1837d3f308464a49f,0x42108494a5266b5ad308c221084210841084217c44110842084213442f88421084217c421084210842134cd30bed689a2f95ad289a66b4cd69842135ad4ffe9,0xc4f9082113e4c904248842489a669be2688421084210842134494a522308cd6b5a610842164442109f110421085f1104421082108442108d334c248842108a2,0x4248842488a5297e2288421084210842114494a522308a52944210884212622082210be2088a529442108842112691846118461193fca4dffff2630846493e4,0xa217c45114a6294ad294a1294a8284a2124421244210842109294a4581084210b2221084f888210842f888210842210846b5adf89a268842109ad6b5ad21084,0x124f9082113e4c91a5697ed17c45695a521505295a5295a511846288452885f2b4a9fe52d294a52b4a6108c822088294a5290a4108882208d294ad294a2108c5,0xe94d4e17cce9784e249fe22884711fe2309a73b442108e71084213442c89273a5ad6b44210a6223c2711fe20bc8f390ef791e4789e2791e4160584ff29c0858,0x5fc1bff6b5adce31fffcc6334d8f9304ab5e87a1a849ced108e23a52268bed4a4f93a5bfcb522125e73bde4791e2791e479042399a53952639922388463a526,0x1f02008010020002008020080211003f00001024010fc010a0010940109001088010fc0104c010042031b0dc19a6134453b44714b0d69ce9314ad2c8cd13446,0x2010080080a5694a5694a529442108c2308452884628845108a9ffd26294a52b4a5294ad2984232088220a1294a1294a5290a41088822088421022088220889,0x1294fce74a5bffb5221252f09e670bd2f3fcef791e4789e4791e4294a5108421084210920480a028040100040100501402008000012210122100a217c4211840,0xed11ce21084249ce0681a01004079cef791e4789e2781e0488e6108e5108e210be2005e2391e1388472a4c729ccd49ced108c711cc9108e23a44d1352931ea7,0xc6c7c0601b0dfb4c02009ffe7f26fda6318c5299ad3190dfa306c1920c80c0c0004010040100000126f98c6318421100022409018c06980630000003ffffda7,0x3e600042000000000010005003e000800fe3f8f9be6c37ff37cdf37fe637fff37fffffffffffffffffffb7edf98c631bff37dadffffffe3f848002308dffe7e6,0x3e0f83e0fb40d019a6037e6035bf00000c03006e3e6c180df9800000060181f6e0006b7e0f80c0c7c00301bf0000000240f83e6000a5001a00000000120f81a0,0xf7812030300f980010800000000004001807f800201c00c1b06118464a520483f94e52901004003f94a4e74c93f4a53f4fdef4fcdf37cdf37dbffb4c0f83e0,0x241846218473184391842108cc6c37066984611bffc8300ffcd86980401258688e029da2681273b4c5299ad3190f7a1200001f48000aa407f9c00903e048000,0xa6294a5298c6318c842108284a5284a5294a84210842108421041906420c881fff9fa10840c8418c21f8c23085030906318463087230a4610fc610a06109461,0x5298a5298a5294a5294c6318a2294a22fca6294a5294a62e7f9f98a5288a6]) (hintWords 1024 51 [0xcd8b62c1284a8ac4a1284b2084a128cd25cce8a8978a12c4b6294b2281a10b22482898721ca1e2088220a168588289c291562619c671dc771a8771dce334882,0x538d8558b05e1542a8d6348cc2a1485214e311445e1785e178ce144511488214451208cd14cc53345f8c8c58a52d2087433874334728c4500a4cd8c0298be2e,0x773394f1dc7719c771de3e38c826cc5e3487215e3d1785e164571605715d0e8f2363362d8ee3a439b2338728e48243a38318533345317c5f14c533185314e37,0x882224d9324b8ae4a92488921cc8ae479182990e421a065914651964119465900650a6440a4294411090d10441c920882446429051125e407222a8fd2c19c82,0xc02288a228c022829228c02288a2288a3008a228c02288a37cde734de450c0300de450c0300de3788a228de3788a228de0a42994c721ca52944724be5093e4e,0x8b22cc022c8b380e1738e1450c0300e13848b22ce13848b22ce1300c03002922c8b300e130114302570aa5638255380c022e538b0e1386540a44a300c0300c0,0x13194a4a0a930986590a82a0a9d10aa2e4c251926504c66097e5e9610c95a5d971d093e2d4325b96a59962551a24e921154544a128c03008b22c8b3008b0a88b,0xde228de22a6f37e6e37cc122a31378de9a8510a6440a66d0a5109b26b9a9d44c6699a2678c2660a42945916994c03004a97e579902a98e5b74a2f97a6297a5a,0x8b384c122cc122c29382713048b9ac2a9c0290a4c1304c1304c12288a228c12288a3048a37cde758de45cc1304de45cc1304de3788a228de2288a228c12288a,0x299d1191d2731d1d79c916458c13066e9b2690a4299c5109a06599cc13048b22c8b3048b384e1304e1])) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7_4 := [[GJ,HY,JF,KV,ME,MU],[U,CW,GJ,HY,JF,KV,ME],[CE,CW,GJ,HY,KV,ME],[CS,GJ,HY,JF,KV,ME],[GJ,HY,JF,KM,KV,ME],[GJ,HY,JF,KV,ME,NU],[GJ,HA,HY,JF,LX,ME],[GJ,HA,HY,JF,KV,ME,NY],[U,GJ,HA,HY,JF,KV,ME],[BA,GJ,HA,HY,JF,ME],[FX,GJ,HY,JF,KV,ME],[AX,GJ,HY,JF,LX,ME],[U,GJ,HY,JF,KV,LX,ME],[CI,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,LX,ME,OC],[GJ,HY,JF,KV,ME,OH],[AI,GJ,HY,JF,KV,LX,ME],[AI,GJ,HY,JF,KV,ME],[FW,GJ,HY,JF,KV,ME],[AX,GJ,HY,JM,KV,ME],[GJ,HY,JF,JM,KV,ME],[GJ,HY,JM,KV,ME],[AX,GJ,HY,IZ,KV,ME],[GJ,HY,IZ,KV,ME],[AX,GJ,HY,JF,KV,ME,MI],[GJ,HY,JF,KV,ME,MI],[C,GJ,HY,JF,KV,ME],[AX,DC,GJ,HY,JF,ME],[AX,GJ,HY,JF,KV,ME,NY],[U,AX,GJ,HY,JF,KV,ME],[AX,GJ,HY,IW,JF,ME],[AX,BA,GJ,HY,JF,ME],[AX,GJ,HY,JF,KV,ME,OC],[GQ,HY,JF,KV,ME],[FB,GJ,HY,JF,KV,ME],[FB,HY,JF,KV,ME],[GJ,HY,JF,JS,KV,ME],[GJ,HY,JF,KV,ME,MV],[U,DC,GJ,HY,JF,KV,ME],[GF,GJ,HY,JF,KV,ME,NY],[GF,GJ,HY,JF,KV,ME],[U,GJ,HY,JF,KV,NY],[GJ,HY,IW,JF,KV,ME,NY],[GJ,HY,JF,KV,MC,ME,NY],[BA,GJ,HY,JF,KV,ME,NY],[CE,GJ,HY,JF,KV,ME,NY],[GJ,HY,JD,JF,KV,ME,NY],[CL,GJ,HY,JF,KV,ME,NY],[CL,GJ,HY,JF,KV,ME],[GJ,HY,JF,KU,KV,ME,NY],[BI,GJ,HY,JF,KV,ME,NY],[BI,GJ,HY,JF,KV,ME],[N,U,GJ,HY,JF,KV,ME],[U,GD,GJ,HY,JF,KV,ME],[GD,GJ,HY,JF,KV,ME],[Q,U,GJ,HY,JF,KV,ME],[U,GJ,HY,JF,JH,KV,ME],[GJ,HY,JF,JH,KV,ME],[E,U,GJ,HY,JF,KV,ME],[U,GJ,HY,JB,JF,KV,ME],[S,U,GJ,HY,JF,KV,ME],[U,GJ,HY,JF,KV,KZ,ME],[GJ,HY,JF,KV,KZ,ME],[C,U,GJ,HY,JF,KV,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_4 : LevelN true n38_T 7 n38_d7_4 :=
  levelStep_fast (nl := 492) (nx := n38_x6) (hintZip n38_h 4161 (hintWords 32 102 [0xd8c186210d2920c644a52631cb831ca731b183e0e6124c711cc6498e731be631be6ce6a711d29ca4f93a4d8c18c949a6f09e670bfef3fcef7e1e67a5e67e5ff,0x209802008406318c9ffd26318c927c862189f27c8631be6318a6298c21088431884308c2318d8308c611044118c6ffd39ca520481273a65ffc8004a7ef7fff9,0xc221084210842082210822108422108442108210842108421240f8100400802024008021400200840109001f800008120087e008500084a00848008440087e0,0x25297ce7948d2918cd69a4f09e670be4f3fcef7c9e67b5e67fdff318c6108c2108c2108a21085f30842108421084230842109294a4c6318c630842108c210842,0x245c964d334cd314a634819018c6301a090240fe7f9300c029400401002810040100000000000631cb231ca731a4639cc6134c711cc66b4ed398c63193229ea7,0x902a901fe700240f8120001e07824031800f9400301a0000c001407a800601c0000000298a6699a6fca529024094a59fe64939d3297d29966404010003fef,0x21f84214042128421204211042198421c842108426318d2ffe46318c6318c611846314a5923e8320c8fa3e831106220c5314c6318c5698a631905417f290000,0x305c83202e4b8c031800100400a028100400000140504ca5294a02941928000000a82a08421085293ffcfd052a084210210fc210842508481084210843908521,0x42208842130210b02108c2108a21084211842160421044211041124e748009fa7f2ce6529481207f2fcbffffe732948c5298cd69a5247fe8294a5c6318294a5,0xad288ed11cbf6e3073a4a629bffc35ad69b061344617f066b72d6fcc6360cdfffe86a3ff791e4298a61604210845108424a529314a6c0842108842108529042,0x3392c8a52e718795e829525914a5299ad348d9ca108417e7294a539ca2294e2398b839f05294a5916473c8a529718c610f09ca70bde73bde5795e87a1e87a0c6,0x1300401080a5394f291cf8c14b8cc8f93ca452cb1fce1e73bde57a1e87a1e87a0a539a45394a639b0238be63a6463e735385f33cde1394a529cb2294a5c14b8,0x92941f29405297f8295a501005020050150541084210852909f07c080140401000087e008021280200803f00001024010fc010a0010940109001088010fc01,0x42109294a4c5298c210842c0b0210842c0884210852908208842088821084220884210a5295b86e0a529705f83e02fca529418681ad00100400a02810040000,0x5297f8294c50200502005015a568b02c0be517da9ffd2d295b810b0927c88294841089f27c85314c2160421604217ca21084610842c0842c08422884217da2,0x24543de5298a6f9be6314a6fffff314a637ffff9be8fa1052a0c8fa3e8fa0a529706c18a529705f83e02fca529406c031800100400a0281004000007ca507ca5,0xb84c8c7a9fff97ce7fca452cb1ffe26f09e670bfef3fcef795e87a1e87a1e8000a5294a5699a62e240c80002fca5c6008020004c8b229c05280a5fe0a5fe0a5,0x3f929ce5c1cf8294a591ce0280a0c030079cef795e57a1e8781e0f94e5297e629447f88a529e45005e53a1e1394a7294c729cd2294e53c85f31c47362473e305,0x3f204b3997f204010007ff2949273a739fffe9fa7ff94bef7fda669a40c80c06800802008020000024691b0631b06294b9403204481f07cc0fb40630000003f9,0x5869718c18c6220a8217ff900009000007c00aa407f9c00c83ff003e90000003de0c83e6000a5000c068000000002800601ea001407000a6299a669bff94a40,0xa5294a5294a5294a2288a5298a5214a5294a5117e5294adc1bed36306c60c52965ffcb066b5bf69b06c63f8ce0d247d06421a841b08c611f47d182e0b8308bf,0x3ed37fed6b4d8335bf6b720680cdc1bff02008fffedc08e011da5681273e1b8f9b02109a63188f791a669bffffccd6b5a6421084210842108294a5c14a5294b9,0x1010848108481087e10872108521087e108501084a108481084410866108721084210c8d2334cd318c634ab591bf9319ad34a7391a73319ad34e73998c5694c5,0x4221084210842082210822108422108441906218862208697f323210631086907e14050120481f872142108210842108497f32421082108490421f842140421,0x255394e994a47c9e46948c66b4d2784f3385ef39def93ccf6bccfcbfe6318c211842118421144211842108461084211842109294a4c6318c630842108c230842,0xff3bdeffbe4f4bfef4bea73ca5994812024e74801f4a65997ff27d5f294b26294c66b4d2923ff47e5f318e5918e5398d231ce6309a6388e6335a769cc6318d2,0x2fa85ef784287848f0bc217843578521785ffa85e17a1e1095e1091e1089e10cde10d5e10842f7bd0f7fc8f7fdf57bdf5784efa9def3fceffbdffcbe6f7fdef,0x6497ff2ffdff97eb27cb273e7273e7ffffeb5ae4190641903ce77bfeffbfeffbc0f04eb53fcff3fcff3d6a07fcff79d0f7a08f79084212af7d508420842102f,0x4911846f99294a6494a53f4a7294ffe4f913f7a5fffcb1f298a691846f8dbf10e524ca49ffe4638f2791a43aa647f9e494a7f24a53f4cbf2ffe5f97f32cc864,0x2494a7e9ca7ef7a7ff2fca629be66fc4311be3925324a53f4ffff19064fffff6fda538da7697e349ce94a652fff3ffbdfffa449118e611c46f99273a4a62993f,0x306498e3c9d273ffe24a5273a65ffc8e74a5394e7f94a6bf1e47ffffff7fdfffa4a629846f984911929925294a53f4a7e9f93e44fd3fc7f0238b07c092249ce9,0x42110442108610849108461084510842108c210aa2108221088208b29fb72dc9d22389273fd294a7294e53f27c89fa7e6fa5273a649fa4e7fa6a9fbde9cff06,0x135cfdeffe65231cd93c8e72e64939d273b4cd37e49fa65294b3294b29cd65fcfff2ffe4ffbe4d6b5a248842109a2108494a52d6b5b910842110842108421082,0xa54150842108420c5297e5294a52fcc5288bf114a5298a52d4a5284a52a0a12e7f93c8a72c8e7fe338ffe5296659ce7e8fa3ffffcd2924e749cffffd3f4fff2,0xe77bfef43fef23c0fabcef0bcf37bce039ce7f9d07f9c8701c2f39eaf3fce791fe7f9d27a80ef3cce72fca529718c60a52970597f32c94a529718c6108420a5,0x1ef21084255ef020080100403c2fabdef0850f0bc2f0d5e078409785f5785e87842578424784227843578413784010bde07bce7fbde079cef7fdf27a5ff781e0,0x442108939d29fa6473a7e73a53f4fc090000f4bfe9fb7ff6993f48847fa4e9493ff21c0739ce63e0e619cff49c0779c67f9cf23fcff3a40779de711ce87bd04,0xe03bcef3fce791fe749fe03bcef398e76b5ad10922108c2108a2108c21244210842109a2108494a52d6b5a610842154421085f1108421084210411084110842,0x3f2398ed380ef3bcff39e47f9d27f80ff79cf579ce539ce7ffd273a65ffc8e74ffe9003e0481ff7ffff36306fa4e930ce24a529f8c7f380e739da7f9fe938847,0x3f2314a5296a5294a5f9718c610842105094a5094a52950842108421273a4e739d3f4fe5ffca40c80007fdffffcd2948a53fe47c7ff89491ffa0e039ce7318e7,0x701ce73fe47294e7c1fe701de779fe73fcfff9cff49cf201de779cc7394bf294a6297e5294a529718c604529445314a52965f]) (hintWords 1024 51 [0x5214851144529fc5277a7e9f67b2088220a7d9e4689f27b0b8659e27a0aa7976c822082a9e2329dd2d9d86a208821aa759d8681a2749cc68196750a51576082,0x290a429471e40a6358811ca368c4728b4c662a228aa25e38d21f4c28815287a1a850a455a11e28ce830aa6fa082da04da36829a008a228510b5e01a0689ba7f,0x221a2298a5e55a468f1a28a0aa96a542e9c4551568e1968da26871968468a90a32869ea940b829a4e920a82ea442e9c2540b9e5a428ba14290a51ca3e8e47029,0x2a01e0784b882209ec6e1521e1f76d0651a29fa745314c2d0b482a7e9e8de9d7a637a702a0a8da36a9a22c8b0b9e8a6c2947698a591d4c29aa5e9595a9979e36,0x1f16ed8bad865ad465196b4196a5acc65acaa5ac45715df0ac2a4abc65432aeab6ac196a4a5465432abaa9ef6e975196a9aa2a7a9aa5a91b96297454ea3a8aa1,0xc5209f56f2c2b06b7140507d155196c0196bf1a065ac865af86519482441f35d865af465a9c6aa9c6a1dc777c954af2bbaeaa61a2b9ae2b7196a647a969ed1e,0x2cfa8068b3aa0b36cc1a2cb12c4bb2e43b2868709c11a0822088220a1cb24680b82e0b829b202eb06b9abc551542e7d9bd632c7196c6b16c4196c36d2b8194c5,0x2dcb36910b6db1a2da0b42d0b42d9f0681a02da89c1b642da8ad8b4ecc14852b62791a02eb5ed61a068b5515a8468b5068196a1b488220ad3b4a6cb4510916d0])) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7_5 := [[U,GJ,HY,JF,KS,KV,ME],[U,GJ,HY,IW,JF,KV,ME],[U,GJ,HY,JF,KV,MC,ME],[U,BA,GJ,HY,JF,KV,ME],[U,CE,GJ,HY,JF,KV,ME],[HY,JF,KD,KV,ME],[BW,GJ,HY,JF,KV,ME],[BW,HY,JF,KV,ME],[GJ,HY,JF,KK,KV,ME],[GJ,JF,KK,KV,ME],[CA,GJ,HY,JF,KV,ME],[CA,GJ,JF,KV,ME],[GJ,HY,JF,KV,ME,OB],[GJ,HY,JF,KV,OB],[GJ,HY,IW,KV,ME,OC],[FY,GJ,HY,JF,KV,ME],[GJ,HH,HY,JF,KV,ME],[DF,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,OI],[AJ,GJ,HY,JF,KV,ME],[FV,GJ,HY,JF,KV,ME],[GJ,HY,IE,JF,KV,ME],[GJ,HD,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,MJ],[FK,GJ,HY,JF,KV,ME],[GJ,HY,IJ,JF,KV,ME],[GJ,GV,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,MQ],[CE,GJ,HY,KV,ME,OC],[AE,CE,GJ,HY,KV,ME],[GG,GJ,HY,JF,KV,ME],[GJ,HS,HY,JF,KV,ME,OC],[GJ,HS,HY,JF,KV,ME],[DK,GJ,HY,JF,KV,ME,OC],[DK,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,OC,OG],[BJ,GJ,HY,JF,KV,ME],[GC,GJ,HY,JF,KV,ME],[GJ,HY,IA,JF,KV,ME],[GJ,HO,HY,JF,KV,ME],[GJ,HY,JF,KV,LA,ME],[GI,GJ,HY,JF,KV,ME],[GJ,HV,HY,JF,KV,ME],[DM,GJ,HY,JF,KV,ME],[CM,GJ,HY,JF,KV,ME],[GK,HY,JF,KV,ME],[GB,GJ,HY,JF,KV,ME],[GB,HY,JF,KV,ME],[GJ,HY,IB,JF,KV,ME],[GJ,HM,HY,JF,KV,ME],[GJ,HY,JF,JI,KV,ME],[GJ,HZ,JF,KV,ME,MN,OJ],[BW,HZ,JF,KV,ME,MN,OJ],[GJ,HZ,JF,KV,OB,OD,OJ],[GJ,HZ,JF,KV,ME,NO,OJ],[GJ,HZ,JF,KV,ME,NL,OJ],[GJ,HZ,JF,KV,ME,NH,OJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_5 : LevelN true n38_T 7 n38_d7_5 :=
  levelStep_fast (nl := 492) (nx := n38_x6) (hintZip n38_h 4015 (hintWords 32 102 [0x3ff97e40fcb20fcbff7fe5fac9f297cc5298c3f89a2f8cc397e47fcbe619d2920c6439d273a4e74fd3294bf200240c81ff7ca5ffc8f2318e597ccd69a52fffff,0xc52986210d2920c6428fed69dadf946749ce94fd294a6494a7e9c81207a5ff4fcc6f88471092631cc5298c21192927fe494932926a991fe792529fc932fa7f2,0x3069ce73335a64a6494a529fa7e94fd273a6494a409c83ef7a53f314a631be2109264a49ff90424e307c63e211e494c93ffa7ffffd273a5299481fc83ef7ffff,0x721843f184281842818424184641847f1843f184291843f184281842518424184621847f184391842108f06c1a539c8d3c6266699a6318c69b4cd99a55ac8d8,0xc6318cd6b5a634bff91b1834f21ccf21c99ad37f39ce73fca0c8310c43110434bff91908318843483f0a028090240fc3f0a10841064190641cbff9210840c84,0x20c1b0697f3237f18f99a6698c6319a669a5ffc8d8c1bf9cfccd69b06c1932fe7394c8462e705c7cd9334cd318c6309a5309a634a5fce732918dfc6718c1b26,0x3ed37ffffe0d8334cd318c634a5f07ff2018d80630601be6683edfb4c007c120600603406f83e0f83e04cbe0ffd20318a02e040f9be61005f694063002098260,0xe6335a63b4e6318c634a5f3e4f29493f3fcf249b18319ad349e13cce17c9ff3fcf27bf0f33daf33feffe0d8334cd318c634bff91b18319ad34bff91b1837ccd,0x1ad698cd6b5a6220424124927e443108d210cd235a4f93e4c1b06699a6318c697ff236306335a697ff236306335a6fffff318e5c08e5398d8c18f8398c2694e2,0x81087e10842128421084410fc21084290843f084280842508424084220843f0843908421084c6315a2288cd699ad335adaa5ad335ad30842fb44d13532924df,0x46118a231920f80c5014a03080210126303e6300c6280a5300c6100423004200080200a020040200000180104c0101505408822104428904227ff4a0a541042,0xe77bcaf2bc4f13c8f214c5308c231845118c9ce526294a531842108c927c88294841089926489318df318c6314a5298c630842118c21082431a66090a629846,0xe77bcaf23c4f23c8f20847318a7294c731847108c7498c7498c70bcc74bc27118e2288a739442108e71084211459108e23fc4939d25294a210844784e2385ef,0x103fffff414a8190831843f184610946120c6308c6118523087e308503084a30848308c4308fe30872308421194a729cc211c4731845118c939d26294c6108cf,0xa6299a6699a6295a66b7ed6b52d31be569445334c6309a2698d9ce7262e4a52b4c6335a6314a5fa3e8414a8321a89b66d0a1adfb428ca3282a0a820c8321065,0xed385ff79fe77bcaf43d0f43d0f414c5334cd318a537c1f018a029406301a6025ad07dad018c2014a6018c2009a6014a0020080140802008000006802098020,0x3f084210a4210fc210a0210942109021088210fc210e42108421294e5298e2398c529ca7309a6388e6334c7398cd314ad365ad3b4ff6a4e7498a5319ad34de1,0xc62e0b8318c61084231939ca4c6c60c630842118421249f218982104224f01263012649922108408822088411089ffd284210410889084210a0210842108441,0x461185830b06483e031818303061005f10138c03f8c00c6280b8300d83081f160460084001004010040080400000c002098020c1b061184611846c63f8c6138,0x12210842109a21084210842108472e0c729cc6c18e73184231c4731842388e6118464e307c1d3849ce936306308464bc27c1c2f79cef791e4789e4791e4c1b06,0x98308c6118c6308c22088210846298a6318c6498c4218c4218c611842288421084d699ad37c42108494a5266b4c210844110842108421084210951084210842,0x48225ef4a10841042205e17d42f7bc2143c2f0844f0d5e1784290bc2fffc2f0bd0f084af0848f0844f087ef0872f08421798c632529498c6324892188627c9f,0xc037c40108c0108002008020080100800001300413004024b4426b5a210849109bf11c02388e710b22fa4e7499ad3084211ce01008423c8f221ef409ef21044,0x27f9fc24125a2135ad108424884d11c4238be7388441088427c5f49ce9335a61084239c8f7912dfb4491244d1353f07fe0683e0f880210129303ff480cd280bf,0x3ff37de7c1def39deffbfeffbfeffbfe96fda24893f1345f6a7f9ce52dce5bf10842ffd24ffc8d27c841089f27c8949bffca52669725c99a6f884211be210824,0xa5294852084441104314a5694a51084629442a88a2295a5295a52942529505094c731cffc34f86fdbf31ced319bf31cf8319adfb7fffb4d839f0d39da6ffcc6,0x12842103210630bd2378c2140c2418c6118c230a4617a4617a0610946109061188611fc610e461084232b4a529446118a2114422953ffa4a5295a53084641104,0x30649926498c6f99294a4494a4c62e0b8318c612449319294a52936318c18c64a4c6318c94a526c60c64a4d34cd214a53f4853fcff287bd041bc6420c881a5ef,0xa1294a1294a52a10842108460d8324c9318c6325204a406c0318018c049809488094a40631405c1806308024980630009024180180901800001200826008306,0x12f0be4f0bd0f084af0848f0844f087ef0872f08421794a6288a6294c5294a5294c6318c6288a5288bf298a5294a5298a94a526294a5298a5294a6318c842108,0xa50601f0264604a4901a45014a601b0200a46014a00200801408020080000090020980202bde823de4214a493df2414a821084785f27bde1095e1785e1785e1,0xb296258c14b894a5294a45294b2c673892248414a8c23e8fa3e84c8d294932348a5294d236052148d8294bf0c91294e729050591652c4b182971290252048a0,0xd29ce469ccc66b4d39ce65314c2c0842108a2108494a526294d81084211084210a52084211044210861085810846108451084210b0210b021082210882088b2,0x24f7c908420842124f0beaf0bd0f0850f0848f0848f086af086af0852f0beaf0bd0f084af0848f0844f087ef0872f084217c8d2334cd318c634ab591bff319ad,0x1a2698d2fe739918d9c98c66b5ad318c697ff237fe6335a69fc399fc39fe7f941906218862208697ff23210631086907e14050120481f87e143de823de421084,0xc697c1ff80c607cc03340d68132283ff480c6280bf300c61004d300c6003e0903e0301a03000004c0104c01048d2334cd318c63265fc9729918c5c9726318c2,0x35a8c5518c7e6318c630846108461084510846108c21084210846108424a529318c630842108c21084230884210842108208842088421088421246919a6698c6,0x2da8c75fffffffeb5f8ff51d6b518fe318fe3f8fe2afc6378c6318c7fffffff8c7f1546318aa315463156bfafeb50d6af1d6a31d7fffffffad7e3fd475a56a3a,0x35affd4affffafebfad435abc75a8c74e8ffffffffad7e3ad4751d7f5fd6a1ad5f5766b51fe9d7ffffffff5affff1d6bfafabfffebfafeb5fd7f5ab6aded475a,0x1afebfad435abdf4cd6a3fd7fffffffad7fffd475a56bfa]) (hintWords 1024 51 [0x77ba91ea9a989f5c463c68ba468196a61a2e81a2a5b9ea5b985715ee51a2a4a5c68962e4b8dc35e468b8ae1a9068b3ee0b7ede1a2a3b76a3b702d208c631882,0x2e4aaeaa0a65d970828ec8288c82b82f5bd0290a65cbce990a88281ef220af10aae3a648281a3a20ae2aa6f0bbeeeb86a88163988aedbb2a79d958baea7b5877,0x11f83b0534ae9ad0d283704c0f0220b01ac700b9eb08323dbfefebf69a82d0d436fcbec82bea3c20a2520ae0b96ac20a092088220a08be6f80a65d20af7bd882,0x2111d0741d0741a4291a4691d074c3d10c3d1044110442801cc29443101cf0fc3c290a70e19c67c36bb9830c4c70b842ebaea3ec2b09c211e83d20ad707c1930,0x52148520c8320cb17c5b150a82a318c631b14997130a429c484b12f114791e0a4da36916459163691648d2348922190da485164850f43d15c36fd454691a515,0x20083e39c01006fa0080100401008b5004860d8930d034bc0360d07d0d00200801006ed0080100401008010b82e0b82a0b82e0a8550a82d0b4521482a14852,0x8021ac010070a008010040101c0201c0701c0701c010080200401c100200401004020086b00401bfc0200401004070080701c0701c01])) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7 : List (List Nat) := ((n38_d7_0 ++ (n38_d7_1 ++ n38_d7_2)) ++ (n38_d7_3 ++ (n38_d7_4 ++ n38_d7_5)))
theorem n38_l7 : LevelN true n38_T 7 n38_d7 := (LevelN_append (LevelN_append n38_l7_0 (LevelN_append n38_l7_1 n38_l7_2)) (LevelN_append n38_l7_3 (LevelN_append n38_l7_4 n38_l7_5)))
def n38_x7 := toC16 n38_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len7 : 377 = n38_d7.length := by decide +kernel
def n38_d8_0 := [[BR,GJ,HZ,JF,KV,ME,OJ],[AS,GJ,HZ,JF,KV,ME,OJ],[GJ,HY,JF,KV,ME],[GJ,HZ,JF,KV,MC,ME,OJ],[BP,GJ,HZ,JF,KV,ME,OJ],[AP,GJ,HZ,JF,KV,ME,OJ],[EV,GJ,HZ,JF,KV,ME,OJ],[AS,EW,HZ,JF,KV,ME,OJ],[EW,GJ,HY,JF,KV,ME,OJ],[EW,GJ,HY,JF,KV,ME],[GJ,HZ,JF,JW,KV,ME,OJ],[GJ,HZ,JF,KV,LL,ME,OJ],[AS,DT,HZ,JF,KV,ME,OJ],[DT,GJ,HY,JF,KV,ME],[DT,GJ,HZ,JF,KV,MC,ME,OJ],[GJ,HZ,JF,KV,LP,ME,OJ],[GJ,HZ,JF,KV,ME,NG,OJ],[GJ,HZ,JF,KV,NG,OJ],[FG,GJ,HY,JF,KV,ME],[CE,FG,GJ,HZ,KV,ME,OJ],[AS,HZ,JF,KF,KV,ME,OJ],[GJ,HY,JF,KF,KV,ME],[GJ,HZ,JF,KC,ME,OJ],[BE,GJ,HZ,JF,KV,ME,OJ],[BE,GJ,HZ,JF,ME,OJ],[GJ,GY,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,LC,ME,OJ],[AK,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,MM,OJ],[D,GJ,HZ,JF,KV,ME,OJ],[BR,HZ,JF,KV,LQ,ME,OJ],[AS,BR,HZ,JF,KV,ME,OJ],[BR,HZ,JF,KV,ME,NP,OJ],[O,BR,HZ,JF,KV,ME,OJ],[BR,GJ,HY,HZ,JF,KV,ME,OJ],[BR,GJ,HY,HZ,JF,KV,ME],[BR,GJ,HY,JF,KV,ME],[A,BR,GJ,HZ,JF,KV,ME],[BR,GJ,HZ,IW,KV,ME,OJ],[BR,CE,GJ,HZ,KV,ME,OJ],[GJ,HZ,JF,KV,LM,ME,OJ],[EF,GJ,HY,JF,KV,ME],[GJ,HZ,JF,KE,KV,ME,OJ],[GJ,HZ,JF,KV,ME,NK,OJ],[FR,HZ,JF,KV,ME,NP,OJ],[O,FR,HZ,JF,KV,ME,OJ],[FR,GJ,HY,JF,KV,ME],[BA,FR,GJ,HZ,JF,ME,OJ],[GJ,HY,JF,KV,LQ,ME],[GJ,HZ,JA,KV,ME,OJ],[CH,GJ,HZ,JF,KV,ME,OJ],[CH,GJ,HZ,KV,ME,OJ],[GJ,HF,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,JL,KV,ME,OJ],[AS,GJ,HZ,JF,KV,ME,MH,OJ],[GJ,HZ,JF,KV,ME,MH,OJ],[B,GJ,HZ,JF,KV,ME,OJ],[AS,GJ,HY,HZ,JF,KV,ME,OJ],[AS,GJ,HY,HZ,JF,KV,ME],[AS,GJ,HY,JF,KV,ME],[A,AS,GJ,HZ,JF,KV,ME],[AS,GJ,HZ,IW,JF,ME,OJ],[AS,BA,GJ,HZ,JF,ME,OJ],[GJ,HZ,JF,JY,KV,ME,OJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_0 : LevelN true n38_T 8 n38_d8_0 :=
  levelStep_fast (nl := 377) (nx := n38_x7) (hintZip n38_h 6636 (hintWords 32 102 [0x2f764591645916322cbc56b5ad7ffad6b5ad77bdef1632315455152bb15454abc54c545515462a8abf152bf152bb152bb152af152a115298a8ae2a52e2a52951,0x1d0a5294a7ff4a5294a4210839ce77d4a5295f5294a5414a5294a5294e52a8a5294afa94afa94aea94afa94a8294e5294c529545294b5294a52bbdef6f7bdef7,0x16c842106318c739ce739ce7314c6314c842106318c739ceafff5afffffffffafff5ffffffffff9d6759fe7f9fe7f9fe7ffffff8421084210739ce739ce84210,0x1f0281f0281d5281d52817528105280c5296a02940ef7bd632cc632cc632cc632cc84210842106418c6318c6318c6318c6320c62d6b5afff5ad6b5ad6c6318c,0xa07c0a0754a07d4a0414a7294062940a280a5001de8017b82f7bdc0c6018c6318c631605801ffac0b02c1705c0c030000000052ba05014ab814c0280a50000,0x3fd52940ffd4a502ea5020a501ca5018a503ea0294007fe00420084210039c0739ce8421074280a001ffd014050100400e03800000005014050140501400001f,0x14e5294a5294a52d4a5294a5714a5281ff8017b82f7bdc0e701ce739ce73be0f801fffc1f07c1705c0e0380a001400014ae014052ae05380a0294a0014007d40,0x27b07c1be6c1f07fe0ffffffdff7fdff7739ce739ce73bff73a94a529ffd294a5297ffeee739df5294a57d4a529575294a5294a529ca5514a5294a5295f52aea,0x3e427c04f92a4413fff82a0c83204032020260082600801f0f00107c3c00780083e1d83e0e6c00e7fe0ffc20e7fe0ffc20affe0e7fe0e23e0fa3e0f93e0f93e0,0x9f2548827ebffd7e847fe427e7f0f26147c3c40784093e19fc3c986b5f879ca8788f8788f87e4f8784f8673f879cf879c0fc1fffff50201ffa11f023e8a901f,0x19d8b1908b1968b22c8b22c8b19167a2c6456b5ad7ffad6b5ad6b5ad6b8a98c62e316318b8c5d1745ceec5d173bd176d8e8aa2c8b15163a31645918ba2e47d15,0x3ff64210642d084210fc294a529ffd294a528b82a10852108421485294a5ef7bdef7bde0a8420a85e1084217bdef7bdefdef7bef7bdef7bcc67e2c67e2c6762c,0x294a7ff4a39d4fefffdeffbdeffba53ffa53ee739df5295455154a2bf45529ffb94ea2a8b52e8add29fffff087e1087e1087e10876108421084210843fffffff,0x3fffffff9d6739ce7f9ce739ce73fce7f9ce73ace73ace73fce73fce73fce73fce73fce73fce739ce7ffffffa7e9fa7e8efbbeefbbeea7fffa5294a53ffa5294,0x2ce552eabdd40fb80effff18b9ce8de2b5ffeb581c077f6e8aa3f72bff739ce5bbfffffbfff6cefb191631d6746f085dcc639ce72eb5ad6b5ad7ffffeb5ad7ff,0x210b4210b4210842108414a53aceb3aceb419084190dc2d084210842d0a5294a7ff4a5294a2e108421484210851cea7eeabdd5755d57829508295052a0a53aea,0x34cd5ace75b4ed5adf75ddfb7ffffffffffd7ffe97affffffebfaffff7fdbeefdbfffffeaefd5ade95fffd5afe95ffabeaff55dfabfffffeafffff842d0842d0,0x2ceb7dd777edffffffffffffffffb5ef6b39d6ffd5ffabeafaaeaba9df57dcaffd5ffabfaffffaffffaffffaffd4ad5fffb42f6d4356b5ef6d5f56b3bffb31d6,0x3ee739064188621be4413e6afff532106310869866140501993e1fcc9f9867f0febfffc3ffffff0fd1f0fd1f0ce64fffe1fffe1ffc3fffff7b5ed7b5eceb3ace,0x3ee5394e57fbfedef7bdef7bfd7ffafffffd7f5f6f7bdfeefb9df77ddf77ddffbbee77ddf77dce77fff73bee87e0efbbeefb19f731cc731ccbb9ce6399f731ce,0x26499264ffffffdbf6fdbf677ddffb9df77fee77ddfffece77ddf77ddf77ddffb9ca52b9fe7fffff39fffffffffee77ffc73bff7394e539cafb95e77dce739ca,0x17b77dddfbb7b75beededcedb19b76dcb725b56cc554cc554cc5ffcdb317ff368922489a26cfe24d6a96ffedfce6298bf3f885f4d493991bf24e649cc9324c5f,0x2108420e8398c75dd777a1087a1087a1087a108318cb414c63210a42105c21054210bc150ff7fdfdbf6edbf6659966599665996e2f9f5fffce2febeaf8bb2d8c,0x3aedb9cc63b6e5bbd0f43d0f43cc642905c1d0bc3fdff610f4210f4210f4210f4196659966598c8418cf428ba517ffd28ba2e8b842108520b6317775dd775dd7,0x3f1583f15aff15afb15ae1185ed15c591645715281104411fab91547eae454b8c62b8c5408a81b8aa2b8aa3feffacfb3ecfb3fc5f3ebfff9c5fd7d5b18bdbbee,0x28ba2e8b842308d210842148458c8c5515455155e2a8c22a8c54a8a9518c63154540efc00f5c17f5fc08b22c8b22c8b22b02c00ffd6058160582e08b00c64560,0x15f5295f5295d5295d529505298a52d4a52d4a5294aff7fd847d0847d0847d0847d084210f42108414a5322c8b22c8ee0c8c22c8c2d18319163211a2e945fff4,0x22cfc63f8abb156b7a5462ad695f8aa2a8c6318fe2aef7bd84210842106318c6318c6318c6418c5ad6b5ffeb5ad6b5c2108318c6294a5294a5294a5294a5294a,0x2ea56a0a5698a52fead2fead295ffebbffebbfd7f5f52b57fffd0bdb50d5bd7d6bcc8fe2c8db4cd5a2c6699a8f59167e3fffffffffff5fffa5ebbffeb5ffdffe,0x151baaf78de2a8dd5ebc791546ead7f5fbfff7beb5767fec66b4c6318cbb17f5fffffad7fd6bffbfeff67d9fffd4afe95affd5f57d5f57fff57fead7fead755a,0x1ca5294a5294a5294a52bea5295fffff1bc6f1fdef1bfeffbfeffba94afc7f1fc7f1bc6f18fef68dff1fde3cff3fffff9cfffffbc637bfff78fff1fc551babf1,0x15dec791547aaffffffdff7fdff7fbbeefbbee77ddfffeee77fffffffffffffffefffdddffbbea5294afa94a52aea5294a529ca57d4a5294a5294a52bea55d4a,0x14a57d4a52a3f8efbdef54a55ff7fdef1bc7f7fdfff8fe31b46368fff1ffe3dfc7ff8f3fcfffffe73f18effdff7f7bfe3ffc7f1547aadf63d8a951ea95f8aa3d,0x3bdef6f7bdef7bdfeefbbeefb9df77eeefffffffffffffbfedef7bbbff77d4a5295d5294a529575294a5394afa94a5294a52baa5294aba94e5294a5294a5294a,0x3ff5ad6b5fd695a10d5884b5afbfff6d7bda2c6457f987e1ff3fc5800b985618aa2af816b587ff5ac01aafebfae8b003e05fd61e2d7f007e08a96ace62a02beb,0x1ab1096bfad3f0f26147c3c4057322c4b0cd610ad610cc330d56b0fd6b0fd0b0d10b0ad62fad6be2c21e2d6bfac21fad61cad61fac3f4fd286a1a25896bfad6b,0x3e217d3f0fe6147c3f407f324c5f0cc330d53f0fd350fd1f0fd1f0ce62fffe1fffe1ffc286a1a25896b1205f5ad7f5ad695ad684210d5ad621084b5a7ff4b508,0x3ffe7ffffff9ffafff5fd7f5fd7ffad7ffad7fffd7fa7d7f5afeb5afeb5afff5fffffffffffd7ffafebfafffffd7ffafeb5fd0d43449127e240bed4ffe96a10d,0x3ebedef7bfaf1f7bcb8c7f1fc6fffc7f1fdfffbc7ffbc6f1dfaf18c7f1fc7f1fc6fffc7f187ff08fffebc63f8fef78ffffffd7f5afffffd6b5ad6bffd6bffd7f,0x1df77ddf6318c6318cbb18c6318cfb18e633ecfb3ec67facfb18cfc18cfb3ecfb99f6319fdb18cfffbfedef7bfaf7bdefef47de8fbd1f7a2c633ebffd7ffffeb,0x3f4a5294a2e108421484210839ce77dce739ce739ce82a0c82a0e84210839ce739d4739ce777bdedef7bdef7bad6b5afff5ad6b5aef7bdddf77dceff5df73bf7,0x3f324c9324e649fc9524cd524cdf24cdf24cdf993e499be499a7327ffffc216842168421684216842108421084210739ce739ce64150641d08421074294a529f,0x1966314a52d6b5afff5ad6b5ad77bad6c6318c5b18c631ca729ce575ca73956729cc5298c5298a5314a729cac1b062188621886ad6b536306310869926431304,0x3ebfff4bd7fffd6bffbfedf77edfffd5dfab5bd2bff56b4affd5f57d5f57fff577bdeded7b5ed7b3196631966319663196631906318cdd98c6318c6318c6318c,0x3f7bffee77fff57feafefffefd5feabffbbbaaeb95cfabff57f5ffff5ffebfafa95abfff685eda86ad6bdb5ab59dffd98eb699ab59ced3b5675dd6ffffffffff,0x14afa94a5294a52bea5294a5414a5294a5294a5294a57d4a52b7bdefffffd4a55ff7fc2ff85ff7fdfeefbbeefbbee77dcefbbf777ffcff3fffff9cdef7bfffff,0x261986b2f87f2a867347c9f0fc9f0ffff0ffff0ffe1fffffbdef7bdef7739ce739ce739ce73bffffffffffffffff7bdeee739df5294a5754a5294a55d4a5294e,0x23f8c6318fe3ffbbee77ddf77e2cfb1d1fbbee77e10fde378de378baf1bc6f18ba2e8c5d7720c8310c4313e827cd2ffe46420c6210d2f87f30cd1f0fe6820481,0x31f9ff132ccbf9ff1829715ad6bf9ccb32fe7f297f8fff139a27544e689a265fcd18fa27344e689fd1ffffee8ba2e8ba3fa7ff4fffffa7e9f8b9d18fe3f8bbff,0x18a8b22e8aa3fffff0b42d0b42dfb7edffdbffb5a10b729cfd3ffe729fa7e908529fa5b7bbfff7ddf77bee10ddedfbef77deef4e5e65ace65accb52d67f2d715,0x19f8b19f8b19f8b1908b19e8ad6b5afff5ad6b5ad7082d716318c5c62e8ba2e8ba308b9d1645917462e8bbf1633f1633f1633f1632d1532116318c8ae2c62e2c,0xa0280a028005036050160503fdff61e87a1e87b8be7d7fff38bfafab8429b77ddd76dd7841db72ddf67d9f67d9e6418b62d8e6399def7b0b42d0b42cc67e2c,0x14c529ca7281ff8014802148501f701df77dd4843f4a028007ff40501405200840140381407c1407c14a7c14a740ba401085014a300c7580a500000000a0280a,0x2d0b319f6319f6319f6319f6319b8318c6598c6318c67d8c631906318c6314a52d6b5afff5ad6b5ad7082d6c6318c5b18c631ca729ca729ca829cc5298c5298a,0x3eaffd5ffabfffffeafffff52a1084210739ce73a0ea53ffa5294a7d5ffa94a5295f5294a87fea53a8afffeaefd5f5694a52bff729caa7feafa95def7b0b42d0,0x3ea56a1fffe10b6a1ab7e10d435f77fff63ada66adf73b4ed7dd087fffffffffffebfff4bd7fffd6bff87e9f77ffffffff57fbf56b7affd5fffd5ad7d5fffd5f,0x35a74210853f4fffffa53fad7ff0fc3eefbbffffd4afff5a57e1f57d4afa94efaa9fffd4affd5affd5afab50529ca5698a56a9f5697f5694afff5ffff5ffebfa,0x1ceb53fcfcc3fffc3cfd000a7f9fa4c34fd03be6d5b57d5f052940fff4a0035a7e8007d6ba7c14fac3c5d3e00fc1455159cd14057e9afebf0ffe10d6a0effdce,0x3f4087930cfe1ad281fd281a50bf22c2b2503fa529c5843c5d29fa043fa5039a503fa07fffd4b42d0982629fa529ffd294a53f4ad0a5a5084c529fffff484296,0x2732fc9f0fc9f0ffff0ffff0ffe12d0b426098250a5fd294fd294ad294294a5a529421084c52bffd6852d3042629fa72619fc349a285a049f0f081fd27408694,0x29fa517f5d29ffd3ffffff4ffe9ffffffa7e9fffffffd3ffa7e94f97e5a9304c13e52ff15ffebf297f82131f9867f0fe68997e127c3f207f30cfe1ad7e1ffea1,0x3f177feefb9df77ddf8b3ff63bf1fb9df77dcefb9dffd3f4ffffffd3fffd294a529ffd29ffd39ffffffa7ff4fd3fffff9ffd29fa53ffa53ffa53f4a7fff5fd7f,0x290fc21f743f08b3fb84211fffff745d177e2e747ff8fff1ffe3ffc6108fe9ffd3ffffe9fa7e2e7463fffe91fc7f177ff1fc5df8fddf8ba3f8ba2e8efee8c7f1,0x22c8c62e8bbffffdd1745d174694a529ffd294a529173a3f8fe2effe3f8bbf1745d18d23f8bbf08c2308c22e8461184611845d08c7f0fc21f87e1f8459f64211,0x2f7bdef7632d1632d1632d1632d153211632f164591645916322cbc58c8ad6b5afff5ad6b5aef7bdd716318c5c62c6462e8ba2e7762e8b9d78b9d154591545d1,0x3bdef6f7]) (hintWords 1024 51 [0x13608020028324d40a0280a4d00a0a8160a4160a42a0a5340a4160582a4cd320a8294c5300a52d0a92c0a52f4b820084200852d0802008420028134b00a0280a,0x364b8360d8360d836080200d8290280a0d80a0d8360d8360ec3b0d8390e4390e4390e5380d8390e436084320e0380d0344b8360d0370dc3604d370d43408020,0x200280a4e80a09825094160582609825094164e0254e4164d82a0a5350a4154b8160d8380d8380d838098260d83809425094340d0360d8360d8360d8150280a,0x13a4b82704c421081310040100401044110441100401213c05440100341084208421100401044104c400fc20080200800a080130f83e0f83e0f83e0f83e0f93b,0x701c0701c1301c0101c25080200802050c200803801c0704d421705a0d0401005c0280a1685a16c5a098255082509941500260953f4f8254f0254f42a4ec29,0xa0080a0c0020c0360083604c020080200802514180940109402005440c025094010942500434004250d01300401004010041301c0201c3001c071840718407,0x290a546510290a4290a82950c29524290a5480a4294b0290c0360d83051c1809434094360d1460c025094340943409430184610c06118418060251846109430,0x7c1e87a1e87a04c7b1e830028250940a5383009425094301b46d1b46d1b46d0946d1b46d1b46d51d451b46d1b46d1b46d1b46d538295354c0a42952d4a05829,0x87559555502a4b15354951540290a54f0a4131f8861f87b1ec7b1ec7a1e8151e87a0847a1ec7a21c7a1e87a1e87a1ec7a1f4861f54f0547d04c7d1f87d1ec7b,0x100401004010040201c0156c0a0280a0800a56820029595600a55c8c0d03404c0a0f83e0f83e02956054130282002955080130281502821029540541302813,0x1008015780a00401004010040101c0201c0701c0701c0701c070040702802028020040101c8d0080a0080200802008025748c0048c008015708d2308c0048c,0x341f4341f47e24c931e87a0d8210d160060132509b2501324c9324c932489224892060922489526c9557c15254132549424c932489205421008020080200802,0xa2288a22886b1ac6b1ac6b1ac6b1ad641b86f1b9630546e1b86e1b8a21ac6b054210d87e2187e24c9324c931e87a1e87a1e8931e9620d07d0d0861f5610d834,0x2a56535598342300a0940a0288c2308c0280a0d034b44150288c0a9580280a55c342a0a82a0a82a0a80d0a90d0ab2a5650d8340d0a92a4a82a0360d0181bca2,0xb02b8af2bcae2b4ad4b00a2b00a028ac2b00a028ac5c16f5b96d0a429595635855f0a4295795c0a95b5682a5b16b5a9695a1670a4290948c2308c028340d08c,0x9124491244af2b8af2b8ad2b4ad2bcad094af2bcad2b4b00d0ac2d0ac2bc342b0af2b0b42ccad2b0ac2b0b22b08c2b0b12bcac2bcac2b4ac2b0342b0b00280a,0xa1b46d1b46d1b46d1b46d1b46d1b46d1b46d1b46d1b46d1b46d1b430028250940a5bc300942509491244915909158891244912449124491244915749124491,0x20980109802005760c4260980109821004010040100401004070080701c0701c0701c0701c0701c0101d75028295d02a5c4295cd7208020080205c42008170,0xb52d4b52d4b52d4b52d4b52d578084b50d0360d1770542108421084b52d4b52d415084210843208421084210842108421084310280202821008020080200802,0xbc2f17e0a97d5f1795dc2a0a82a5d8290a9750a57b0a82a5e82a0a92d0a82108421084340d0340d0345e4360d03408421084210d8340841308421084212d4b5,0x206101504c1306020054184b586615840a5836082a0a9816002a57d7f2f821080212f4bd0817e2f8bd2f4bd084bc2f0bc5e0bc2f0bc2f8bc2f0bc2f0bc2f4bc,0x10843e0f83e0f83e6280a080200f83e0f84862588029870c8130280a6181504c0a0f83e0f83e0f83e0f83e6140a0f83e0f83e04c2008013060200601806018,0x1004010f81301c0201cc70840707c3201c2101c2101c2101c07084075801301c1301c0101c32080200802062c20080210842101c0708002008210840701c01,0x701c0701c0701c0101c200080a008130040101cc702802028c700802008020082108421008020f83e0f83e0c8010c8020058c31c320c8010c8320040100401,0x48080200c8210c83208420080200d0200d034054360d3010540a0c82962020081870d0020080200802008010080163420004010040100401080070080708407,0x202b02a66999661970a82a0c8322142a5854f659956358c62c2956d8a0a59464d926459063c2a0a8480c8320c8200d0344f1380d0320a5894d98e0d03208020,0xb32d0ac2d0342b0b42bcd42b0b30d0ac2ccac2b0ac2c8ac0c8ac350d52ccac2ccac2b0ac0d0ac0802008020350d434cb32ccd34b420080ac08020080ac2b00a,0x4812020664d612048120210f83e0f8d6244910849124562244910f84824491358912449124491244910f84824491244d4350b334cb334cb3350d4120d4350b3,0x19b02820080200819a080202f0bc33cbc2f0bc2f0202f0bc2f0bc2f0bc2f0bc2f0d6084200843e0f83e0f83e0f83e0f83e])) n38_cfg n38_l7 n38_len7 rfl (by decide +kernel)
def n38_d8_1 := [[EI,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,NP],[GJ,HZ,IW,JF,KV,ME,NP,OJ],[GJ,HZ,JF,KV,MC,ME,NP,OJ],[BA,GJ,HZ,JF,KV,ME,NP,OJ],[CE,GJ,HZ,JF,KV,ME,NP,OJ],[GJ,HZ,JF,KV,NP,OC,OJ],[CK,GJ,HZ,JF,KV,ME,OJ],[BH,GJ,HZ,JF,KV,ME,OJ],[O,GJ,HY,JF,KV,ME],[BS,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,LS,ME,OJ],[GJ,GT,HY,JF,KV,ME],[AM,GJ,HZ,JF,KV,ME,OJ],[BY,GJ,HZ,JF,KV,ME,OJ],[AY,BZ,GJ,JF,KV,ME,OJ],[BZ,GJ,HY,JF,KV,ME,OJ],[BZ,GJ,HY,JF,KV,ME],[AY,CN,GJ,HZ,JF,KV,ME,OJ],[AT,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KN,KV,ME,OJ],[GJ,HB,HY,JF,KV,ME],[AX,GJ,HZ,JF,KV,ME,OJ],[AY,GJ,HY,JF,KV,ME,OJ],[AY,GJ,HY,JF,KV,ME],[EV,GJ,HY,HZ,JF,KV,ME,OJ],[CR,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KQ,KV,ME,OJ],[BY,GJ,HY,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,LX,ME,OJ],[AX,GJ,HY,HZ,JF,KV,ME,OJ],[GJ,HY,HZ,JF,KV,MC,ME,OJ],[EV,GJ,HY,HZ,JF,KV,ME],[CR,GJ,HY,HZ,JF,KV,ME],[GJ,HY,HZ,JF,KQ,KV,ME],[BY,GJ,HY,HZ,JF,KV,ME],[GJ,HY,HZ,JF,KV,LX,ME],[AX,GJ,HY,HZ,JF,KV,ME],[GJ,HY,HZ,JF,KV,MC,ME],[EV,GJ,HY,JF,KV,ME],[GJ,HY,IU,JF,KV,ME],[CR,GJ,HY,JF,KV,ME],[DS,GJ,HY,JF,KV,ME],[GJ,GS,HY,JF,KV,ME],[GJ,HY,JF,KQ,KV,ME],[BY,GJ,HY,JF,KV,ME],[CW,GJ,HY,JF,KV,ME],[GJ,HA,HY,JF,KV,ME],[GJ,HY,JF,KV,LX,ME],[AX,GJ,HY,JF,KV,ME],[DC,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,NY],[U,GJ,HY,JF,KV,ME],[GJ,HY,IW,JF,KV,ME],[GJ,HY,JF,KV,MC,ME],[BA,GJ,HY,JF,KV,ME],[CE,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,OC],[AE,GJ,HY,JF,KV,ME],[GJ,HY,JF,KV,ME,OG],[AH,GJ,HY,JF,KV,ME],[A,GJ,HZ,JF,KV,MC,ME],[HZ,JF,KD,KV,ME,OJ],[BW,GJ,HZ,JF,KV,ME,OJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_1 : LevelN true n38_T 8 n38_d8_1 :=
  levelStep_fast (nl := 377) (nx := n38_x7) (hintZip n38_h 6181 (hintWords 32 102 [0x2739ce73ace739ce7f9cff39ce739ce7f9a0c8334cd3190834ab591908319ad34aa89cd1f9a2689a0c86a2689a2a899aa899bf347d1337d1337d1337d1334e68,0x3ffffd718ffff8fe20e47f18fe318c7b18c7ff8fe318c63f8c7718c63f9d67f9ce739fe75ad6bf9ce739fe75ad7f5affffffe739ce7f9d6b5fd6bffffffffff3,0x23ffffff5fd7ff83e0fbbaeeb9cedba2a8fdcabbbfffba3f8fe2effff1846368dbd18c6368c631ffe318de3f0463ffc63f8c6da8ef51b463fec75fd462e8c63f,0x2ff8de318c6f18c7f78c631b823f8fa3186a3ed46118ffb1d7f518ba318823f8fe318ee318fffffb9c0ffc0c732da7334cb7dced6bb0bc2f18b1cc77fee73a37,0x3f78ba3ffffff5fd7ffbbaeeb9cefbbbf77ddf703ff07fee6699fd398e6775a7462e703ff02bb1fc7aafc7f1fc5d7fc2308c6d1bc6318c6378c63ffffff5c63f,0x23f8b9df745dad7dd177e3ffc7ffffffffffffd6bffd6bffffff1ffe3f8fe2e73a2ad69caff5d1fc5d173a3f8fe31fc7f173bffffdce85a166398e65beeff5ce,0x18c62e31745d1745d1745ce8c5918c5d177e2c67e2c65a2a6762c65a2c6422c631915c58c5c58c5459174551d7f5fd7f5f7695ad7ddfd7ffffbb5a77ffafebff,0x2f7a5ef7bdff0843f0842d0543f08421085a0c832108521082e1082a108437784150ef7bdf7bdef7bde6322cfc59d8b1916322cf456b5ad7ffad6b5ad6b5ad71,0x2a8f87e4f86a4f86b5f86b5f86b50fffffc21087e10fc21087ffffffffffff08421f85294a53ffa5294a521084290a5294fdef7bdff7bdef785e1084210bdeff,0x1107e2a07e2a0762a57e2a55e2a5422a53a2a8b22a8fe2a02e2a0295145515254952209fad6b5fa11ff909face739d4354051f093e1a90359867f0ce73aa3e1,0x16b5aef7bdef7bdef05421054210842f7bdef7bdc1ff8017b82f7bdc11745d1745d1747e0f801fffc1f07c1705c1103a3f8822a0454afc55152af153a318aa31,0xd8c18cb59b9fe7e66fae6bf9bffffe10b4210b4210b4210b4210842108421082d6b5ad6b5b2108320b8421082e0b5ad6bffd6b5ad6b5c19084170842105c16b,0x100400c03000003e0603e0603ac603ac6020c6318c5b00a0300e02818360cb32ccb32cdffffe6c60df32feb3557f37d7f37d7f37d7f37febfafe6fafe6e7f9f,0xe0380e0300c00000fb01d6301d63016630106300c6316c0280c0380a003bd00210042108018c0318c6318c6318b02c00ffd60581608020060180000000380e,0x2c0a53e00001f0001f07c1f02d7fb7ec0f7ec000000b02c0ffbe0003bd0781ef781ef7bc06318c0318c6318c62c0b003ff581605817e02d606300c600000000e,0x3e0ffc40aa7e0fa7e0fb7e0fb7e0ffc5fb03e0fffe0f83e0f8260f801ff8016f83f6fd816f83f6fdbfefffd60000007c1f07c1f07c1ff8000f03c0f02deb03df,0x3ff17c9314c9f17c094ffe907c0d6ffed025bf6881ff885f00922489a26ad60483206fc1fc82d9f83e2b0380203e020004010040100201000003fff83ff103ff,0x1f0001f003a0f816058180000000018004000f800c0012dfb4491244d1353ffa5bffb7ff17c5f493846938420844e1384aa7e2fa6a2fb7e2fb7e2e705fffc5f,0xa5380af8000503e0503e0503a052be052ae052a00529c05298052be0501605014a003e05800b5801f001600001f003e0f83f60021000160050000780000000,0x18b6318c62d8e739ce739ce739ce6298c6298c6318e739c0ffc00bdc17bdee07380e739ce739ce77c1f003fff83e0f82e0b81c0703e000140f814052ae05014a,0xd4a18cd69b9fe7e66fd274f9bbdef694a5294a518cb318cb318cb318cb318c8318c6728c6318c6318c6318c6328c6318c5ad6b5ffeb5ad6b5ae8b5ad6b6318c,0x1700000fc01d8401f84010843f684180fb210802900281005c0a050d4334cd31bf4a7cd2ffe5f353f4319ad3569f37e9537394fd3e6fd3e6fd3e6fd3e697f92,0x3ff07fe5fe3e0fe3e0fd81f07fff07c1f07c1307c00ffc00842100421087c1fffc1fffff08421f85014003ffa0280a021004200a7c14a00000001705c1004017,0x3fffffe0283ff297e02fcbff8318fff00fe3f8c7ca5fe2940641905b3f07cb6063c0f641c0201f020004010028100401000001fffc1ff941fffc1ff9415ffc1f,0x1ff801f0501f02c1f0036000005f97ffc7f18f94bfc7ffffffe5f97f8fff1c47108295184711c47115ffcbffd4bce17f8f97f8f97fff97fff97e899668f97e0,0x200529c05298052bff501405a80a0294007fe007d0007c80f801f003e007c1f07c0807c04000150641905c19038000000007c1f003e0000005001c0038007ea0,0x18c739ce07fe005ee0bdef7039c0739ce739cef83e007fff07c1f05c170380e07d400280a00140501405014057d400280a073ea0281f50140e814af814ab814a,0x18c6758c67e0c6319fb318c6318cfb18c6318c6319e6318c5ad6b5ffeb5ad6b5afcb5ad6c5b18c633ec5b18c6318c5b1ce739ce739ce73b6c7314c633ec5318c,0xf800b00160581605816010000e8320f0320cac0c6000000000000000000007c00a83e0f8280583e00580000000ef7bdf7bdef7bdef798cb318c673ec6319d,0x21ffffffffffffb210832168421085294a53ffa5294a520b8421087e148421084214853f4a5297bdef7bdef782a1082a1084217bdef7bdee04fc006fc005880b,0x5050140001906419a0210003e0c8000000000000000000f801507c1407fe007d6007c00b00000001fffff085a108439f84210fc210ec2108421f8421084210,0x3ff5ad6b5fd69e2d7f103e25fd60594b45884b5afbfff6cbcb18063176582908516c62d7ff93e402c1ff9164fbbee07fe0050a0063e0a7e8007c00a001405014,0x3c00780083e19802098020983e0e4c1faffff07fffffc1f4501447c1f22c0b27c1fffc13983ff07d3f4ac02ffd6b58be05afeba9685a2e825896b5ad745ad6b,0x3f07c3f0503407c3f02c2b07c3fffc1c584135cc1ff8413983ff023e8a93e4a9104fffff07ff507fe80211f07fe40109f05419064080640407fe007c3c0041f,0x841089f5908b5909f27c88fa2a4f92a4413ffffc1ffd41ffa00847c1ff900427c1506419020190101ff80010040100401007ff98020983ff0839304c1f0541f,0x3eb589625ac4b17d6b5896bfad6b4ad6bfad6b6afeb5afe258b8258beb5ad6bf896210beb5ad39ca5bfce72d5fd6b5ac4bcad7f5a49f2349f2717322c4b17d7f,0x4b02419037e0fe40bcad625817f00080200802004027c0402c04000000556b07d6b07d6b0516b02d62fad60fac1f02c1302c096fdab17d6b1556b17e8b5ac5f,0xa5fd294a53f4a5314ce739a6694a50b4cd31fce738a7e9f47d13450b42fd082951847d1fa2114a211f47d096fda2589625896b5fc0b5a40b5fc0b5b40b58802,0x569407e9405285ffe94583eba5280fd280fd01f05013050142fe942d685a1694a17f8fe174a1565fd2852d294fd294fd3945d3e5a1785597f4a5294f9685,0x5f220a52104227d6422d6427c9f21685a7f1fc52852fe94a7c14a7c14a14052d014a7c14a601906414cd285a031f07f20a7c0040100281004011f0201402000,0x2b17d6b15565a168ba144b12d6b12c4b2d16b5afeb5ad2be2d6bf8962e0962fad6b5aca52968b5ac421096b4ffe9cad6258beba14b45884b5fd6927c9322c4b,0x2739ce739ce739ce739ce7f9cd1f4549f2548827ebffd7e847fe427e7f0fe6147c3f407e4093e19cfe1fce7fafebf0fffffd43f47c3f47c3f27c3f27c339cfff,0x2619850140481207f39ce7f0d6bf0fff50fd1f0fd1f0fc9f0fc9f0ce73ffc35ad6b5ad6bfffff39d6739d6739fe739fe739fe739fe75ad6b9fe7f9fe7f3fce73,0x2b5ad6b5afffffd6b5affffffffffceb39ce73fce739ce739fe7f9ce739ceb39ceb39cff39cff39cff39cff39cff39ce7347d1527c952209faff35ca11fc909f,0x124f91a4f93ff993e298bfff9082113e4c9306c1be6f98c631bffffcd8c1be6ffffffd7ff37fff37cdf37cdf37fe6ffffffffe6c60c6ffcdfffff337ff3ffcd5,0x9f2349f2104227c9f2553f17d3517dbf17dbf17fe2fffff24c5327c496fdb517d3f1553f17fff6fc5fffda24893f1345f6ffe24ff296ffffcb7fffffff17fff,0xdf37cdf318df367f9f9b1837ffffffe6fffff3630637fe6fe73faffe6fffe6f9be6f9be6ffcdffffff99a7ff992dfb4491244d1353ffa5bffffedfffff17fe9,0x3e8fa268f9665fa1052a308fa3e8ca246919a6698df31be697ff2f9bfffffe66b4d597cdf954dff9be6f9be6f9bfffcbff91bff319ad37ffffccdffcfff360d8,0x31f47d082951847d1f47d15ffcbffd4bff97fffe3e5ffff8f97ffffd132cd1f2d4bfffcb5f97e5fffe5fe3f8fe3e5f97f8c14b8cff3ffff3fcfcbffff1ffff38,0xcd318c634bf997ffffe7e6335a697ff237fe6335a6fe73facbe6fcaa6ffcdf37cdf37cdffe7ffffe66fcffff98bf2fff8fe31f297f8ffffffffff2fff8fffff,0x3fffffffffffffd6b5ffe759d7ffffffffff3fcfff5ffebffff3fcfff5ffebfffff5ad6b5ffebfae7f9fe7f9fcebfccebfffeb5fd6b5fd7f5fd7f5cd7f2348cd,0xdf337ed37cdfffffffffff34bff91bf8c7cc6fb5bf34cdfffffffcfff37ffffd7ffad7ffafffffd7f5ffeb5ffffffffffad6b5afebfafebfafebfffffffffff,0x4611bff17c5f2ffe64ffe9f9be2f8be6314a630846493e4993e298be4414a420844f93e4c1b066fcdf69be6f9bff37ebf97cdfffe5f37fe6ffcd2ffe46fe31f,0x3e2f9262993e2298a6699a6ffcdf2fcdffffe6f94bf319ad37d1f423e52fd064351f47d156fcbf6fcbff97ff37dbf2fdbf2fd132cd1f2d45f37c55314c537fe5,0x3ff6fc42fcc9f14c5f27d24fd48d254841089525498360c2f9be237fe6f8be64ffe936306f985f11924f90c4c109f10be4f93e4ae3e2fe2a2ffcdff8bf8f8bf8,0x3e936306325264d6a93630632526afebfffd3f37cdf37cdff9be9f9be9f9be999a69f9bff4fdbf17c5f6fd2dffdb5a8aa2fa6bf4fc4d17dbfffc5f17fe9ffd2d,0x266fcff5f9bff956a5a97f2afe5fc7cbf2ff1f963ffc60a5c7e5f2fcbf94bff948a5963ffc4d1f2ccbf44915420a54611545515460d837fe9fa7e6f98c6f993f,0x3ebfaffffffff5afebffd74ffe8bffd7f5fd7fffff5fcbf2a99a6698c631a5ffc8dff98cd69a55ac8dfa98cd69abfaffff956a6f9be6f9be6fffe6fffe6fffff,0x2d6b6fd6f6edce739cfff9cfffffb7ff6def7bb7bd65ffeb5ffebfd3f45d3ff5fd6b5fd7f5fe8b5ad6b5ad6bfafeb5afff5afff5fffffffebfafffffffffffff,0x2f152af1529d1545d1547f152bf152bf152bf152bb152bf152af152a11529d154591547f1529715294a8ffffffedfb7edfb6f7bdff7bfdb7ffeedeb7adeb7ad6,0x1fffff7bdef7bdeee8ba2e8ba2e8ba3ffffffffffffffffbdef78b9d1fc54afc54afc54afc54a]) (hintWords 1024 51 [0x32b054026d0136cca6299aa29ca6298a6085b2004a7084b5591b1299b00a9af0a5ae6b5ac6adaa6a5a869da6695a468da2685a067d7758d9e2142a0a59b6759c,0x3e004011ac6b028bb2ecba2e9ac2ecba2e8ba5e00204db8005b71680a0285c008021686b1aceb3adab170eb168eb00401169b61ac6b1680a29ca70843e6d421,0x1b53bc013bc02005ae3c0ef3bc0100401004013bc012886b00461008072886b1ac61004ec0280a3b8ec1ac6b3b4ed6b4ee3b4ec3b4ec2d46b1acec008020f8ec,0x1b90802108021080130f83e0f83e0f83e0f83e0f83e0f9b0080200843e0800a04c0a6bc0a0280a0080200802060613c002008a20f8610f8a21ac021ac611ac6b,0x2a0a5bd0a4290a5310a4270a4822088220b350a42008020081bd0800a0280a029bc028340d034028150280a23434208822088220979595bb6342a0a55e0a5ba,0x150280a0d80a028e43d4e5394e53d0f43d0f4394f4398e6394e63d0e6094e53d0260f83e0f8e50f8f40603e4c40a029bf0280a0281605816058296f82905829,0x16094256fc250a8290a415094254c4254d4160280ace40a028160280a0283e0f80a0280a0940a02815028150280a4c40a0282502825028200280a0282902818,0x160a42a714294cc1509c2a2088220b3d0a9c50282108020081c40803408434080210d020028c70d0f9700f4084f73dc3e0f8f60c0160581670dc20942970429,0xa0540a08133080200802608020080200a40a028200a80a05415080200d820080200803e0f83e0f83e0f83e0f83e4cc200f8200b81871c25094160582a7182a,0x1605816058260a9ca0a9c97202605826098296fc260a42a0a815098264cc264d816080200802005820080200802070020080160582009420080200982008015,0x30029cd07c0a4c00a055cc0d8360d0344bc360d0340d0360d0360283c054340e0380e0380d0360d0370dc370dc340d034059cb0d42a0a4150a82a0581609425,0xa029cf3ccf3028eb028341705a1682008020158200f8260b8250a5ce0c42008020080200b4200f83e0f83e0f83e0f83e0f83e4c8200543e0280a028253f02a,0x150d0340d0ff3f8fe0d0370d4340dc340dc820d037208340d8340d0340d0160d0340d1d00d4340d0340a8340a434054340d0340d0f30281502b483cc0a028f3,0x260a8253edc80a41509dc16f9d20a40a40501744344f90140500124490d0340f0340d0340d0820d034208340d93d0d1390d0340d03c0d02a0d0290d0270d034,0x2e1582e0b9c3755d2081410b8250a5d60c42a0d02d0b42d0a42d0b41509dca719c275020425090d10950109424fc3f1c9755d40293f3f02a0c0290d0fb3edd3,0x1e44bde120882209e37888220882209bb679955fd74529d978416781b977dde775dc0a98f76c2a0a567768294bdd93ccf36fdd83ccf375c0a3ac34508eb3ac2e,0x2007fdfe7f5fc7edfa7e5f87ddf66594b7c82a7d4297d12e20882209f3208827c9d96e9f17c02a649ef0a8295a9ee0a52e765ed7b1eb7a9e90a9e80a5e7799e5,0x29681808320b5aa0a826087dc290a51081e06440290a4290a6050a4290a6040a4290a82980c290a4294c4290a5102099f208290a5f6209e420a020a4290a601,0x2230a6220a60d0a429685817e1e5886200aa1f8782a4c20d0a4290a61d59e1c86e1a0aa198621785a150aa1484e12835318461083e0e0a4290a4290a60d0a605,0x82798828bc2a0a82a0a4298b8298b5150a6220a4290a42945482688820a4297e4820a4298b0290a42a0a62b0a4290a5300a4298a8290a4298a62889e2689624,0x1330b63a8e429858298e02d0a82a0aa370aa320aa2488e0e0b5a464a36549fb8d42a8d2330a82a0a82a8c82a0aa310a82a0a42a8c0294cc2a0a88268c2a0a9fa,0x2a0a82e9324b9282e926480b82a91c2a8dc2a0aa268961083c2e695537f1e70ba46916444ca3790c2990a1f906408fc290a82a0aa3e63e3d8f23b0b42a0aa37,0x2599625795a55058169223389e066ea5494c1669d975f16d531e29482a91c2a0a82a209a60a82a7f4820aa510a82a0a42a940294c82a93e4e0a82a9342a0a82a,0x228846076617d5b94d7cde305a550582a9b2469ae6a9a42a9a02999e2199a659902998e62985b9982550581697e5e0aa3b0aa5d058169725b0a61a0a65a05816,0x299b6569282a0a6120a6770a6760a6750a6740a429209aa6642a5bc299cc299c8299c4290a4297f8827a88205816058169c26f9ba6d05a5505a52926388d22d,0x1ec0a6830a5340a4290a6820a6810a6800a67f9f8290a42a0a82a0a42a0a66e95e7d87e169f1ab56e7b7fdeb0a67a0a4290a829058290a6799e0290a42a0a429,0x169323a0a42957a8a059aea26880a8290a8299c2598ba136b57053a017b42aa1c290a5340aa860aa850aa840a82a0a4290a51e9be5847a4b8d51e6b19a5fa00,0x296058168a61c63695461180a429a24290581620882058290a829a50290a429a4c29a4829a44290a429a402a9f82a05a8f058290a6889ea8ea362186a8ca2c16,0xd42b4ad4d00a2cc0a028b30a82a058160a82a0a882208160a8290aa9e0a69d0a82aa702a0aa9ba682a0aa990a82a0a82a0a82aa60299f82905a8f05a9791a3b,0x130843e0f8ad3ccad2c8d4350d42b4ad2b4ad350ad2b4d4350ad2b4b02cceb2ccb42ccad2b4342ccaf350d42ccb32b4ad2ccb32ccb00280a2c00a2b4ad028d4,0x3608436084340d0340d0349c8360d034084340d0210d836085b10d0340d80aa7c3404c2104c210f83e0f83e084210f83e9c41508413])) n38_cfg n38_l7 n38_len7 rfl (by decide +kernel)
def n38_d8_2 := [[BW,HZ,JF,KV,ME,OJ],[CB,GJ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,OB,OJ],[GJ,HZ,JF,KV,OB,OJ],[GJ,HZ,IW,KV,ME,OC,OJ],[FY,GJ,HZ,JF,KV,ME,OJ],[GJ,HI,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,OI,OJ],[AJ,GJ,HZ,JF,KV,ME,OJ],[FV,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,MJ,OJ],[FK,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,MQ,OJ],[CE,GJ,HZ,KV,ME,OC,OJ],[AE,CE,GJ,HZ,KV,ME,OJ],[GG,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,OC,OG,OJ],[BJ,GJ,HZ,JF,KV,ME,OJ],[GC,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,LA,ME,OJ],[GI,GJ,HZ,JF,KV,ME,OJ],[CM,GJ,HZ,JF,KV,ME,OJ],[GK,HZ,JF,KV,ME,OJ],[GB,GJ,HZ,JF,KV,ME,OJ],[GB,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,JI,KV,ME,OJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_2 : LevelN true n38_T 8 n38_d8_2 :=
  levelStep_fast (nl := 377) (nx := n38_x7) (hintZip n38_h 2735 (hintWords 32 102 [0x3ffffedffdadef5bffffffffffffffff6ffed6f7adffffffffff7b5ed7b5eceb3aceb3acebbadffffffffffffffffb5ef6b39d6fabeafabeabaaea729cafabea,0x35ed5ad6b5adfffffffffff5fffa5ebffffffafebffffff6ffbf6fffffffd5ade95fffffafebffffff6ffbf6fffffffffffdbf6fdbf6f5bd6f5bd6b5ad6fffff,0x2deb5ad6b7fffffffffffffffedffdadef5bfffffffffedffdadef5bffffffaffffaffffaffffaffed6d7fffb43ecd4356b7ff6d7f56b7bffb33d0d3356b7bd6,0x3deb7bd6f7adef7bfdf7adef7acc633ebffd7ffffeb6316bfafabff97eb2fdef2edf77dcebb19777faeffdd673bce75bcef79df72ddffffffb7edfb7edeb7ade,0x18c77d4a5294a52bea5294a8294a5298a57d4a5295f5295f5295d5295f52957529505294e5294c5295f5294b5294a5299e67bfdff6d6b7fd6f7ad0f320cb7bd6,0xb5d80b5d80b5c0108500b5b00c62c0c600000000e038100380c03800002c050160503fdff61785e1785d8e6398e639cc7419773bebffd7ffffebfafb7842ee,0x19a5fffad7ff0fc3ecfb3fffb9df5699a57ffad7ff0fc3ecfb3fffb81df8014802148500b6018b62d8b8316b5816007feb02c0b02e008400b6018c02c1602c16,0x3ff777f6d77f6d319ab5a1a842dab599a632daefd7a5feda57edaefd5a66bff66bffd7f5f65b50ffe0c8321ad419ffb18c6335a6318c6418bfafffffd6b5fd9a,0x22a57e2a55e2a5422a53a2a8b22a8fe2a52e2a52951d7f5f87ff684350d599ffd98cd3356b320cb5bffffffffffffd6bff87e9f67d7fffddfd6bff87ddf67ddf,0x15ffff5fd7ff0fdff7fdffffdfffffe1785e1785dd1745d1745ce8c2f1fd3ffa7ffffd3f4fde10bc5ce8c5515454afc55152a1153a318aa315455f8a95f8a95d,0x14a5294af6bfff6bffd7f5f84350ffed085b4cd5ad086a1ab7bffb33d6d3356b7adad5adeb421eb7ffffffffffd7ff697affffad7ff0fd3fefdbfffdf7f56bda,0x18e6398e6398e731cefafff5fffffafebedef7bb98c77d4a5295d5294a55d4a5294a5298a57d4a5295f5295f5295d5295f52957529505294e5294c5295f5294b,0x350d5adfb6b56b33ffb3196d3356b319a66accb32dfffffffffff5fffa5ebbffeb5fffff6fb3ebfffeeefd5afe95ffeb5ffbbeefb3eefffeeff7fdbdef7bdef7,0x3deb2d6b5afff5ad8c6316b5ad6b5adce7398c631cc739ce739ce739ce7398c633ec6318c6319d6318c6319e6318c6318c633faefffaeff5fd7d8cd7fffb43f6,0x17ffffebeafabb2edf77ddd775d6759df72dd66599fb32d665ad65b16c731ccb5ad66319685a16b596bb39d6b39d6b598c633bdef59667adeb320c6318c67bd6,0x2f7bddcc63bff57d4a57d5ffabfffa957fabea533eaffd5f52bff52bff52baafabfffabeafdfea543ea53bea533ea57fea52fea5295fef7bdb5ad6b5ad6fafff,0x3f6b7bdff7ffff5bffffffffffffd6bffd6bffffffffffffffffffebfafff5affffffffffffffffffbfedef7bdfffbb1cc733ff7398e65ddf5ffebfffff5fffd,0x1d08420e8398c75dd777a1087a1085a1087a108318cb420c67d90642148420b8420a8421782a1afebfafebf6d5b5afffdaffff6ffbfefdb5af5adfffedefdb5a,0x15f8a95d8abfd8abf78a9508a94e8aa2c8aa3f8a94b8a94a547fdff610843d087a10841966599665a0c6418c8428ba517ffd28ba2e908421482d8c5ddd775dd7,0x2f7bdef7bc1508415084210bdef7bdef7ff7fdbdef7bfff7745d1747f173a2ebc7fffffffffffdfffb7bdef173a315455157fb1fc54abc54e8c62a8c55157e2a,0x14a5fd4a52bfdef7b085a1085a1085a0c85a1084210b421084210b5ad6b5ad6b5a0c8420c87e16842108421685294a53ffa5294a517084210a421084294a52f7,0x3fffc2f0bc3ffbb9ce73bff73a1077e9ffd3ffffe9fffef085dce73beafabeaffffffa950fabeafabeafabff52bff52bbf57fff57eff52a1f529df5299f52bff,0x18c633ec6318c8318c62d6b5afff5ad6b5ad7082d8c631ce739ce739d08398c631cc739cefb18cfb18cb318cfb18cb318c8318c6318b6318b6318a6318e6299f,0x150fa94efa94cfa95ffa94bfa94a57fffffff6fdbf6fdbd6f5bd6f5ad6b5b9ce739fff39fffff6e72d6f7adbdef7fdeff6deed6f7adbdef7def7b0b42d0b42cc,0x3ffbdef7bfff7739ce77fee739ceffffffffffffffffdef7bb9ce77fea57fea57feafffeafdfea55fea53bea53bea57fea57fea57fea57fea577eafffeafdfea,0x18c6318b639ce739ce739ce7398a6318a6318c639ce77ffffded7b5ed7b3aceb3aceb3aeeb7fffffffffffffffed7bdace75beafabeafaaeaba9ca72beafabff,0x77bdedad6b5ad6b5acc6598c6598c6598c6598c6418c6598c63196632cc6318c631966318c5ad6b5ffeb5ad6b5ad6b5ad8c6318b]) (hintWords 1024 51 [0x300c030084f16c8210f83e0942509425096770c02509421094250843e0f825094250943008436084250d0250d8349cc3009425084250d0210d836086a00d034,0x19e0300942500425084010840109425084010043e0040100407008070c02101c07084073c5b30840701c3e01c0701c070040709430084300843e0f83e0f830,0x25096790c02509421094250843e0f8300c0300c0213c6a10843e0f8250942509430028020282100830084020c0210083e008020f83e0f83e008020940109402,0x7029d873c36028340d00a9ec360d0340d0366d8340d80aa88340840a0c0130942502a7a0c0250942109525028216d42149430084300843e0f83e0f82509425,0x701c0701c0701c0700407008020040101c070280202802008020080200802004020067e02801004010040100401004070080701c0701c0701c0701c0701c01,0x1b801c0701c0701c07004070d820080360d034082800d8340d0340d1b70d80aa8c340080200802008023cc013cc020067f498f33cc0100401004010040700807,0x36028340d00aa10360d0340d0360d03602aa40d00a00830008020080200802008250042500801a0c300942500425004010040100401004070080701c0747807,0x3ea200a04c3e0083e008020083e008020f83e008020980109802006870c426098010f801004010043e00401004070080701c3e01c0701c0701c0701c0700407,0x3402a8a0d8340d00701c3601c0701c0704c0701c0701c0701c3401c070d8070280701c070601801c0701c0701c070d00701c070942502a890c0250946c0286c,0x12805801058020068f09c1605801004010040139c014a8014a0014a4070080749c6101c3e01c0701c0739c0749c074a00749c070040749c0701c0701c0701c34,0x18a502001c0701c0701c340d0340d034a44360d03401c0701c070d80a01c070d02002a900801300802008020603e39c020083e39ce74a002009280f9284a0e7,0x3e0f83e01c2101c2101c0701c070d034082950d8340d00701c2101c0701c070840701c0701c0701c0701c3601c0a01c0701c2101c0701c0701c070d00701c07,0x70840701c1301c0701c0701c070d0070d0070d8070280701c0704c0701c0701c0701c3401c0701c13084130841505421086990542104c13084210843ea600a,0x29e0283108436084260d0260d834a6c3109826084260d0210d836084320d03401c2101c2101c0701c070d0340d0340d29a0d8340d02101c070843601c36])) n38_cfg n38_l7 n38_len7 rfl (by decide +kernel)
def n38_d8 : List (List Nat) := (n38_d8_0 ++ (n38_d8_1 ++ n38_d8_2))
theorem n38_l8 : LevelN true n38_T 8 n38_d8 := (LevelN_append n38_l8_0 (LevelN_append n38_l8_1 n38_l8_2))
def n38_x8 := toC16 n38_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len8 : 154 = n38_d8.length := by decide +kernel
def n38_d9 := [[EW,GJ,HZ,JF,KV,ME,OJ],[DT,GJ,HZ,JF,KV,ME,OJ],[FG,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KF,KV,ME,OJ],[BR,GJ,HZ,JF,KV,ME,OJ],[EF,GJ,HZ,JF,KV,ME,OJ],[FR,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,LQ,ME,OJ],[AS,GJ,HZ,JF,KV,ME,OJ],[EI,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,NP,OJ],[O,GJ,HZ,JF,KV,ME,OJ],[GJ,GT,HZ,JF,KV,ME,OJ],[BZ,GJ,HZ,JF,KV,ME,OJ],[GJ,HB,HZ,JF,KV,ME,OJ],[AY,GJ,HZ,JF,KV,ME,OJ],[GJ,HY,HZ,JF,KV,ME,OJ],[GJ,HY,HZ,JF,KV,ME],[GJ,HY,JF,KV,ME],[A,GJ,HZ,JF,KV,ME],[GJ,HZ,IW,JF,KV,ME,OJ],[GJ,HZ,JF,KV,MC,ME,OJ],[BA,GJ,HZ,JF,KV,ME,OJ],[CE,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,OC,OJ],[AE,GJ,HZ,JF,KV,ME,OJ],[GJ,HZ,JF,KV,ME,OG,OJ],[AH,GJ,HZ,JF,KV,ME,OJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l9 : LevelN true n38_T 9 n38_d9 :=
  levelStep_fast (nl := 154) (nx := n38_x8) (hintZip n38_h 3001 (hintWords 32 102 [0x2ff77ddf77ddf75ddfe7f9fffffce7f9fffef7e7dcee6d5b56feae6d57fab97571ca77d5bdf15cdef9ffab9ffabfffab9cfab97fab97fabeefab8efab7bdf38a,0x3fffff9fe73ffff39ffffffe7f9fe7f9bdef7bfef7bdeffbdef7bdef7fdf37bdef7bfef7bfef7bfef7bfef7bfef7bfef7bfef7bfef7be6f7bdefffffeffbfeff,0x3ffffff6bded673adfdab7f56d5b55d5756ddf57f6efed5bfabfffabfffabfffffeaffffffabf7fabf7fab7b77fff573ff57feafffffffffffffffffffffffff,0x19d6799edfd9c5f3ebfff9c5fd7d5f17ee2f6cdb38b5b18bdbbeeefddbdbbdf76f6ededdb76d9fdbb6e5bbffffef6bdaf6bd9d6759d675beebbbf6ffffffffff,0x157fabf757f6edb3eada96afffeafffeaff7eaff7eafdfeafdfeaded9f5f15c5fd5ffabfdff7feffbbeffb6cfff6cfff6cff76cff76cfff7edb3ffdf99f67d9d,0x36ededdbe3beeddbeeddbeeddbeeddbeeddbeeddbfb771dbb71dbb6f6eff7fdbfafebfafe67d9f6759dfb2ecffbebffd7ffffebfafabbdfcb6317b57d5dfabfb,0x3fffabfffabfffabfffab7bbfddf57ddf57ffc573ff57feaffffffdbf6fdbf6759d6759d6759d6e739ce7ffce7ffffdbffb59ceb6f6edfddb76dd677ddfdbb6e,0x3f7deefbfdf7bbeefb87f77ffefbddf7bbd397fffffbdaf6bdaf6759d6759d677eeefdbffffffffffffffff6bded673adb56d5ffabfb56eff57f77729cadab6a,0x1df57e9c5729f57feafffffdc3ffdc3ffdc3fbdc3fb87e1f87e1fdfe1fffffffffffdfffb86e1fdffff843fca73f4fff9ca7e9fe5370dc394a4214a729fdeeff,0x3ffffe1f87e1f87ddf77ddf77ddf843fffd3ffa7ffffd3f4fd210a51cefff6affd5fdab7f57f77dc3ea77d5f72bfb553eafffeafffeafffeafffeadee1f77d5f,0x2f6bdaf6f5bd6f5bd6b5ef6e739ce7ffce7ffffdaf7b5bdeb6efbbfff7deeffddf77dded7f5f77ddff7ddbf7ddbf7ddbf7ddbfbbfefbb7efbb72fbb72fbb6f77,0x37bdef7fdffffffffffff7bdef7fdfffffffffffffce739cfff9ce6f7bdef9bfffffe739ce739cdef7bfef7bdef7bdff7bdef7bfef7fdef7bdef7be6fffffef6,0x3fffffffbdfff73bffdab7f57f7bdefeafdd57fa9df57dcafed5bfabfffabfffab7bdfeff57eff57ddf57ddf57ffc57fff57feadeffbdeffbfffffdff7ffffff,0x3ebfaedf5fd7fe2febfdbebfdbebfdbebfdbebfdbebfdbff5ffebe7f9fe7f9fb7ff6b2d76e2d7cddbebdaff6fffffbfeffbfeff77ddf77ddf75ddfffffffffff,0x3dfe2f8cfaf8efbbaee3bcee39cc63b8e5bbfffb3fffb3fdfb3fdfb3fefb3fefb39c67febfbb6cdbbecffffffdbf6fdbf65d9765d9765d976fafff5fffffafeb,0x296fd3f6fd3f6fd3f6fd3f6e729fa7edfa7edffd39fe7fffe7ed4a5adef5b94a7376fd374fdbfdff7feffbbeff99f67d9d6759e67bebffd7ffffebfafabfffeb,0x397e5ef085ff7e5f97a5ffffc3fffc3fffc3fffc39c87fff87fff87ff4fdf70ddff0fffffa5a96a5a96f5bd6f5bd6b7e94fdbf4ffe9fffff4fd3fca7e9fe529e,0x33ffff3ffffffe73ffe73ffe7f9fe7f9fe7f9fff3fcff3fcdf3f9df3fffffff87e1f87e1fffffffffffffe10ffff4ffe9fffff4fd3ffe5390fd29fffe9fe5ff7,0x3fcff3fce7f9fffffffffffffffffffffffffffffffffffffffffffffffff9cffffffff9cff3ffff3ffff3ffff3ffff3ffff3ffe739fcffffcffffcffffcffff,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fffe7fffe7fffe7fffe7fffe7fffffffffffffffffffff9fe7f9fe7f9fe7ffc,0x3ffb7fffffffffdbffffed6ffbdfb6edfffffffefffb7ffffffffffffffffffff3fcff3fcff3fcff3fcff3fcff3fcff39ce7fffffffffffffffffffff9cfffff,0x1ce631df72ddfffffffdbffb7edfb7adeb7bf6ffadfb7edffdbffffff6ffffffdbffffff6ffffffdbffb7ff6ffffffffffffffffdbffffed6f7adfb7fffffffc,0x21bbfe1feffbf67edf67edf67edf67ed0b42d0b42dffc1966599665bff67d9f87ff6fafff5fffffafebef17f6719f5ae10a2d8c5fddf775df76ddf66d9f75e10,0x21687ed0b42deb7adeb7adffdbf0fdbf4ffe9fffff4fd3f4fc21fa53d4b7effbfeffbdff087ef6bfaffbd2fff7e1ff7e1ff7e1ff7e1ffc3ffb7e9f8729f87efb,0x2ccb33f6fb2dffdbecfdbebffd7ffffebfafabfaecb6317f77ddd77dd677dcefb19f77dcb77fff67fff67fff67fff67ff6ffd9f5f19c5fd9f76d9b77d9ffffff,0x3ecffbfdf7ffe67d9fffd9f67fbfff7ecf33fefafff5ffffff17f6719f5afebeafebf2d8c5fddf76ddf66d9f77faeffdde77dce631df72ddfeffbfb7edfb7ecc,0x3fffffffffffdfffb6ffed6ef6dfffffdfffb6ffed6ef6dffffffefedfefedfff7f6fdbf6fdbffb7fbfb73bfb7fbbb6fbfb7d9fffd9ffffbfefffdffbfeffbec,0x3f0fc3fffffffffff087ff4ffe9fffffca7e1c87e94fd3f484294fd3ffbfefbbfe1b87effbfef7842ffbfeffbd2ffeffbfb7edfb7eddb76dfff7fdfdbf6b5bf6,0x2d6f7adffffffffff6ffed6f7adffffffffedfffedffffffb7edfb7edfb7ffcb73ffb7ffffeedfdffffb7e1fffe1fffffffffff87e1fffe1f87fffffffffffff,0x7fffffedfb7fffffff6f5bd6f5bd6b5ad6ffffffffffffffffdbff]) (hintWords 1024 51 [0x3404d38094150541304c1f4dc184d8160d83604c360982604c360942504c250d0360d1354d0340d0130d0340593309436054364c81304c1604d3107c184c018,0x13d4f0180601807c184ec1809434060340612c0601304c1304c15054150541304c1304c15054150541304c1304c260953a094340d1390543404c3404c340d034,0x14450d4207c0a0292c029410541302813500180c0360d8134fc1809434094360d13e0c025094340943404c300c01806025094300d818054360601604c1806018,0x182340a0280a54d527ad51029507a54f5388c0294d5314b52818061df028150540a728135254804c1f51d4607d454c0180601302815028130540a0540a04c13,0x1595601f07c310d8150543607c130841f55c2104c1807d56060260d03407d2d07c1304c1304c3e0f83e0f9550541304c1304c3e0f8150f8180541504c1307d54,0x1304d2d0543e0803e04c3e04c3e57d5e0f95d0603e0f83e0815c0541304c3e0801504c1f0f94a0c4210d82156c1f09834098360d15a0c426098210983408421,0x2059e00599650c8130f9d2081cd0c83221c1f52d404e1337e82005415081cb04c13591635881306147584185813107c1f04c2008013054200542004c1308020,0x1715c16f5b96d0541304c1304c1504d5853013084130856c0542104c130842104c870541504c1307c185acc70802004c200801f04c3e0f83e0f96a5a43e80968,0x1604c36054130d82704d6404c1f0614904c1804c3404c340581304c150541304c1304c1305415054155d01f04c1304c1305415054155cc1804c1304d7204c13,0x1806025060300c0f13c43e0fa10060130d83604c363c41304c363c41304cf105834058360d17509c160583404c3404c343c4343c41309c1304c135654d04c13,0x25028150540a5e8130582504c255e42507c18060254c0300c0300c03e0f83e0f825094255e03009425094250f818060180c0180541804c180581807c185dc18,0x2660431098260982107c1f0c4150541f04c1f058130601f600180981f0c431084f10861907c1602a18028160280a094250297d5f025094255ec25094180600a,0x3e094250f8260982061183098260982607c1f5ec250983e0803e09820054150818204c2605826098130603e5e4260f81807c1f099310c4210c4210942509826,0x1604c1607d826298907c260617a62187060250541505427055ce05416059650994e09415058154d1864c98505820080160802007c1f5f83e0803e0583e0583e,0x26098160981609a160c02505427054250941609416094260958b094160582705416054160541605816058160583160c2605831098305f025058300941305816,0x2605981098165f42505978094160581605826645900982563d8e0941609c16058165982653c254e416059356358c05816058150581505816874310981509c15,0x1a3689a1059a067c166799d6719b6699966197059755b4165b1675715a555505053e659956519305826058260582505825098256482505816058160581605984,0x1609816098160941609426095a90941605826098250941605968099510941605416054260543105425054300552e0582705815054166a1a705816699a5059a4,0x2509425095a10c0250942109425084250f83e094186b4180941805818060180c0300c030084f15b8215a43e0f81f548186b0186ac186a818060180942509425,0x18b3cd796c9d40296f51db14e83008430084300f83e0c03e0f8186c0180601f062470c0180601809c15060180601604c18084186bdae060210601f0601806025,0x25094250c020479705a95b094300601506013061b60612f0601806025060186d4184980a84c150564c04db46cc130601807c1f07c1807c1890da9029a28b192,0x1a40c426098260f831029710f9534fc260c43e054150f81f04c3e07db80f813060184bc1f0981f6dc1f0c020080300c03007c180601809425081a30c02509425,0x1f6cc1f059bc0580a0281304c1306013061b96c0160580a6942705816058160581604c0a525bb0597204c1304c310283e0f83e0f9ba6e41f0601f060260980a,0x256983009425094250f83e04c3004c3004c130f83e04c2504c250c018054180581807c186fc180601809418061be060270540a05427028160281806027029bd,0x3e061b30603e058210f9bc0583e0f83e05816081a709c160581605816084160f813081647002104c3e04c130c0300f83e0f83e4ad2b060186e8180942509425,0x1f07c1607c2104c130601f714180981f07c1f711c307c1f7081f04c1f09c150841509c21058210802107c1f084210841304c1307c2104c1f084270f8200f9c1,0x31084310841f07c1307c2107c2104c2609826098266a03109826084260982107c1f04c3104c310841304c2107c1304c2604c260c41f05415])) n38_cfg n38_l8 n38_len8 rfl (by decide +kernel)
def n38_x9 := toC16 n38_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len9 : 28 = n38_d9.length := by decide +kernel
def n38_d10 := [[GJ,HZ,JF,KV,ME,OJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l10 : LevelN true n38_T 10 n38_d10 :=
  levelStep_fast (nl := 28) (nx := n38_x9) (hintWords 512 56 [0xa3d182d551389ea816a2d102d43a1506815b0b4fc4e169f5667b3c0b0582c160b4ec2d3a0b4e42d38a489c4f480b4de6c169acd2673298cc25f2e968582d2c,0x270b09c2d571389eac16]) n38_cfg n38_l9 n38_len9 rfl (by decide +kernel)
def n38_x10 := toC16 n38_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len10 : 1 = n38_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 11 :=
  lowSearch n38_B n38_l10 (by decide +kernel)

def raw : Nat := 807002382134083744
def wit : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [15, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n38_T) (V := 13) (p0 := 16) (p1 := 50) (p2 := 59) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n38_B n38_L h hlt
end PEqualNP.Outside.V_meta_127729__k13
theorem PEqualNP.Outside.V_meta_127729__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (807002382134083744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (807002382134083744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127729__k13.upper, PEqualNP.Outside.V_meta_127729__k13.lower⟩
