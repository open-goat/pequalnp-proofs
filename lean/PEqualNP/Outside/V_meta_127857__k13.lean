import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127857__k13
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

def A : Nat := 0xaaaaaaaa
def B : Nat := 0xcccccccc
def C : Nat := 0xf0f0f0f0
def D : Nat := 0xfcfcfcfc
def E : Nat := 0xff00ff00
def F : Nat := 0xffff0000
def G : Nat := 0xaaaa0000aaaa
def H : Nat := 0xcccc0000cccc
def I : Nat := 0xf0f00000f0f0
def J : Nat := 0xff000000ff00
def K : Nat := 0xffff00000000
def L : Nat := 0x55000000550000
def M : Nat := 0xaa00aa00aa00aa
def N : Nat := 0xcc00cc00cc00cc
def O : Nat := 0xcc00cccccccccc
def P : Nat := 0xf000f000f000f0
def Q : Nat := 0xf000f0f0f0f0f0
def R : Nat := 0xff000000ff0000
def S : Nat := 0xff0000aaffaaaa
def T : Nat := 0xff0000ffff0000
def U : Nat := 0xff00aa00ff00aa
def V : Nat := 0xff00aaffffaaaa
def X : Nat := 0xff00f000ff0000
def Y : Nat := 0xff00ff00000000
def Z : Nat := 0x3000300ff00ff00
def AA : Nat := 0x707000077770000
def AB : Nat := 0xa0a0a0a0a0a0a0a
def AC : Nat := 0xa0a0a0aaaaaaaaa
def AD : Nat := 0xa0f0a0aaaffaaaa
def AE : Nat := 0xaff0aff0a0a0a0a
def AF : Nat := 0xc000c0ccc00cccc
def AG : Nat := 0xc0c0c0c0c0c0c0c
def AH : Nat := 0xc0c0c0ccccccccc
def AI : Nat := 0xc0ccccc0c0ccccc
def AJ : Nat := 0xccc0ccc0ccc0ccc
def AK : Nat := 0xcff0cff0c0c0c0c
def AL : Nat := 0xf000f000f000f00
def AM : Nat := 0xf000f00ff00ff00
def AN : Nat := 0xf050f00ff55ff00
def AO : Nat := 0xf0a0f0affaaffaa
def AP : Nat := 0xf0c0f0cffccffcc
def AQ : Nat := 0xf0f00000f0f0000
def AR : Nat := 0xf0f0000ffff0000
def AS : Nat := 0xf0f0a0a0f0f0a0a
def AT : Nat := 0xf0f0a0affffaaaa
def AU : Nat := 0xf0f0f000f0f0f00
def AV : Nat := 0xf0f0f00ffffff00
def AW : Nat := 0xf0f0f0f00000000
def AX : Nat := 0xf0f0f0f0a0a0a0a
def AY : Nat := 0xf0f0f0f0c0c0c0c
def AZ : Nat := 0xf0fffff00000000
def BA : Nat := 0xfff00000fff0000
def BB : Nat := 0xfff0aaa0fff0aaa
def BC : Nat := 0xfff0fff00000000
def BD : Nat := 0xfff0fff0aaa0aaa
def BE : Nat := 0xfff0fff0ccc0ccc
def BF : Nat := 0x2222222222222222
def BG : Nat := 0x22ff222222ff2222
def BH : Nat := 0x2a2a2a2a2a2a2a2a
def BI : Nat := 0x30003000f0f0f0f0
def BJ : Nat := 0x3030303020202020
def BK : Nat := 0x3030303030303030
def BL : Nat := 0x30303030f0f0f0f0
def BM : Nat := 0x30f030f030f030f0
def BN : Nat := 0x3232323232323232
def BO : Nat := 0x3300330033003300
def BP : Nat := 0x3300330077007700
def BQ : Nat := 0x33003300f3f0f3f0
def BR : Nat := 0x33003300ff00ff00
def BS : Nat := 0x3333000033330000
def BT : Nat := 0x33330000ffff0000
def BU : Nat := 0x33332222ffffaaaa
def BV : Nat := 0x33333300ffffff00
def BW : Nat := 0x3333333300000000
def BX : Nat := 0x3333333322222222
def BY : Nat := 0x33ff000033ff0000
def BZ : Nat := 0x33ff22aa33ff22aa
def CA : Nat := 0x33ff333300000000
def CB : Nat := 0x33ff333300ff0000
def CC : Nat := 0x33ff33ff00000000
def CD : Nat := 0x3f3f3f3f00000000
def CE : Nat := 0x4444444444444444
def CF : Nat := 0x44444444cccccccc
def CG : Nat := 0x44cc44cc44cc44cc
def CH : Nat := 0x4c4c4c4c4c4c4c4c
def CI : Nat := 0x5050505050505050
def CJ : Nat := 0x50505050f0f0f0f0
def CK : Nat := 0x50f050f050f050f0
def CL : Nat := 0x5500550055005500
def CM : Nat := 0x5555000055550000
def CN : Nat := 0x55550000ffff0000
def CO : Nat := 0x5555505055550000
def CP : Nat := 0x5555550055555500
def CQ : Nat := 0x5555555500000000
def CR : Nat := 0x55ff000055ff0000
def CS : Nat := 0x55ff55ff00000000
def CT : Nat := 0x5f5f00005f5f0000
def CU : Nat := 0x5f5f5f5f00000000
def CV : Nat := 0x7070707070707070
def CW : Nat := 0x7300730073007300
def CX : Nat := 0x7700770077007700
def CY : Nat := 0x7777000077770000
def CZ : Nat := 0x7777777700000000
def DA : Nat := 0x8888888888888888
def DB : Nat := 0x88888888cccccccc
def DC : Nat := 0x8888aaaa8888aaaa
def DD : Nat := 0x88aa88aa88aa88aa
def DE : Nat := 0x88cc88cc88cc88cc
def DF : Nat := 0x88f888f888f888f8
def DG : Nat := 0x88ff888888ff8888
def DH : Nat := 0x88ff88ff88888888
def DI : Nat := 0x8a8a8a8a8a8a8a8a
def DJ : Nat := 0x8c8c8c8c8c8c8c8c
def DK : Nat := 0x8fff8fff88888888
def DL : Nat := 0xa0a0a0a0a0a0a0a0
def DM : Nat := 0xa0a0a0a0f0f0f0f0
def DN : Nat := 0xa0f0a0f0a0f0a0f0
def DO : Nat := 0xa0ffa0a0a0ffa0a0
def DP : Nat := 0xa2a2a2a2a2a2a2a2
def DQ : Nat := 0xa8a8a8a8a8a8a8a8
def DR : Nat := 0xaa00aa00aa00aa00
def DS : Nat := 0xaaaa0000aaaa0000
def DT : Nat := 0xaaaaaaaa00000000
def DU : Nat := 0xaaaaaaaaaaaaaaaa
def DV : Nat := 0xaaff0000aaff0000
def DW : Nat := 0xaaffaaaa00ff0000
def DX : Nat := 0xaaffaaaaaaffaaaa
def DY : Nat := 0xaaffaaff00000000
def DZ : Nat := 0xafafaaaaffffaaaa
def EA : Nat := 0xafafafaf00000000
def EB : Nat := 0xb0b0b0b0b0b0b0b0
def EC : Nat := 0xbbaabbaabbaabbaa
def ED : Nat := 0xbbbbaaaabbbbaaaa
def EE : Nat := 0xbbbbbbbb00000000
def EF : Nat := 0xc0c0c0c000000000
def EG : Nat := 0xc0c0c0c0c0c0c0c0
def EH : Nat := 0xc0c0c0c0cccccccc
def EI : Nat := 0xc0c0c0c0f0f0f0f0
def EJ : Nat := 0xc0c0ccccc0c0cccc
def EK : Nat := 0xc0c0f0f0c0c0f0f0
def EL : Nat := 0xc0ccc0ccc0ccc0cc
def EM : Nat := 0xc0f0c0f0c0f0c0f0
def EN : Nat := 0xc4c4c4c4c4c4c4c4
def EO : Nat := 0xc8c8c8c8c8c8c8c8
def EP : Nat := 0xcc00cc00cc00cc00
def EQ : Nat := 0xcc00cc00cccccccc
def ER : Nat := 0xcc00cccccc00cccc
def ES : Nat := 0xcc0ccc0ccc0ccc0c
def ET : Nat := 0xcc44cc44cc44cc44
def EU : Nat := 0xcc88cc88cc88cc88
def EV : Nat := 0xccc0ccc0ccc0ccc0
def EW : Nat := 0xcccc0000cccc0000
def EX : Nat := 0xcccccccc00000000
def EY : Nat := 0xcccccccc0000cccc
def EZ : Nat := 0xcccccccc00cc00cc
def FA : Nat := 0xcccccccc0c0c0c0c
def FB : Nat := 0xcccccccc44444444
def FC : Nat := 0xcccccccc88888888
def FD : Nat := 0xccccccccc0c0c0c0
def FE : Nat := 0xcccccccccc00cc00
def FF : Nat := 0xcccccccccccccccc
def FG : Nat := 0xccccffff00000000
def FH : Nat := 0xccfcccfc00f000f0
def FI : Nat := 0xccff0000ccff0000
def FJ : Nat := 0xccffcccc00ff0000
def FK : Nat := 0xccffccccccffcccc
def FL : Nat := 0xccffccee00ff00aa
def FM : Nat := 0xccffccff00000000
def FN : Nat := 0xccffccff88aa88aa
def FO : Nat := 0xcf00cf00cf00cf00
def FP : Nat := 0xcfcfcfcf00000000
def FQ : Nat := 0xd0d0d0d0d0d0d0d0
def FR : Nat := 0xdcdcdcdcdcdcdcdc
def FS : Nat := 0xdddd0000dddd0000
def FT : Nat := 0xdddddddd00000000
def FU : Nat := 0xe0e0e0e0e0e0e0e0
def FV : Nat := 0xeaeaeaeaeaeaeaea
def FW : Nat := 0xecececececececec
def FX : Nat := 0xeeeeeeee00000000
def FY : Nat := 0xeeeeeeeeeeeeeeee
def FZ : Nat := 0xf000f000a000a000
def GA : Nat := 0xf000f000c000c000
def GB : Nat := 0xf000f000f000f000
def GC : Nat := 0xf000f000f0f0f0f0
def GD : Nat := 0xf000f000faaafaaa
def GE : Nat := 0xf000f000fcccfccc
def GF : Nat := 0xf000f55500000000
def GG : Nat := 0xf030f030f030f030
def GH : Nat := 0xf050f050f050f050
def GI : Nat := 0xf0a0f0a0f0a0f0a0
def GJ : Nat := 0xf0c0f0c0f0c0f0c0
def GK : Nat := 0xf0f00000f0f00000
def GM : Nat := 0xf0f00000f0f0f0f0
def GN : Nat := 0xf0f03030f0f03030
def GO : Nat := 0xf0f0a0a0f0f0a0a0
def GP : Nat := 0xf0f0c0c0f0f0c0c0
def GQ : Nat := 0xf0f0f000f0f0f000
def GR : Nat := 0xf0f0f0f000000000
def GS : Nat := 0xf0f0f0f000f000f0
def GT : Nat := 0xf0f0f0f030303030
def GU : Nat := 0xf0f0f0f050505050
def GV : Nat := 0xf0f0f0f0a0a0a0a0
def GW : Nat := 0xf0f0f0f0c0c0c0c0
def GX : Nat := 0xf0f0f0f0f000f000
def GY : Nat := 0xf0f0f0f0f0f00000
def GZ : Nat := 0xf0f0f0f0f0f0f0f0
def HA : Nat := 0xf0f0ffff00000000
def HB : Nat := 0xf0faf0fa00aa00aa
def HC : Nat := 0xf0fcf0fc00cc00cc
def HD : Nat := 0xf0ff0000f0ff0000
def HE : Nat := 0xf0ffa0aa00ff00aa
def HF : Nat := 0xf0ffa0aaf0ffa0aa
def HG : Nat := 0xf0fff0f000ff0000
def HH : Nat := 0xf0fff0fa00ff00aa
def HI : Nat := 0xf0fff0ff00000000
def HJ : Nat := 0xf2f2f2f2f2f2f2f2
def HK : Nat := 0xf3f0f3f033003300
def HL : Nat := 0xf3f3f3f300000000
def HM : Nat := 0xf5f0f5f055005500
def HN : Nat := 0xf5f50000f5f50000
def HO : Nat := 0xf5f5f0f055550000
def HP : Nat := 0xf5f5f5f500000000
def HQ : Nat := 0xf888f888f888f888
def HR : Nat := 0xf8f8f8f888888888
def HS : Nat := 0xf8fff8f888ff8888
def HT : Nat := 0xfa00fa00fa00fa00
def HU : Nat := 0xfafafafa00000000
def HV : Nat := 0xfafafafaaaaaaaaa
def HW : Nat := 0xfafafafafafafafa
def HX : Nat := 0xfc00fc00fcfcfcfc
def HY : Nat := 0xfcccfcccf000f000
def HZ : Nat := 0xfcf0fcf0cc00cc00
def IA : Nat := 0xfcfcfcfc00000000
def IB : Nat := 0xfcfcfcfc00fc00fc
def IC : Nat := 0xfcfcfcfc0c0c0c0c
def ID : Nat := 0xfcfcfcfccccccccc
def IE : Nat := 0xfcfcfcfcfc00fc00
def IF : Nat := 0xfcfcfcfcfcccfccc
def IG : Nat := 0xfcfcfcfcfcfcfcfc
def IH : Nat := 0xfcfffcfcccffcccc
def II : Nat := 0xff000000ff000000
def IJ : Nat := 0xff00ff0000000000
def IK : Nat := 0xff00ff00ff00ff00
def IL : Nat := 0xff00ffff00000000
def IM : Nat := 0xff0fff00ffffff00
def IN : Nat := 0xff0fff0f00000000
def IO : Nat := 0xff22ff22ff22ff22
def IP : Nat := 0xff33ff3300000000
def IQ : Nat := 0xff550000ff550000
def IR : Nat := 0xff55ff00ff55ff00
def IS : Nat := 0xff55ff5500000000
def IT : Nat := 0xff88ff88ff88ff88
def IU : Nat := 0xffaaffaa00000000
def IV : Nat := 0xffaaffaaffaaffaa
def IW : Nat := 0xffcc0000ffcc0000
def IX : Nat := 0xffccffcc00000000
def IY : Nat := 0xffccffccff00ff00
def IZ : Nat := 0xffccffccffccffcc
def JA : Nat := 0xfff0fff000000000
def JB : Nat := 0xfff0fff0ff00ff00
def JC : Nat := 0xfff0fff0fff0fff0
def JD : Nat := 0xfffcfffcff00ff00
def JE : Nat := 0xffff000000000000
def JF : Nat := 0xffff000000ff0000
def JG : Nat := 0xffff000055550000
def JH : Nat := 0xffff0000ffff0000
def JI : Nat := 0xffff0000ffffaaaa
def JJ : Nat := 0xffff0000ffffff00
def JK : Nat := 0xffff00aaffff00aa
def JL : Nat := 0xffff0a0affff0a0a
def JM : Nat := 0xffff0f00ffff0f00
def JN : Nat := 0xffff2222ffff2222
def JO : Nat := 0xffff3300ffff3300
def JP : Nat := 0xffff5500ffff5500
def JQ : Nat := 0xffff8888ffff8888
def JR : Nat := 0xffffa0a0ffffa0a0
def JS : Nat := 0xffffaa00ffffaa00
def JT : Nat := 0xffffaaaaffff0000
def JU : Nat := 0xffffaaaaffffaaaa
def JV : Nat := 0xffffcc00ffffcc00
def JW : Nat := 0xffffccccffff0000
def JX : Nat := 0xffffccccffffcccc
def JY : Nat := 0xfffff000fffff000
def JZ : Nat := 0xfffff0f0ffff0000
def KA : Nat := 0xfffff0f0fffff0f0
def KB : Nat := 0xffffff00ffff0000
def KC : Nat := 0xffffff00ffffff00
def KD : Nat := 0xffffffaaffffffaa
def KE : Nat := 0xffffffff00000000
def KF : Nat := 0xffffffff00ff0000
def KG : Nat := 0xffffffff0a0a0a0a
def KH : Nat := 0xffffffff88888888
def KI : Nat := 0xffffffffaaaaaaaa
def KJ : Nat := 0xffffffffcccccccc
def KK : Nat := 0xfffffffff0f0f0f0
def KL : Nat := 0xffffffffff00ff00
def KM : Nat := 0xffffffffffff0000
def n0_T : Nat := 0x9898989898989898
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [8,16,0x80]
def n0_QM : List Nat := [1,2,4,32,64]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 31 3 5 32 0x421 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[BN,DU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[DU,FF,HW],[BK,DU,FF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [0]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0x6c]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0xacacacacacacacac
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,32,0x80]
def n1_QM : List Nat := [1,2,16,64]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d2 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 1 = n1_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 3 :=
  lowSearch n1_B n1_l2 (by decide +kernel)
def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,16]
def n2_QM : List Nat := [1,4,32,64,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[DU,EB],[FV,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 2 = n2_d1.length := by decide +kernel
def n2_d2 := [[DU,FY,GZ],[CE,DU,GZ],[DU,EG,GZ],[BK,DU,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 2) (nx := n2_x1) (hintWords 2 512 [2]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 4 = n2_d2.length := by decide +kernel
def n2_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 4) (nx := n2_x2) (hintWords 4 256 [0xe4]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0xaadcaadcaadcaadc
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n3_s0
  · exact n3_s1
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(0,[(1,1,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n3_QM : List Nat := [1,2,32,0x100,0x400,0x1000,0x4000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [1,2,0,3]
def n3_d4 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x7a64]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32]
def n4_QM : List Nat := [1,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d2 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)
def n5_T : Nat := 0xaea0aea0aea0aea
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n5_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3 : LevelN true n5_T 3 n5_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)
def n6_T : Nat := 0x88a088a088a088a0
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [32,0x80,0x800,0x8000]
def n6_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
def n7_T : Nat := 0x6a6a6a6a6a6a6a6a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,32,64]
def n7_QM : List Nat := [1,4,16,0x80]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d1 := [[DU,EG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1 : LevelN true n7_T 1 n7_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 1 = n7_d1.length := by decide +kernel
def n7_d2 := [[DU,EG,FF],[DU,EG],[AG,DU,FF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2 : LevelN true n7_T 2 n7_d2 :=
  levelStep_fast (nl := 1) (nx := n7_x1) (hintWords 2 512 [0]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 3 = n7_d2.length := by decide +kernel
def n7_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 3) (nx := n7_x2) (hintWords 8 170 [0x5458]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x2c2c2c2c2c2c2c2c
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,32]
def n8_QM : List Nat := [1,2,16,64,0x80]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := []
def n8_d1 := [[FF,FU],[FR,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1 : LevelN true n8_T 1 n8_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2 := [[FF,FY,GZ],[BF,FF,GZ],[DL,FF,GZ],[CI,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2 : LevelN true n8_T 2 n8_d2 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 512 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 256 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)
def n9_T : Nat := 0x1af01af01af01af0
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n9_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n9_B n2_B n2_L (by decide +kernel)
def n9_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n9_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0,1,2,4,3,5]
def n9_d3 := [[DU,FF,GZ,HT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
def n9_d4 := [[DL,DU,FF,GZ,IK],[DU,FF,GZ,HW,IK],[AB,DU,FF,GZ,IK],[CI,DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4 : LevelN true n9_T 4 n9_d4 :=
  levelStep_fast (nl := 1) (nx := n9_x3) (hintWords 8 170 [0x2aa2314d1]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 4 = n9_d4.length := by decide +kernel
def n9_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5 : LevelN true n9_T 5 n9_d5 :=
  levelStep_fast (nl := 4) (nx := n9_x4) (hintWords 16 128 [0x1111210000009876211111]) n9_cfg n9_l4 n9_len4 rfl (by decide +kernel)
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 :=
  lowSearch n9_B n9_l5 (by decide +kernel)
def n10_T : Nat := 0x8780878087808780
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n10_B n0_B n0_L (by decide +kernel)
def n10_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n10_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,1,2]
def n10_d4 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)
def n11_T : Nat := 0x98ba98ba98ba98ba
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x3333,3,[2,0,3],false) :=
  mkSlice (w := 0) n11_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n11_B n0_B n0_L (by decide +kernel)
def n11_Z : List SliceD := [(0x3333,3,[2,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n11_s0
  · exact n11_s1
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[]),(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,3,4,5,7,11,12,15],[0,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,16,32,0x80,0x800,0x1000,0x8000]
def n11_QM : List Nat := [1,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [3,2,0,1]
def n11_d4 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xffa4]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0x9898ba309898ba30
def n12_R : List Nat := [0,1,2,3,4]
def n12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaaaaaa,5,[1,3,2,4],false) :=
  mkSlice (w := 1) n12_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0x33333333,4,[2,3,0,4],false) :=
  mkSlice (w := 0) n12_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s2 : SliceProp true n12_R n12_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s3 : SliceProp true n12_R n12_T (0xf0f0f0f0,6,[4,3,1,0],true) :=
  mkSlice (w := 4) n12_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s4 : SliceProp true n12_R n12_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n12_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s5 : SliceProp true n12_R n12_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n12_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s6 : SliceProp true n12_R n12_T (0xff0000,4,[0,1,2],false) :=
  mkSlice (w := 16) n12_B n0_B n0_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaaaaaa,5,[1,3,2,4],false),(0x33333333,4,[2,3,0,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,6,[4,3,1,0],true),(0xff00ff,5,[0,4,1,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xff0000,4,[0,1,2],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n12_s0
  · exact n12_s1
  · exact n12_s2
  · exact n12_s3
  · exact n12_s4
  · exact n12_s5
  · exact n12_s6
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(5,[]),(6,[]),(4,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[4,5,9,11,12,13,15,19,20,23,27,28,31],[0,1,2,3,6,7,8,10,14,16,17,18,21,22,24,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [16,32,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x100000,0x800000,0x8000000,0x10000000,0x80000000]
def n12_QM : List Nat := [1,2,4,8,64,0x80,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,4,1,5,2,3,6]
def n12_d6 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l6 : LevelN true n12_T 6 n12_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x9a4929a6186bae4911691000000000201000]) n12_cfg (LevelN_nil true n12_T 5) rfl rfl (by decide +kernel)
def n12_x6 := toC16 n12_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len6 : 1 = n12_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 7 :=
  lowSearch n12_B n12_l6 (by decide +kernel)
def n13_T : Nat := 0xbebebebebebebebe
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,16,32,0x80]
def n13_QM : List Nat := [1,64]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 3 6 2 4 0x555 0xfff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[CE,HW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 1 = n13_d1.length := by decide +kernel
def n13_d2 := [[DU,FF,HW],[CE,DU,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 1) (nx := n13_x1) (hintWords 2 512 [0]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 256 [0xc6]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x9a9a9a9a9a9a9a9a
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16,0x80]
def n14_QM : List Nat := [1,4,32,64]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[BK,DU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 1 = n14_d1.length := by decide +kernel
def n14_d2 := [[DU,EG,GZ],[DU,FF,IG],[BK,DU,FF],[BK,DU,GZ],[BK,DU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 1) (nx := n14_x1) (hintWords 2 512 [0]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 5 = n14_d2.length := by decide +kernel
def n14_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 5) (nx := n14_x2) (hintWords 8 170 [0x4688]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x9ab89ab89ab89ab8
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n15_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n15_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n15_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n15_B n1_B n1_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,4,[3,1,0],true),(0xff,3,[0,2,1],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[3,4,5,7,9,11,12,15],[0,1,2,6,8,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,16,32,0x80,0x200,0x800,0x1000,0x8000]
def n15_QM : List Nat := [1,2,4,64,0x100,0x400,0x2000,0x4000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [1,2,0,3]
def n15_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x148a89553fc55aa]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 1 = n15_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 :=
  lowSearch n15_B n15_l5 (by decide +kernel)
def n16_T : Nat := 0x9998999899989998
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n16_B n0_B n0_L (by decide +kernel)
def n16_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,16,0x80,0x100,0x800,0x1000,0x8000]
def n16_QM : List Nat := [1,2,4,32,64,0x200,0x400,0x2000,0x4000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3,4]
def n16_d4 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0x8787878087878780
def n17_R : List Nat := [0,1,2,3,4]
def n17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n17_B n10_B n10_L (by decide +kernel)
def n17_Z : List SliceD := [(0xff00ff,5,[0,1,2,4],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[7,8,9,10,15,16,17,18,23,24,25,26,31],[0,1,2,3,4,5,6,11,12,13,14,19,20,21,22,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000,0x10000,0x20000,0x40000,0x800000,0x1000000,0x2000000,0x4000000,0x80000000]
def n17_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x80000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [1,0,2,3,4,5]
def n17_d5 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5 : LevelN true n17_T 5 n17_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x924d84b400]) n17_cfg (LevelN_nil true n17_T 4) rfl rfl (by decide +kernel)
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 1 = n17_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 :=
  lowSearch n17_B n17_l5 (by decide +kernel)
def n18_T : Nat := 0x2ce02ce02ce02ce
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n18_B n1_B n1_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,3,[3,2,1],true)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,64,0x80,0x200]
def n18_QM : List Nat := [1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0]
def n18_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)
def n19_T : Nat := 0x2fe02fe02fe02fe
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n19_B n4_B n4_L (by decide +kernel)
def n19_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n19_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0]
def n19_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)
def n20_T : Nat := 0x8ab88ab88ab88ab8
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n20_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n20_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s3 : SliceProp true n20_R n20_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n20_B n1_B n1_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
  · exact n20_s3
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[3,4,5,7,9,11,15],[0,1,2,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,16,32,0x80,0x200,0x800,0x8000]
def n20_QM : List Nat := [1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [1,0,2,3]
def n20_d4 := [[P,DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
def n20_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5 : LevelN true n20_T 5 n20_d5 :=
  levelStep_fast (nl := 1) (nx := n20_x4) (hintWords 8 170 [0x1022892890414da603249]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)
def n21_T : Nat := 0x98009800980098
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n21_B n0_B n0_L (by decide +kernel)
def n21_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[3,4,7],[0,1,2,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,16,0x80]
def n21_QM : List Nat := [1,2,4,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [2,0,1,3,4]
def n21_d4 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x124a3488]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)
def n22_T : Nat := 0x98ffba0098ffba
def n22_R : List Nat := [0,1,2,3,4]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x55555555,4,[2,3,1,4],false) :=
  mkSlice (w := 0) n22_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0x33333333,4,[2,0,3,4],false) :=
  mkSlice (w := 0) n22_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0xc0c0c0c,3,[0,3,4],false) :=
  mkSlice (w := 2) n22_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xf0f0f0f0,6,[4,3,1,0],true) :=
  mkSlice (w := 4) n22_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s4 : SliceProp true n22_R n22_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n22_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s5 : SliceProp true n22_R n22_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n22_B n21_B n21_L (by decide +kernel)
def n22_Z : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0x33333333,4,[2,0,3,4],false),(0xc0c0c0c,3,[0,3,4],false),(0xf0f0f0f0,6,[4,3,1,0],true),(0xff00ff,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
  · exact n22_s4
  · exact n22_s5
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(3,[]),(5,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,4,5,7,8,9,10,11,12,13,14,15,19,20,23],[0,2,6,16,17,18,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x800000]
def n22_QM : List Nat := [1,4,64,0x10000,0x20000,0x40000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 6 6 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [1,3,0,2,4,5]
def n22_d6 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l6 : LevelN true n22_T 6 n22_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x926bac964b69a6516a351aa28241223120418]) n22_cfg (LevelN_nil true n22_T 5) rfl rfl (by decide +kernel)
def n22_x6 := toC16 n22_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len6 : 1 = n22_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 7 :=
  lowSearch n22_B n22_l6 (by decide +kernel)
def n23_T : Nat := 0x88fa88fa88fa88fa
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n23_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := []
def n23_d3 := [[DU,FF,GZ,IK]]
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
def n24_T : Nat := 0xa8eca8eca8eca8ec
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := []
def n24_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)
def n25_T : Nat := 0x2e002e002e002e
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,32]
def n25_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := []
def n25_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3 : LevelN true n25_T 3 n25_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)
def n26_T : Nat := 0x898089808980898
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n26_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n26_B n0_B n0_L (by decide +kernel)
def n26_Z : List SliceD := [(0xf0f0,4,[3,0,1],true),(0xff,4,[0,1,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n26_s0
  · exact n26_s1
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[0]],[3,4,7,11],[0,1,2,5,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,16,0x80,0x800]
def n26_QM : List Nat := [1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1]
def n26_d3 := [[DA,FY,GZ,IK],[DU,EB,FF,IK],[DU,FF,GZ,IO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 3 = n26_d3.length := by decide +kernel
def n26_d4 := [[DA,DU,FF,GZ,IK],[DU,FF,FY,GZ,IK],[BF,DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 3) (nx := n26_x3) (hintWords 8 170 [0x4c52]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 3 = n26_d4.length := by decide +kernel
def n26_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5 : LevelN true n26_T 5 n26_d5 :=
  levelStep_fast (nl := 3) (nx := n26_x4) (hintWords 8 170 [0x1000000249000249f1a]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)
def n27_T : Nat := 0x8ff88ff88ff88ff8
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n27_B n13_B n13_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[3,4,5,6,7,8,9,10,11,15],[0,1,2,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def n27_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0]
def n27_d4 := [[DU,FF,GZ,IK]]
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
def n28_T : Nat := 0x98999800989998
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x55555555,4,[2,3,4,1],false) :=
  mkSlice (w := 0) n28_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x33333333,4,[2,3,4,0],false) :=
  mkSlice (w := 0) n28_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n28_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s3 : SliceProp true n28_R n28_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n28_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s4 : SliceProp true n28_R n28_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n28_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s5 : SliceProp true n28_R n28_T (0xf000f00,4,[4,0,1],true) :=
  mkSlice (w := 8) n28_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s6 : SliceProp true n28_R n28_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n28_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s7 : SliceProp true n28_R n28_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n28_B n21_B n21_L (by decide +kernel)
def n28_Z : List SliceD := [(0x55555555,4,[2,3,4,1],false),(0x33333333,4,[2,3,4,0],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true),(0xff,4,[0,1,2],false),(0xf000f00,4,[4,0,1],true),(0xffff,5,[0,1,2,3],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
  · exact n28_s3
  · exact n28_s4
  · exact n28_s5
  · exact n28_s6
  · exact n28_s7
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(7,[]),(2,[(1,0,1)]),(3,[]),(5,[]),(4,[]),(6,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,4,7,8,11,12,15,19,20,23],[0,1,2,5,6,9,10,13,14,16,17,18,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,16,0x80,0x100,0x800,0x1000,0x8000,0x80000,0x100000,0x800000]
def n28_QM : List Nat := [1,2,4,32,64,0x200,0x400,0x2000,0x4000,0x10000,0x20000,0x40000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 8 8 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [2,6,0,1,4,5,3,7]
def n28_d6 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6 : LevelN true n28_T 6 n28_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x492e924b6db6451c71b0c850430c2c120218]) n28_cfg (LevelN_nil true n28_T 5) rfl rfl (by decide +kernel)
def n28_x6 := toC16 n28_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len6 : 1 = n28_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 :=
  lowSearch n28_B n28_l6 (by decide +kernel)
def n29_T : Nat := 0x2ea02ea02ea02ea
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,32,64,0x80,0x200]
def n29_QM : List Nat := [1,4,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := []
def n29_d4 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x2eee2eee2eee2eee
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n30_B n4_B n4_L (by decide +kernel)
def n30_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n30_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0]
def n30_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)
def n31_T : Nat := 0x2efeee002efeee
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n31_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n31_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n31_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s4 : SliceProp true n31_R n31_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n31_B n25_B n25_L (by decide +kernel)
def n31_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
  · exact n31_s4
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21],[0,4,8,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n31_QM : List Nat := [1,16,0x100,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 5 5 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [1,2,0,4,3]
def n31_d3 := [[FY,GJ,IK,JH],[FY,GZ,IK,IW],[EK,FY,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 3 = n31_d3.length := by decide +kernel
def n31_d4 := [[BK,FY,GZ,IK,JH],[FY,GZ,IK,IZ,JH],[BS,FY,GZ,IK,JH],[DU,FF,GJ,IK,JH],[DU,FF,GZ,IK,IW],[DU,EK,FF,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 3) (nx := n31_x3) (hintWords 8 170 [0x3ebf5]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 6 = n31_d4.length := by decide +kernel
def n31_d5 := [[FF,FY,GZ,IK,JH],[BK,DU,FF,GZ,IK,JH],[DU,FF,GZ,IK,IZ,JH],[BS,DU,FF,GZ,IK,JH],[P,DU,FF,GZ,IK,JH],[DU,FF,GK,GZ,IK,JH],[R,DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 6) (nx := n31_x4) (hintWords 16 128 [0x7a249286570065010]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 7 = n31_d5.length := by decide +kernel
def n31_d6 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6 : LevelN true n31_T 6 n31_d6 :=
  levelStep_fast (nl := 7) (nx := n31_x5) (hintWords 16 128 [0xb343242a2923844030736220144131131221011510]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 1 = n31_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 :=
  lowSearch n31_B n31_l6 (by decide +kernel)
def n32_T : Nat := 0x6e6e6e6e6e6e6e6e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,32,64]
def n32_QM : List Nat := [1,16,0x80]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 7 5 3 8 0x1249 0x7fff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := []
def n32_d1 := [[DP,FF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1 : LevelN true n32_T 1 n32_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 1 = n32_d1.length := by decide +kernel
def n32_d2 := [[DL,DU,FF],[AB,DU,FF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2 : LevelN true n32_T 2 n32_d2 :=
  levelStep_fast (nl := 1) (nx := n32_x1) (hintWords 2 512 [1]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 2 = n32_d2.length := by decide +kernel
def n32_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 2) (nx := n32_x2) (hintWords 4 256 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)
def n33_T : Nat := 0x2ac82ac82ac82ac8
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n33_B n8_B n8_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000]
def n33_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [1,0,2,3]
def n33_d3 := [[BH,EG,FF,IK],[N,DU,EG,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 2 = n33_d3.length := by decide +kernel
def n33_d4 := [[DU,EG,FF,IK],[DU,EP,FF,GZ,IK],[N,DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 2) (nx := n33_x3) (hintWords 8 170 [0x5a020e3]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 3 = n33_d4.length := by decide +kernel
def n33_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5 : LevelN true n33_T 5 n33_d5 :=
  levelStep_fast (nl := 3) (nx := n33_x4) (hintWords 8 170 [0x12486142422249249201]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)
def n34_T : Nat := 0x28a028a028a028a
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,8,0x80,0x200]
def n34_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)
def n35_T : Nat := 0xacccacccacccaccc
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n35_B n1_B n1_L (by decide +kernel)
def n35_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n35_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0]
def n35_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)
def n36_T : Nat := 0x83cc83cc83cc83cc
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n36_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n36_B n32_B n32_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xff00,4,[1,2,0],true)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[2,3,6,7,8,9,15],[0,1,4,5,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x8000]
def n36_QM : List Nat := [1,2,16,32,0x400,0x800,0x1000,0x2000,0x4000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,1,2,4,3,5]
def n36_d3 := [[DU,FF,FO,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
def n36_d4 := [[DU,EG,FF,GZ,IK],[DU,FF,GZ,IG,IK],[AG,DU,FF,GZ,IK],[BK,DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 1) (nx := n36_x3) (hintWords 8 170 [0xb814522d1]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 4 = n36_d4.length := by decide +kernel
def n36_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 4) (nx := n36_x4) (hintWords 16 128 [0x9876000000211111211111]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)
def n37_T : Nat := 0x2ec0ee002ec0ee
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,1,9),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n37_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xaaaaaaaa,4,[4,3,1,2],true) :=
  mkSlice (w := 1) n37_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0x44444444,3,[4,3,2],true) :=
  mkSlice (w := 2) n37_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n37_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xffff,4,[1,2,0,3],false) :=
  mkSlice (w := 0) n37_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s5 : SliceProp true n37_R n37_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n37_B n25_B n25_L (by decide +kernel)
def n37_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[4,3,1,2],true),(0x44444444,3,[4,3,2],true),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff,4,[1,2,0,3],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
  · exact n37_s5
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,2,3,5,6,7,14,15,17,18,19,21],[0,4,8,9,10,11,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4,8,32,64,0x80,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n37_QM : List Nat := [1,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 6 6 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [3,0,1,2,4,5]
def n37_d5 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5 : LevelN true n37_T 5 n37_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1bb1a208]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)
def n38_T : Nat := 0x1818181818181818
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,16]
def n38_QM : List Nat := [1,2,4,32,64,0x80]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 63 2 6 64 65 0xfff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d2 := [[DA,FY,GZ],[DU,FF,HJ],[DU,EB,FF],[DU,FW,GZ],[BH,FF,GZ],[DQ,FF,GZ],[BN,DU,GZ],[AB,CI,FF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2 : LevelN true n38_T 2 n38_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 1) rfl rfl (by decide +kernel)
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 8 = n38_d2.length := by decide +kernel
def n38_d3 := [[DA,DU,FF,GZ],[DU,FF,FY,GZ],[BF,DU,FF,GZ],[DL,DU,FF,GZ],[DU,FF,GZ,HW],[AB,DU,FF,GZ],[BK,DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 8) (nx := n38_x2) (hintWords 16 128 [0xf76dc3a100]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 7 = n38_d3.length := by decide +kernel
def n38_d4 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 7) (nx := n38_x3) (hintWords 16 128 [0x6cbad5439210]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)
def n39_T : Nat := 0xbcbcbcbcbcbcbcbc
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,16,32,0x80]
def n39_QM : List Nat := [1,2,64]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 7 5 3 8 0x1249 0x7fff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := []
def n39_d1 := [[CH,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1 : LevelN true n39_T 1 n39_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 1 = n39_d1.length := by decide +kernel
def n39_d2 := [[DA,FF,GZ],[CE,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2 : LevelN true n39_T 2 n39_d2 :=
  levelStep_fast (nl := 1) (nx := n39_x1) (hintWords 2 512 [1]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 2 = n39_d2.length := by decide +kernel
def n39_d3 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 2) (nx := n39_x2) (hintWords 4 256 [0xe4]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)
def n40_T : Nat := 0xaaecaaecaaecaaec
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n40_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := []
def n40_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3 : LevelN true n40_T 3 n40_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)
def n41_T : Nat := 0xafe0afe0afe0afe
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800]
def n41_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := []
def n41_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)
def n42_T : Nat := 0x18ba18ba18ba18ba
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x3333,3,[2,0,3],false) :=
  mkSlice (w := 0) n42_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n42_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n42_B n38_B n38_L (by decide +kernel)
def n42_Z : List SliceD := [(0x3333,3,[2,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,5,[0,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(0,0,2)]),(1,[]),(2,[(3,0,2)]),(2,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,3,4,5,7,11,12],[0,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,16,32,0x80,0x800,0x1000]
def n42_QM : List Nat := [1,4,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 8 8 511 7 9 512 0x40201008040201 0x7fffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,1,5,2,3,4,6,7]
def n42_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x28a01079a40000d6c2d1]) n42_cfg (LevelN_nil true n42_T 4) rfl rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)
def n43_T : Nat := 0x8af08af08af08af0
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n43_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n43_B n1_B n1_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x8000]
def n43_QM : List Nat := [1,2,4,8,0x100,0x400,0x1000,0x2000,0x4000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1,2,3]
def n43_d4 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x7604]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)
def n44_T : Nat := 0xefe0efe0efe0efe
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n4_B n4_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n44_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0]
def n44_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)
def n45_T : Nat := 0x3c2cfce03c2cfce
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaaaaaa,5,[4,3,2,1],true) :=
  mkSlice (w := 1) n45_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xf0f0f0f,4,[0,3,1,4],false) :=
  mkSlice (w := 0) n45_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xff00ff,5,[1,2,0,4],false) :=
  mkSlice (w := 0) n45_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0x55005500,3,[4,2,1],true) :=
  mkSlice (w := 8) n45_B n1_B n1_L (by decide +kernel)
def n45_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[4,3,2,1],true),(0xf0f0f0f,4,[0,3,1,4],false),(0xff00ff,5,[1,2,0,4],false),(0x55005500,3,[4,2,1],true)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(1,[]),(0,[]),(3,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(1,1,3)]),(0,[(3,1,3)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,6,7,8,9,10,11,14,15,17,22,23,24,25],[0,4,5,12,13,16,18,19,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,64,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x400000,0x800000,0x1000000,0x2000000]
def n45_QM : List Nat := [1,16,32,0x1000,0x2000,0x10000,0x40000,0x80000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 13 13 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,2,4,3,7,9,5,6,8,10,11,12]
def n45_d6 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6 : LevelN true n45_T 6 n45_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x404c1b14101a99877400416512020040400130221230220]) n45_cfg (LevelN_nil true n45_T 5) rfl rfl (by decide +kernel)
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)
def n46_T : Nat := 0x7e7e7e7e7e7e7e7e
def n46_R : List Nat := [0,1,2]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,4,8,16,32,64]
def n46_QM : List Nat := [1,0x80]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 3 6 2 4 0x555 0xfff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := []
def n46_d2 := [[DA,FY,GZ],[DU,FF,HJ],[DI,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l2 : LevelN true n46_T 2 n46_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n46_cfg (LevelN_nil true n46_T 1) rfl rfl (by decide +kernel)
def n46_x2 := toC16 n46_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len2 : 3 = n46_d2.length := by decide +kernel
def n46_d3 := [[DA,DU,FF,GZ],[DU,FF,FY,GZ],[AB,DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3 : LevelN true n46_T 3 n46_d3 :=
  levelStep_fast (nl := 3) (nx := n46_x2) (hintWords 16 128 [0xb400]) n46_cfg n46_l2 n46_len2 rfl (by decide +kernel)
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 3 = n46_d3.length := by decide +kernel
def n46_d4 := [[DU,FF,GZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4 : LevelN true n46_T 4 n46_d4 :=
  levelStep_fast (nl := 3) (nx := n46_x3) (hintWords 32 102 [0x8a1497088359420]) n46_cfg n46_l3 n46_len3 rfl (by decide +kernel)
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)
def n47_T : Nat := 0x2aec2aec2aec2aec
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n47_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n47_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n47_B n4_B n4_L (by decide +kernel)
def n47_Z : List SliceD := [(0xaaaa,5,[1,2,3],false),(0xf0f,3,[0,1,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000]
def n47_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 7 7 255 8 8 256 0x101010101010101 0xffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [2,0,1,3,4,5,6]
def n47_d5 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5 : LevelN true n47_T 5 n47_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x82358c1212482250492]) n47_cfg (LevelN_nil true n47_T 4) rfl rfl (by decide +kernel)
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)
def n48_T : Nat := 0xaafcaafcaafcaafc
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n1_B n1_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n48_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0]
def n48_d3 := [[DU,FF,GZ,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3 : LevelN true n48_T 3 n48_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)
def n49_T : Nat := 0xaaafefc0aaafefc
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n49_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n49_B n41_B n41_L (by decide +kernel)
def n49_Z : List SliceD := [(0x33333333,6,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(1,1,3)]),(0,[(3,1,3)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13,14,15,17,19,21,23,25,27],[0,1,8,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000]
def n49_QM : List Nat := [1,2,0x100,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 14 14 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [3,0,1,2,4,5,6,7,8,9,10,11,12,13]
def n49_d6 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6 : LevelN true n49_T 6 n49_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x1010d2c201103333330110233332ba9807116025423333]) n49_cfg (LevelN_nil true n49_T 5) rfl rfl (by decide +kernel)
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)
def n50_T : Nat := 0x87f087f087f087f0
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n50_B n7_B n7_L (by decide +kernel)
def n50_Z : List SliceD := [(0xff00,4,[2,0,1],true)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[4,5,6,7,8,9,10,15],[0,1,2,3,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x8000]
def n50_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [3,0,1,2]
def n50_d4 := [[DU,FF,GZ,IK]]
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
def n51_T : Nat := 0xaaaf4540aaaf454
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,5,13),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x22222222,4,[4,2,3],false) :=
  mkSlice (w := 1) n51_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xcccccccc,5,[2,3,4,0],true) :=
  mkSlice (w := 2) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf000f,4,[0,4,1],false) :=
  mkSlice (w := 0) n51_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n51_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xffff,4,[2,3,1,0],false) :=
  mkSlice (w := 0) n51_B n23_B n23_L (by decide +kernel)
def n51_Z : List SliceD := [(0x22222222,4,[4,2,3],false),(0xcccccccc,5,[2,3,4,0],true),(0xf000f,4,[0,4,1],false),(0xff00ff,5,[0,4,1,2],false),(0xffff,4,[2,3,1,0],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(1,[]),(0,[]),(2,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,4,6,10,12,13,14,15,17,19,21,23,25,27],[0,1,3,5,7,8,9,11,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,16,64,0x400,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000]
def n51_QM : List Nat := [1,2,8,32,0x80,0x100,0x200,0x800,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 5 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [0,4,2,1,3]
def n51_d6 := [[DU,FF,GZ,IK,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6 : LevelN true n51_T 6 n51_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x804c8440002d24400249242d90c002491a492]) n51_cfg (LevelN_nil true n51_T 5) rfl rfl (by decide +kernel)
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 1 = n51_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 7 :=
  lowSearch n51_B n51_l6 (by decide +kernel)
def n52_T : Nat := 0x7c0f7c0e087f082a
def n52_R : List Nat := [0,1,2,3,4,5]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9),(4,0,16),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555555555555555,7,[5,3,4,1,2],false) :=
  mkSlice (w := 0) n52_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaa0000aaaa,6,[2,1,3,5],true) :=
  mkSlice (w := 1) n52_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0x3333333333333333,6,[2,5,3,0,4],false) :=
  mkSlice (w := 0) n52_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xcccccccccccccccc,7,[5,3,4,0,2],false) :=
  mkSlice (w := 2) n52_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s4 : SliceProp true n52_R n52_T (0xf0f0f0f0f0f0f0f0,7,[3,5,4,0,1],false) :=
  mkSlice (w := 4) n52_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s5 : SliceProp true n52_R n52_T (0xff00ff00ff00ff,7,[4,0,1,5,2],false) :=
  mkSlice (w := 0) n52_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s6 : SliceProp true n52_R n52_T (0xff000000ff00,6,[5,1,0,2],false) :=
  mkSlice (w := 8) n52_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s7 : SliceProp true n52_R n52_T (0xffffffff,6,[4,0,1,3,2],false) :=
  mkSlice (w := 0) n52_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s8 : SliceProp true n52_R n52_T (0x1111111111111111,5,[2,5,3,4],false) :=
  mkSlice (w := 0) n52_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s9 : SliceProp true n52_R n52_T (0x222200002222,4,[3,2,5],true) :=
  mkSlice (w := 1) n52_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s10 : SliceProp true n52_R n52_T (0x4444444444444444,5,[5,3,4,2],false) :=
  mkSlice (w := 2) n52_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s11 : SliceProp true n52_R n52_T (0x1010101010101010,4,[3,5,4],false) :=
  mkSlice (w := 4) n52_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s12 : SliceProp true n52_R n52_T (0xa0a00000a0a0,4,[1,3,5],true) :=
  mkSlice (w := 5) n52_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s13 : SliceProp true n52_R n52_T (0x55005500550055,4,[4,1,5,2],false) :=
  mkSlice (w := 0) n52_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s14 : SliceProp true n52_R n52_T (0xaa000000aa00,4,[5,1,2],false) :=
  mkSlice (w := 9) n52_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s15 : SliceProp true n52_R n52_T (0x555500005555,4,[5,3,1,2],false) :=
  mkSlice (w := 0) n52_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s16 : SliceProp true n52_R n52_T (0x5555000055550000,6,[2,1,3,5],true) :=
  mkSlice (w := 16) n52_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s17 : SliceProp true n52_R n52_T (0xaaaa0000aaaa0000,6,[2,1,3,5],true) :=
  mkSlice (w := 17) n52_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s18 : SliceProp true n52_R n52_T (0xaaaa,3,[2,3,1],true) :=
  mkSlice (w := 1) n52_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s19 : SliceProp true n52_R n52_T (0x5555555500000000,5,[3,1,4,2],false) :=
  mkSlice (w := 32) n52_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s20 : SliceProp true n52_R n52_T (0xaaaa00000000,4,[2,1,3],true) :=
  mkSlice (w := 33) n52_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s21 : SliceProp true n52_R n52_T (0x3030303030303030,5,[3,5,0,4],false) :=
  mkSlice (w := 4) n52_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s22 : SliceProp true n52_R n52_T (0xc0c0c0c0c0c0c0c0,5,[3,5,4,0],false) :=
  mkSlice (w := 6) n52_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s23 : SliceProp true n52_R n52_T (0xcc00cc00cc00cc,4,[4,0,5,2],false) :=
  mkSlice (w := 2) n52_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s24 : SliceProp true n52_R n52_T (0xcc000000cc00,3,[5,0,2],false) :=
  mkSlice (w := 10) n52_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s25 : SliceProp true n52_R n52_T (0x333300003333,5,[2,5,3,0],false) :=
  mkSlice (w := 0) n52_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s26 : SliceProp true n52_R n52_T (0x1111000011110000,4,[3,2,5],true) :=
  mkSlice (w := 16) n52_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s27 : SliceProp true n52_R n52_T (0xcccc0000cccc0000,6,[2,0,3,5],true) :=
  mkSlice (w := 18) n52_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s28 : SliceProp true n52_R n52_T (0xcccccccc33333333,7,[4,1,3,0,2],false) :=
  mkEqSlice (src := 1) (dst := 5) n52_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s29 : SliceProp true n52_R n52_T (0xcccccccc,4,[4,0,3,2],false) :=
  mkSlice (w := 2) n52_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s30 : SliceProp true n52_R n52_T (0x3333333300000000,5,[2,3,0,4],false) :=
  mkSlice (w := 32) n52_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s31 : SliceProp true n52_R n52_T (0xf00ff00ff00ff00f,7,[5,4,0,1,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n52_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s32 : SliceProp true n52_R n52_T (0xf000f000f000f0,4,[4,0,1,5],false) :=
  mkSlice (w := 4) n52_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s33 : SliceProp true n52_R n52_T (0xf0f00000f0f,4,[1,0,5,3],false) :=
  mkSlice (w := 0) n52_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s34 : SliceProp true n52_R n52_T (0xf0f00000f0f0,6,[3,5,0,1],false) :=
  mkSlice (w := 4) n52_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s35 : SliceProp true n52_R n52_T (0xf0f00000f0f00000,5,[0,1,3,5],true) :=
  mkSlice (w := 20) n52_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s36 : SliceProp true n52_R n52_T (0xf0f0f0f00f0f0f0f,7,[3,4,0,1,2],false) :=
  mkEqSlice (src := 2) (dst := 5) n52_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s37 : SliceProp true n52_R n52_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n52_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s38 : SliceProp true n52_R n52_T (0xf0f0f0f0,4,[4,0,1,3],false) :=
  mkSlice (w := 4) n52_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s39 : SliceProp true n52_R n52_T (0xff000000ff,5,[0,1,5,2],false) :=
  mkSlice (w := 0) n52_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s40 : SliceProp true n52_R n52_T (0xff000000ff000000,6,[5,1,0,2],false) :=
  mkSlice (w := 24) n52_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s41 : SliceProp true n52_R n52_T (0xff00ff,4,[4,0,1,2],false) :=
  mkSlice (w := 0) n52_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s42 : SliceProp true n52_R n52_T (0xff0000000000,4,[1,2,0],false) :=
  mkSlice (w := 40) n52_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s43 : SliceProp true n52_R n52_T (0xffff,4,[0,1,3,2],false) :=
  mkSlice (w := 0) n52_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s44 : SliceProp true n52_R n52_T (0xffff0000,4,[2,3,0,1],true) :=
  mkSlice (w := 16) n52_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s45 : SliceProp true n52_R n52_T (0xffff000000000000,6,[0,2,1,3],true) :=
  mkSlice (w := 48) n52_B n36_B n36_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555555555555555,7,[5,3,4,1,2],false),(0xaaaa0000aaaa,6,[2,1,3,5],true),(0x3333333333333333,6,[2,5,3,0,4],false),(0xcccccccccccccccc,7,[5,3,4,0,2],false),(0xf0f0f0f0f0f0f0f0,7,[3,5,4,0,1],false),(0xff00ff00ff00ff,7,[4,0,1,5,2],false),(0xff000000ff00,6,[5,1,0,2],false),(0xffffffff,6,[4,0,1,3,2],false),(0x1111111111111111,5,[2,5,3,4],false),(0x222200002222,4,[3,2,5],true),(0x4444444444444444,5,[5,3,4,2],false),(0x1010101010101010,4,[3,5,4],false),(0xa0a00000a0a0,4,[1,3,5],true),(0x55005500550055,4,[4,1,5,2],false),(0xaa000000aa00,4,[5,1,2],false),(0x555500005555,4,[5,3,1,2],false),(0x5555000055550000,6,[2,1,3,5],true),(0xaaaa0000aaaa0000,6,[2,1,3,5],true),(0xaaaa,3,[2,3,1],true),(0x5555555500000000,5,[3,1,4,2],false),(0xaaaa00000000,4,[2,1,3],true),(0x3030303030303030,5,[3,5,0,4],false),(0xc0c0c0c0c0c0c0c0,5,[3,5,4,0],false),(0xcc00cc00cc00cc,4,[4,0,5,2],false),(0xcc000000cc00,3,[5,0,2],false),(0x333300003333,5,[2,5,3,0],false),(0x1111000011110000,4,[3,2,5],true),(0xcccc0000cccc0000,6,[2,0,3,5],true),(0xcccccccc33333333,7,[4,1,3,0,2],false),(0xcccccccc,4,[4,0,3,2],false),(0x3333333300000000,5,[2,3,0,4],false),(0xf00ff00ff00ff00f,7,[5,4,0,1,2],false),(0xf000f000f000f0,4,[4,0,1,5],false),(0xf0f00000f0f,4,[1,0,5,3],false),(0xf0f00000f0f0,6,[3,5,0,1],false),(0xf0f00000f0f00000,5,[0,1,3,5],true),(0xf0f0f0f00f0f0f0f,7,[3,4,0,1,2],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0,4,[4,0,1,3],false),(0xff000000ff,5,[0,1,5,2],false),(0xff000000ff000000,6,[5,1,0,2],false),(0xff00ff,4,[4,0,1,2],false),(0xff0000000000,4,[1,2,0],false),(0xffff,4,[0,1,3,2],false),(0xffff0000,4,[2,3,0,1],true),(0xffff000000000000,6,[0,2,1,3],true)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact n52_s35
  · exact n52_s36
  · exact n52_s37
  · exact n52_s38
  · exact n52_s39
  · exact n52_s40
  · exact n52_s41
  · exact n52_s42
  · exact n52_s43
  · exact n52_s44
  · exact n52_s45
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(15,[]),(23,[]),(18,[]),(32,[]),(33,[]),(10,[]),(29,[]),(44,[]),(42,[]),(25,[]),(41,[]),(43,[]),(2,[]),(22,[]),(4,[]),(39,[]),(14,[]),(0,[]),(19,[]),(31,[]),(16,[]),(34,[]),(3,[]),(1,[]),(5,[]),(4,[(1,2,3)]),(11,[]),(8,[]),(5,[(1,0,1)]),(35,[]),(45,[]),(6,[]),(4,[(2,2,3)]),(26,[]),(37,[]),(30,[]),(38,[]),(21,[]),(7,[]),(12,[]),(4,[(1,0,2)]),(3,[(1,1,2)]),(4,[(3,0,2)]),(9,[]),(0,[(3,1,2)]),(3,[(3,1,2)]),(11,[(3,0,2)]),(2,[(3,2,4),(1,3,5)]),(24,[]),(19,[(3,0,2)]),(21,[(1,0,3)]),(2,[(3,2,4)]),(10,[(0,0,3)]),(2,[(0,0,1)]),(13,[]),(16,[(0,0,3)]),(22,[(1,0,3)]),(40,[]),(28,[]),(22,[(1,1,3)]),(10,[(3,1,2)]),(21,[(3,0,3),(1,2,4)]),(14,[(1,0,1)]),(21,[(3,0,3)]),(14,[(2,0,1)]),(2,[(1,2,3)]),(21,[(1,0,2)]),(25,[(1,2,3)]),(44,[(0,2,3)]),(16,[(3,1,3)]),(30,[(1,1,2)]),(42,[(0,0,2)]),(2,[(1,3,4)]),(21,[(1,2,3)]),(27,[]),(30,[(1,2,3)]),(35,[(0,0,1)]),(22,[(1,2,3)]),(19,[(2,1,3)]),(6,[(0,1,2),(2,1,3)]),(2,[(1,3,4),(3,2,5)]),(2,[(1,2,3),(1,4,5)]),(30,[(1,2,3),(3,1,4)]),(21,[(1,2,3),(3,0,4)]),(19,[(3,0,2),(1,1,4)]),(16,[(0,0,2)]),(27,[(0,0,2)]),(40,[(0,1,2)]),(2,[(0,0,1),(1,3,4)]),(27,[(0,0,3)]),(19,[(1,2,3)]),(21,[(1,2,3),(3,1,4)]),(30,[(1,2,3),(3,0,4)]),(6,[(0,1,2)]),(19,[(1,0,2)]),(27,[(0,2,3)]),(16,[(0,2,3)]),(19,[(1,1,3)]),(16,[(1,0,1),(0,3,4)]),(27,[(1,2,3)]),(27,[(2,2,3)]),(16,[(1,0,1)]),(27,[(3,2,3),(1,1,4)]),(27,[(3,2,3)]),(27,[(2,0,2)]),(10,[(1,1,2)]),(16,[(0,0,3),(1,1,4)]),(21,[(1,1,2)]),(30,[(1,0,2)]),(25,[(0,0,1)]),(45,[(2,1,3)]),(5,[(3,3,4)]),(45,[(0,1,3)]),(26,[(0,1,2)]),(20,[]),(17,[(0,0,3)]),(17,[]),(8,[(0,0,1)]),(9,[(0,1,2)]),(35,[(2,0,1)]),(8,[(3,2,3)]),(22,[(3,0,2)]),(2,[(3,2,3)]),(21,[(3,0,2)]),(42,[(2,0,2)]),(5,[(3,1,2),(1,0,1)]),(21,[(1,0,2),(1,3,4)]),(5,[(3,1,2)]),(10,[(3,1,3)]),(19,[(2,2,3)]),(10,[(2,0,3)]),(8,[(3,0,1)]),(16,[(3,0,3)]),(4,[(3,0,2),(1,3,5)]),(5,[(3,1,4),(2,2,5)]),(5,[(3,1,4)]),(17,[(3,1,3)]),(4,[(1,0,3)]),(45,[(0,1,2)]),(4,[(3,0,2),(3,3,5)]),(4,[(3,0,3)]),(22,[(2,0,3)]),(6,[(0,1,3)]),(8,[(1,2,3)]),(4,[(1,2,3),(3,0,5)]),(40,[(0,1,3)]),(45,[(1,1,2)]),(6,[(2,1,3)]),(40,[(2,1,3)]),(10,[(3,0,2)]),(19,[(3,1,2)]),(31,[(1,1,2)]),(40,[(0,0,3)]),(45,[(3,1,3)]),(11,[(3,1,2)]),(4,[(1,2,3),(3,1,5)]),(14,[(0,0,2)]),(11,[(1,0,2)]),(4,[(2,2,3),(1,0,5)]),(2,[(3,3,4)]),(22,[(2,2,3)]),(2,[(3,3,4),(0,0,1)]),(30,[(3,2,3)]),(21,[(3,2,3)]),(11,[(1,1,2)]),(34,[(0,0,1)]),(34,[(2,0,1)]),(17,[(2,0,1)]),(4,[(1,1,3)]),(17,[(3,1,2)]),(5,[(1,1,3),(0,2,5)]),(5,[(1,1,3)]),(17,[(0,0,3),(1,1,4)]),(5,[(1,1,3),(0,4,5)]),(4,[(3,1,3)]),(16,[(2,0,3)]),(14,[(3,0,2)]),(22,[(2,1,3)]),(17,[(1,1,3),(0,0,4)]),(17,[(1,1,3)]),(2,[(2,0,1)]),(17,[(3,1,3),(2,0,4)]),(9,[(2,1,2)]),(17,[(2,0,3)]),(30,[(1,1,3)]),(2,[(1,2,4)]),(22,[(1,0,2)]),(5,[(0,2,4)]),(22,[(1,0,2),(3,1,4)]),(30,[(1,0,3)]),(30,[(3,0,3)]),(2,[(0,0,1),(1,2,4)]),(30,[(3,1,3)]),(2,[(3,2,4),(0,0,1)]),(2,[(3,0,1)]),(25,[(3,0,1)]),(4,[(1,0,1)]),(34,[(3,0,1)]),(45,[(2,1,2)]),(16,[(2,2,3)]),(27,[(2,0,3)]),(45,[(3,2,3)]),(20,[(3,1,2)]),(10,[(1,0,2)]),(3,[(1,0,2)]),(8,[(0,0,1),(1,2,3)]),(25,[(2,0,1)]),(8,[(2,0,1)]),(5,[(2,2,3)]),(29,[(2,0,2)]),(30,[(3,1,3),(1,2,4)]),(34,[(2,1,3)]),(22,[(1,1,2)]),(4,[(1,1,2)]),(45,[(1,1,3)]),(4,[(3,1,2)]),(21,[(1,1,3)]),(4,[(3,1,2),(1,3,5)]),(4,[(1,0,2),(3,3,5)]),(4,[(1,0,2),(3,1,5)]),(4,[(3,0,2),(1,1,5)]),(36,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[1,3,5,11,16,17,18,19,20,21,22,27,33,34,35,42,43,44,45,46,48,49,50,51,58,59,60,61,62],[0,2,4,6,7,8,9,10,12,13,14,15,23,24,25,26,28,29,30,31,32,36,37,38,39,40,41,47,52,53,54,55,56,57,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,8,32,0x800,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x8000000,0x200000000,0x400000000,0x800000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def n52_QM : List Nat := [1,4,16,64,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x800000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x8000000000000000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 222 222 34359738367 29 35 34359738368 0x100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [5,4,6,8,18,1,12,2,9,34,48,10,0,13,27,16,3,7,37,15,11,36,21,14,26,35,54,20,29,33,17]
def n52_d4 := [[U,DK,FF,GZ,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4 : LevelN true n52_T 4 n52_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
def n52_d5 := [[DA,FL,GZ,IK,KE],[DK,FF,GZ,IK,JU,KE],[U,BC,DA,FF,GZ,KE],[DA,FF,GZ,HH,IK,KE],[DZ,FF,GZ,HR,IK,KE],[DX,FF,GZ,HR,IK,KE],[DU,FF,GZ,HS,IK,KE],[DA,DZ,GZ,ID,IK,KE],[CE,FF,GZ,HH,IK,KE],[DU,FF,GB,GZ,HH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5 : LevelN true n52_T 5 n52_d5 :=
  levelStep_fast (nl := 1) (nx := n52_x4) (hintWords 256 64 [0x707024400040030dede44444454535353505050505050]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 10 = n52_d5.length := by decide +kernel
def n52_d6_0 := [[CV,DX,FF,GZ,IK,KE],[DX,FF,GZ,IK,KH],[U,AG,DA,GZ,IK,KE],[U,DA,EX,GZ,IK,KE],[BB,DA,FF,GZ,IK,KE],[BC,DA,FF,GZ,IK,JU,KE],[U,DA,FF,GB,GZ,KE],[AT,DA,FF,GR,GZ,IK,KE],[AT,DA,FF,GZ,IK,KE],[U,DA,FF,GR,GZ,IK,KE],[U,DA,FF,GZ,IJ,KE],[Q,DA,FF,GZ,IK,JU,KE],[V,DA,FF,GZ,IK,KE],[DA,DU,GZ,IA,IK,JD,JH],[Z,DA,DU,GZ,IA,IK,JH],[DH,DU,GZ,IG,IK,JH,KE],[BW,DU,GZ,HQ,IK,JH,KE],[BW,DA,DX,GZ,IK,KE],[DK,DU,FF,GZ,IK,JH,KE],[AR,DU,FF,GZ,HR,IK,KE],[AA,DU,FF,GZ,HR,IK,KE],[R,DU,FF,GZ,HR,IK,KE],[DA,GZ,HV,ID,IK,JH,KE],[AR,DA,DU,GZ,ID,IK,KE],[DA,DZ,FF,GR,GZ,IK,KE],[DG,DU,FF,GR,GZ,IK,KE],[DA,DX,FF,GR,GZ,IK,KE],[DA,DU,FF,GZ,HG,IK,KE],[BG,DU,FF,GR,GZ,IK,KE],[BF,DU,FF,GZ,HG,IK,KE],[BB,CE,FF,GZ,IK,KE],[U,CE,FF,GB,GZ,KE],[AT,CE,FF,GZ,IK,KE],[U,CE,FF,GR,GZ,IK,KE],[U,CE,FF,GZ,IJ,KE],[Q,CE,FF,GZ,IK,JU,KE],[V,CE,FF,GZ,IK,KE],[DL,DU,FF,GR,IK,IM,KE],[DL,DX,FF,GR,IK,KE],[U,CD,DU,FF,GZ,IK,KE],[AT,DU,EG,FF,GR,IK,KE],[U,DU,EG,FF,GR,IK,KE],[U,DU,EG,FF,GZ,IJ,KE],[V,DU,EG,FF,GZ,IK,KE],[U,DU,FF,GZ,HL,IK,KE],[AG,AT,DU,FF,GR,IK,KE],[U,AG,DU,FF,GR,IK,KE],[U,AG,DU,FF,GZ,IJ,KE],[V,AG,DU,FF,GZ,IK,KE],[DU,FF,FL,GZ,IK,KE],[BB,DU,FF,GF,GZ,IK,KE],[BB,DU,FF,GR,GZ,IK,KE],[U,BC,DU,FF,GZ,KE],[AT,DU,FF,GB,GZ,IK,KE],[U,DU,FF,GB,GR,GZ,KE],[DU,FF,GR,GZ,HE,IK,KE],[AM,AT,DU,FF,GZ,IK,KE],[DU,FF,GR,GZ,HH,IK,KE],[DU,FF,GZ,HH,IK,KE],[DU,EI,FF,GZ,IK,IR,KE],[AN,DU,FF,GR,GZ,IK,KE],[CM,DU,FF,GZ,HK,IK,KE],[DU,FF,GZ,HO,ID,IK,KE],[AM,DU,FF,GZ,HO,IK,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_0 : LevelN true n52_T 6 n52_d6_0 :=
  levelStep_fast (nl := 10) (nx := n52_x5) (hintWords 256 64 [0x4f08313136083d3131080836083d36083c2f3c092f3c2f3c2f3c2f3c2f08003100360008003e003d002f003c00042f04040000043104300000092f0404040000,0x56535353000000005300003000004444315353533030505350505050505044445050de504750505252535253535050505050505250505030305050514c505050,0x313102025e475247313130365352503000e144445b5b00000000020000300000445c5b595ae0363030565353533636363636365336364c53563636e0444400df,0xdf0003023044020208023c3c3c02300202023d02023c02026664024c0502024c6330024444525f000000000200003000000000474805303047364444525f3131,0x3002042b7801002b100a080a0804e4026d2f3c001008080400e3333c001000e4446d09e5005a0800e202060ae507026a060a000400e4e3000407e200040007e2,0x708525c0707523081005202043102020204040404020404040804046d04020408000030027c02027c023102027c020230e6000030020202303036367e100000,0x8e70402e6e1070707000700070707000807070708e7080007080702e0070708070707020707080708005a0707082e082e3007545402020b025054de50545252,0x404300b0400213007070830080707]) n52_cfg n52_l5 n52_len5 rfl (by decide +kernel)
def n52_d6_1 := [[DU,EM,FF,GR,IK,JH,KI],[DU,FF,FN,GR,GZ,IK,JH],[AM,DU,FC,GR,GZ,IK,JH],[DX,FF,GU,GZ,IK,KE],[AV,DU,EG,FF,GZ,IK,KE],[DU,EG,FF,GR,IK,IM,KE],[AV,DU,EG,FF,GR,IK,KE],[X,AG,DU,FF,GR,IK,KE],[AG,AV,DU,FF,GR,IK,KE],[DU,FF,FJ,GR,GZ,IK],[C,DU,FF,FJ,GZ,IK],[B,DU,FF,GR,GZ,HG,IK],[DU,DX,EI,FF,GZ,IK,KE],[AC,DZ,FF,GZ,IK,KE],[AC,DU,FF,GZ,IK,IM,KE],[DU,DZ,FF,GZ,ID,IK,KE],[DU,FF,GZ,HG,ID,IK,KE],[AH,AV,DU,FF,GZ,IK,KE],[AH,DU,FF,GZ,HG,IK,KE],[AM,CO,DU,FF,GZ,IK,KE],[X,AM,DU,FF,GZ,KE],[AD,DU,FF,GZ,IK,KE],[DU,FF,GZ,HG,IH,IK,KE],[AF,DU,FF,GZ,HG,IK,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_1 : LevelN true n52_T 6 n52_d6_1 :=
  levelStep_fast (nl := 10) (nx := n52_x5) (hintWords 256 64 [0x20a02070000070002000000d20400ce2e54540a0ace0a0a0ac1c10a0a02020b02020208300abc040204020430000078042f0400000000027112020302250503,0xd1086d0a6d04000004000200000000070000d1d1020a0a040421d1d10a040781760200e5]) n52_cfg n52_l5 n52_len5 rfl (by decide +kernel)
def n52_d6 : List (List Nat) := (n52_d6_0 ++ n52_d6_1)
theorem n52_l6 : LevelN true n52_T 6 n52_d6 := (LevelN_append n52_l6_0 n52_l6_1)
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 88 = n52_d6.length := by decide +kernel
def n52_d7_0 := [[R,CV,DU,FF,GZ,IK,KE],[DU,FF,GR,GZ,IT,JH,KE],[CX,DU,FF,GR,GZ,JH,KE],[DU,FF,GB,GZ,IK,JH,KH],[R,DU,FF,GZ,IK,KH],[R,CZ,DU,FF,GZ,IK,KE],[CZ,DU,FF,GB,GZ,IK,JH],[P,CZ,DU,FF,GZ,IK,JH],[R,CZ,DU,FF,GZ,IK],[BW,DA,GZ,IK,IV,JH,KE],[DA,FF,GR,GZ,IK,IV,JH,KE],[AG,DA,GZ,IK,JU,KE],[DA,EX,GZ,IK,JU,KE],[DA,FF,GB,GZ,IK,JU,KE],[DA,FF,GR,GZ,IK,JU,KE],[U,DA,FF,GZ,IK,KE],[DA,FF,GZ,IJ,IK,JU,KE],[DA,DU,GZ,IA,IK,JH,KE],[DA,DU,GZ,IA,IK,JH],[DA,DU,GZ,IG,IJ,IK,JH,KE],[Y,DA,DU,GZ,IG,IK,JH,KE],[BW,DA,DU,GB,GZ,IK,JH,KE],[P,BW,DA,DU,GZ,IK,JH,KE],[R,BW,DA,DU,GZ,IK,KE],[DU,FF,GZ,HQ,IK,JH,KE],[BC,DA,DU,FF,GZ,IK,JH,KE],[DF,DU,FF,GZ,IK,JH,KE],[DA,DU,FF,GZ,IK,IN,JH,KE],[DU,FF,GR,GZ,HR,IK,JH,KE],[DU,FF,GZ,HR,IK,JH,KE],[DA,FF,GR,GZ,HV,IK,JH,KE],[DA,DU,GR,GZ,ID,IK,JH,KE],[AR,DA,DU,FF,GR,GZ,IK,KE],[R,DA,DU,FF,GR,GZ,IK,KE],[DG,DU,FF,GZ,IK,KE],[DA,DX,FF,GZ,IK,KE],[Q,DA,DU,FF,GZ,IK,JH,KE],[DH,DU,FF,GZ,IK,JH,KE],[DA,DU,FF,GC,GZ,IK,JH,KE],[DU,FF,FU,GR,IK,JH,KE],[Q,DU,FF,FY,GZ,IK,JH,KE],[DU,FF,FQ,GR,IK,JH,KE],[BF,DU,GZ,HL,IK,JH,KE],[AG,BF,DU,GR,IK,JH,KE],[AG,BF,DU,GZ,IJ,IK,JH,KE],[Y,AG,BF,DU,GZ,IK,JH,KE],[R,BF,DU,FF,GR,GZ,IK,KE],[BG,DU,FF,GZ,IK,KE],[Q,BF,DU,FF,GZ,IK,JH,KE],[BF,DU,FF,GC,GZ,IK,JH,KE],[DU,EB,FF,GR,IK,JH,KE],[CE,FF,GB,GZ,IK,JU,KE],[CE,FF,GR,GZ,IK,JU,KE],[U,CE,FF,GZ,IK,KE],[CE,FF,GZ,IJ,IK,JU,KE],[Q,CE,DU,FF,GZ,IK,JH,KE],[DL,FF,GR,HV,IK,JH,KE],[DL,DU,FF,GR,IK,JB,JH,KE],[AM,DL,DU,FF,GR,IK,JH,KE],[AR,DL,DU,FF,GR,IK,KE],[R,DL,DU,FF,GR,IK,KE],[DO,DU,FF,GZ,IK,KE],[DL,DX,FF,GZ,IK,KE],[AB,DU,FF,GR,IK,JB,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_0 : LevelN true n52_T 7 n52_d7_0 :=
  levelStep_fast (nl := 88) (nx := n52_x6) (hintZip n52_h 2118 (hintWords 32 102 [0x3ff5816cfac8c5ad6b595655ac63f908490c9f43063e8fecd295a213ffffd4651884213ff2308c0fc2163161f84a15158c47c252842c0c19f084210ffe10b02c,0x3ecfb3ecfb10cfb06842188623ec47d886219ffa18cd6a43d6b5f1909a4335ae8f4cd6a5a1c80601b5ad334c82d708410c5afbd5b08bfafff2996602cab59084,0x12602449d69204b3e93b1224896b5ad7ffad7ffad6c3b18c2ad650c201f94ab62cec5b28c5d2875b28c1fffa1ffff18f43fe87fffd1ffffffffffffb3ecd334c,0x17ffffeb61d8761d8761d8b5ad7f5fd7f5fd6c59d9d4210c433ecfb18867d8c5b28cffd694a7186262caa52930849624ec125225ad295a50c4a7b14b2a94a446,0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0fffffffffffabba51fff52cffffce751d4701c052814739fe03afff5afff,0x1fd7c1a07f5afeb5ad334cfebfffffe427fffffffff9084ffffffffffffc1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x15f67d9f533ea633ecfb19fffc8427fe4ffd9f7fdff669efd109ffffffffffff83fff83e0f909f2109ff918461cfffeb5ad6b5ff909afb35afbf4cd6bfafffff,0x344213ffd6b44d7d9ad7dfa6109afff5ff83e0fffe427c842118461cff57d5fd7ffffebea57f5f57d5ffa94a52bfffabfffb3ff67f4cfa99f67d8f7ffecfb3ff,0x247fb4e0380fff80e73801f380e03fce7380e001fe001c00f801f01fe001c1f07c0001ce739fff39fe739ce7ffce731ce739ffff9c0739ce73fc073800038042,0x186568bafb0300fe45394dad158761cea39ce33ffff294e73fce7f9fe739fe739fe73fc67c9fbf01c66f9f27f9be8f9fe0ffcffffcff39fe73fcff39e4d3b64d,0xa6ffc842104c3b3ff11031a87fffb0e73fc43a444c1b20384210c6210112026460c316108418564210294cc0c19f10e9158ce760becd68442090cd4791d30ba,0x3fffb1eb1ac7f0859f633ff0fcff47d8f10d63a844cfb3ff0c4ffffcdf07c4b0885f7fd87fffe258442ffc5f618c41219f8f23f6154a2fc9f60604204ff3fca7,0x1ff623e867c68fb11a433e34699f431086211ffa18ffff5fffffa7ff5ffffffffffffffff67d9afb3fa67d9f67d9f6219f6234860d086218867d9f6310c7b187,0xf9f909f7914a388472e9863104c8c5862914a23030804e5299823b3e9187f01980c0c18ffff5fffffa7ff5ffffe8fffffffd1ffffef67d9afb3ef63d9f623ec,0xa011ce711c42108423883f10842108416080208845108a1108422048c67c3029421f88421084209440104422944211c2711ea1303e9187ff1859561084d3de7,0xbf294a52fcbffb3ec2b14cfb3ec47d85433ecfb0a360d4cfb3ec530ac6218f630fff95630fc2cfb19f0fc1f07d1fffc421085fffc4210be2f885f17cfd1085f,0x3ef7bdff7ffe7210ff7fcef3bdffffdeff83e0fcc20380fad07e9084217fd260842908426087e149c2708427a84c50fc2cab03f3158183145517ffffcaa514bf,0x3fffffef52bef57d5f5294a57d5fffffffa95fffffffbfff57d4f7a9eafa94a52beafabe739cff39ce7f9ce779ce7f9de721fe739fff3fc0739ce139ce739c87,0x2908423087e1a843f0842708461f87e30fd2709d21084e122421086a1087e1f86100c02739fff3fce739fe739de739c873ffe739cff01cf439ce721deafabff,0x3f0fffffffffd07ff0fd9f6699a6059f67d9f67d9f6686c1bd816059f67d8c431ec61c3f39ce1084e109c2108c21f84e1087e108421f9c210a43f4a4e1084e1,0xfc1bfffd7fe1ffc3a0fc3fffffffff41ffc2f67d9a63d8167d9f67d9f1b07f6686c1e98f7851f67d0cffd8ffff5f0fc3a]) (hintWords 512 56 [0x188c4663c198c4623f188c47e3c198f0663c198f0663c198f06631188b87e331e0c4663c6f8ac76351a8d46834158e070371a8d46a351a0d06631198c9bc2e,0x2412090482412090482412c904824120904824120904824120904824120904824120903723104884522108803f198f078331e0cc6231198f0663c15900802b,0x241209048241209048241209044241209044259389c4b259389c4b70130984c26130924d271389649269249a49269249a49241209048241209848241209048,0x2492090482a9248844221108844708ac882b220ac8849221248844249249249249208848221109044221208848221209044249208848221209048220ac9048,0x188b0622c1614ca650238c4562b2e94cba4a160b1ce37269246e4d7339456372216092442c12c92582496090492416490372c161c85526b8dc42b249589249,0x2609cc4ec75984944c1389c6a351a8d46a3530984c4613091094441aba0c0ea15ba49a4422120904b2f980ba317414c623173975c84a28384a0e028128a02c,0x7b9b5eaf12d3d86af535165e8371b9b0d6f4798dc76f21b8ec6a351a8d46a341a0ede2372bb8de038770f0783c1f8f0d2ef1e1a0acee33bb4985f1589c9862,0x178f05e271e0bc622c158f45e3c18b7c621f6f0bc5631188fc62317b8fc78331e0cc78331e0cc78331e0cc6231160ac5c3f198f062331e1b4663c18bcdf2f8,0x3c1e0f031188b8f23c158c456793b1e0542b7dbe8562b3b9d8e24e271386a353a9d49c371a1c4ae7037bb4aee9370c4623d188c5f03d778f05e3c178f05e3c,0x2914dfe537e940a050280f0a03c280f0a03c280f0a02c281f0a453280f1fe4d7f1f4b0582c121fa4d24935f87d26934924924120e6351a9c0dc79188c5f431,0x18a14f03c188c4783c138b06231428c50a3c188f0f03c3c0f0f03c188c50a3c1e09c62781e0c4da5e82204db03389c46e6c8092e007c814049a4829400f853,0x188c44e8518c110a3c188f0f03c3c0f0f03c])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_1 := [[AB,AM,DU,FF,GR,IK,JH,KE],[AE,DU,FF,GZ,IK,JH,KE],[DU,FR,GB,GZ,IK,JH,KE],[DU,FR,GR,GZ,IK,JH,KE],[DU,FR,GZ,IJ,IK,JH,KE],[BO,DJ,DU,GZ,IK,JH,KE],[CW,DJ,DU,GZ,IK,JH,KE],[DJ,DU,GB,GZ,IK,JH,KE],[DJ,DU,GR,GZ,IK,JH,KE],[DJ,DU,GZ,IJ,IK,JH,KE],[BO,DU,FF,GR,GZ,IV,JH,KE],[DU,EI,FF,GZ,IK,IV,JH,KE],[L,BW,DU,FF,GZ,IK,KE],[DU,FF,GI,GR,IK,JH,KE],[AO,DU,FF,GZ,IK,JH,KE],[DU,FF,GR,GZ,HB,IK,JH,KE],[DU,FF,GZ,HB,IK,JH,KE],[BK,DN,DU,FF,IK,JH,KE],[DN,DU,FF,GR,IK,JH,KE],[BW,DU,DV,FF,GZ,IK,KE],[CL,DU,FF,GR,GZ,IZ,JH,KE],[CL,DU,EI,FF,GZ,IK,JH,KE],[DU,FF,GZ,HM,IK,JH,KE],[CD,DU,FF,GZ,IK,JU,KE],[DU,EG,FF,GR,IK,JU,KE],[U,DU,EG,FF,GZ,IK,KE],[DU,EG,FF,GZ,IJ,IK,JU,KE],[DU,FF,GZ,HL,IK,JU,KE],[AG,DU,FF,GR,IK,JU,KE],[U,AG,DU,FF,GZ,IK,KE],[AG,DU,FF,GZ,IJ,IK,JU,KE],[BZ,DU,FF,GZ,IK,KE],[CC,DU,FF,GZ,IK,JU,KE],[BU,DU,FF,GZ,IK,KE],[U,DU,EX,FF,GZ,IK,KE],[BB,DU,FF,GZ,IK,KE],[BC,DU,FF,GZ,IK,JU,KE],[DU,FF,GB,GR,GZ,IK,JU,KE],[U,DU,FF,GB,GZ,KE],[DU,FF,GZ,HF,IK,KE],[DU,FF,GZ,HI,IK,JU,KE],[AM,DU,FF,GR,GZ,IK,JU,KE],[AT,DU,FF,GR,GZ,IK,KE],[AT,DU,FF,GZ,IK,KE],[U,DU,FF,GR,GZ,IK,KE],[U,AW,DU,FF,GZ,IK,KE],[U,DU,FF,GZ,IJ,KE],[Q,DU,FF,GZ,IK,JU,KE],[V,DU,FF,GZ,IK,KE],[BK,DU,FF,GZ,IK,IR,KE],[BW,DU,FF,GZ,IK,IR,KE],[DU,FF,GR,GZ,IK,IR,KE],[CD,CM,DU,FF,GZ,IK,KE],[CM,DU,EG,FF,GR,IK,KE],[CM,DU,EG,FF,GZ,IJ,IK,KE],[BK,CM,DU,FF,GZ,IJ,IK,KE],[E,BK,CM,DU,FF,GZ,IK,KE],[CC,CM,DU,FF,GZ,IK,KE],[CM,DU,EM,FF,GZ,IK,KE],[CM,DU,FF,FM,GZ,IK,KE],[BO,CM,DU,FF,GR,GZ,IK,KE],[CM,DU,FF,GW,GZ,IK,KE],[CM,DU,FF,GW,IK,KE],[CM,DU,EI,FF,GZ,IK,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_1 : LevelN true n52_T 7 n52_d7_1 :=
  levelStep_fast (nl := 88) (nx := n52_x6) (hintZip n52_h 2207 (hintWords 32 102 [0x42f84422894508842108a22884709ce111ce2294a528445495e1297e1294a5094a529438280e5841efad4842c180ad44cac585aa98184046296ac11d87e7ce3,0x101423a8e84c6081a1701c779de033d0f0000052920fa501003a8004c6081a17000779c00300a5114a5115e1297e7294a528525294a539ca73943f10841109e1,0x121f84290a4280843d0843f0bc210a4e139c21704ef09c3f4fc2134821784320a4290a0210f4210b421087017040f09c2134839ca1087a252739ce319e64ffe9,0x2908421090211a7e149c2709ea1a2a94a1ce7a515455034f8554650ec552943d28ca303fa86a1575ca22529c9de94a0294f4e90fd290a4273a5c93bd274a4d9,0xa5294e529a0518c4c0090c1c791fb0aa39581804a6298845ac4c3b3ffc10440c47f61f4739ceb59f4239c4861e3c89d8561ca184027294cc29d811a42108541,0xa1804a62ad6739d6c3b03f096a51f40f594a52956729e87594a529425814a56168c614ec0ae10084a5c24a549c2708427805302848187c35094a1f96052a4a5,0x19f67f9fffd9f607ffffffffffe0ffc1f213fff8080203ffffc21ffffffc7f1fc627a50ff8c5918b351fc411247f10440c8c7e78b16b115624316be456c60965,0x3fcfff9f003ffffffffffe4f93fcffffffffff8c62c8c59a8fe31fc4808fe318c7e08c4f4a458761cfff9fffe47ff8fffffffeaffd5fffffa52b4a57ffffffff,0x3eafb98e6698a6398e67fec57d9f67d8a1b06a6619f6298a631cc7319fff3f1f8e3ffffffffd4affffffffffffffffebea1abfa52bff67fecff3fffb3ecff3ff,0x3f161d8761d8761d9f3b0ff645916446c1c591645916458c731cc66a2a8fe313d287fc62c8c5808923f8fe3f882206463f3c58ad2b5ffff1a52b4afabea5294a,0x3ecfb3ff67fecfb3ecd0d837b3ecfb3ecfb18863d8c8c47f1fd5ffa94ad295afffffffce7fffffffd9f6463f1fd9ff8d943c7ff8c7ff8ff1fc47ff8fffffffff,0x631fc7f1f39cf8fe3d0dfaffdfa7c49f8c4848ea3f88e31fc6943fe316462cd44917c491fc4110323179e2c7e9fafffffd3ffafffffd7dfafffff7b1ecd334c,0x1ecfffffd7ffffe99ffb3fffff5ffe99ffb3fffff0cc334cd310c67d8cfb3ecffd9ffb3e31ffffd0ffa18c7f18fffffffafff4fd0f5fd7f4fd69fad7ffafff43,0x22c6218f632318fe31fc7f1fc7f1ffe3ffc62739e2c3b0ff1c6317c6218fff18fe23d44718c5918b3512463f893f1fc63f04627a522c3b0ff7e9fae338cd0d83,0x15157f51ffc7fffd5f57fe339fff7b1ecffc638c4631b3ff1b0278fff18fff1fffff8fff1fffffffffffc59f3b0ec3b0ec3b3e761fec8b22c88d838b22c8b22c,0x3fffc4e78be2719e27f9fff3fcfffc7ff88c6318c6318c63f9cff8c7e3ffc7fffce7fffff1fffafa86a1ebfffa95ffb3ff7ffec8c6871b06c8c7fff8c7f1ff43,0x3fffc58761d8761d8767cec3fd91645911b07164591645916310c7b18318c7f8c75a087ff890916462c27fe48c7e007d873b0638c7ff8c4631fe31ffe3118e3f,0x3eafabff19e273ffeffbff4a7d4a57fe789ceaffd4a5294a5295f57d4a57d5f5043f5295f57d5f57d4a5294a5295f5295f57d51ffe31ffe3a18f51ffe3a18f5f,0x3e10f681f8681f843df87ff0842a08481084010fc3fffc21f84210fc210fe943d3b1a043aa2a81a103fa2a8ca1d8ca51810ffff18ff31fd4350c7a52b5ff8fff,0x74a535455034f868aa7d54a30eca0e8ca32948d3e1d042aa0481d0541087e15042c3b0330b02c0055455287a2a948d294551540d3e155154650ec6528c0f424,0x5280100020528040902a1846a084210a82a0806020481f8541a0481d054108400081410fd41000200042c3b023084210b02c005ca576840fc2af84870ff54,0x1408001550240e82a0843f0a82000587607e1605800a88a210240fc2a0a8005000a529410282000000]) (hintWords 512 56 [0x251e11c78839d9064d831d8b0583a964ea753b1d4ea753a9d4b0581a0d20a4d24120964825a286a801b8d068371aa2d144e39a186a35271389c6539994ca34,0x26c2cb0583a9d4ea6d3a9609c4b2c138b0583aa48ea753a8d0690a259349048259221109241351d081741c5c2e3c2420a31189e0f0783c1e0a0503c1e11e78,0x24120964d2412c924b2492090482412090481592c930d8712c909386a42189048240f0783c140f0e0281e21431189e038783c1e0f0783c23cf0783c24e1883,0x170b92090170b920fc170b9c510380e5202e2b0b85c31188b8f0903c0c4625018b84a0313c1e0f078879e12c964b2589249242552a484a9212a484a9209048,0x26924924d249349a4d26934321926924924d24a4229120e070ac2e17241202e170705c907e8b85ce40fa405c568a44e23123838c90903824222902b0b8e02e,0x7fb9e311740a0502814da61371340a04b29a2ca69349b4da684e277f39937164c205350b83268b2e58b2662a4d269249049268649a194ba5c9a190c9349a49,0x1887062312fc34bf08188c60031740c46231188c4623148241202e188c4a653480712031189e0f02c482405c90480c46314480706231174320e783c2706231,0x4fa7d3c5e2f27a345e2f274e27147a3d385e2f1a4d25e349a4d28f8ca78d2694f1a4d29d2f23cd269188c46231188c4bf0e2fc2604ea0e405d297269209031,0x9f8ca81409f1046c6ea04fa813ea051a8d408350a84ea753a8d0e275])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_2 := [[BW,CM,DU,FF,GB,GZ,IK,KE],[BC,CM,DU,FF,GZ,IK,KE],[DU,FF,GR,GZ,HO,IK,KE],[CM,DU,FF,GR,GZ,ID,IK,KE],[AM,CM,DU,FF,GR,GZ,IK,KE],[CM,DU,FF,GS,GZ,IK,KE],[DU,DW,FF,GZ,IK,KE],[BK,DU,FF,GV,IK,JH,KE],[DU,EM,FF,GZ,IK,JH,KE,KI],[DU,FF,FN,GZ,IK,JH,KE],[BO,DU,FC,GZ,IK,JH,KE],[BO,DU,FF,GR,GZ,IK,JH,KI],[BO,DU,FF,GV,GZ,IK,JH,KE],[BO,DU,FF,GV,IK,JH,KE],[BW,DU,FF,GB,GZ,IK,JH,KI],[BP,DU,FC,GZ,IK,JH,KE],[DU,FC,GB,GZ,IK,JH,KE],[DU,FC,GR,GZ,IK,JH],[BX,DU,GB,GZ,IK,JH,KE],[BD,DU,FF,GZ,IK,JH,KE],[DU,FF,GB,GV,IK,JH,KE],[DU,FF,GR,GZ,ID,IK,JH,KI],[AM,DU,FF,GR,GZ,IK,JH,KI],[BJ,DU,FF,GV,IK,JH,KE],[DU,FF,FZ,GV,IK,JH,KE],[R,DU,FF,GU,GZ,IK,KE],[DU,FF,GD,GZ,IK,JH,KE],[S,DU,FF,GZ,IK,KE],[A,DX,FF,GZ,IK,KE],[BO,DM,DU,FF,GZ,IK,JH,KE],[C,BO,CQ,DU,FF,GZ,IK,JH],[CQ,DU,FF,GB,GZ,IK,JH,KJ],[CQ,DU,FF,GW,GZ,IK,JH],[CQ,DU,FF,GW,IK,JH],[CQ,DU,EI,FF,GZ,IK,JH],[CD,DU,FF,GZ,IK,KC,KE],[R,CD,DU,FF,GZ,IK,KE],[DU,EG,FF,GR,GZ,IK,KC,KE],[DU,EG,GR,ID,IK,JH,KE],[DU,EG,FF,GR,IK,JB,JH,KE],[AM,DU,EG,FF,GR,IK,JH,KE],[DU,EG,FF,GR,IK,JZ,KE],[AR,DU,EG,FF,GR,IK,KE],[DU,EG,FF,GR,IK,KC,KE],[R,DU,EG,FF,GR,IK,KE],[AW,DU,EG,FF,IK,KC,KE],[DU,FF,GZ,IA,IK,JH,KL],[E,DU,FF,GZ,IA,IK,JH],[DU,FF,GZ,IA,IK,JD,JH],[Z,DU,FF,GZ,IA,IK,JH],[DU,FF,GZ,IE,IK,JH,KE],[DU,FF,GZ,IB,IK,JH,KE],[DU,FF,GZ,HX,IK,JH,KE],[DU,FF,GZ,HL,IK,KC,KE],[DU,FF,GR,IC,IK,JH,KE],[AG,DU,FF,GR,IK,JB,JH,KE],[AG,AM,DU,FF,GR,IK,JH,KE],[AG,DU,FF,GR,IK,JZ,KE],[AG,DU,FF,GR,IK,KC,KE],[AK,DU,FF,GZ,IK,JH,KE],[R,DU,FF,FP,GZ,IK,KE],[BK,DU,DX,FF,GZ,IK,KE],[DU,FF,GZ,HZ,IK,JH,KE],[DU,FF,GJ,GR,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_2 : LevelN true n52_T 7 n52_d7_2 :=
  levelStep_fast (nl := 88) (nx := n52_x6) (hintZip n52_h 1893 (hintWords 32 102 [0x61085816102108fea0fc94f87f40842af84610d0210d03f08c2808421fd3e10ffe1a1c313842738754086838d021d51540d081fd154650ec6528c72a9d0d3e1,0x3e127c213842b5ad6bffd6b18d6bffd6bffd7ffffeb6518b1b06367d9f67d9f62c6c19d8b61d8761d8761d88631ec6049a0d0240e82a0843f087ea0902161d81,0x3a801cc6902403008001de700063cfcac009918b0aa3943080400c8005394d93084000002130e003201f82500c021f842130421fa429084210e0230842130421,0xc3201c779de03f64e00c63fe7ffffffffa7e448c3fffc7f0ffe1ffc3ff93ff3bcfffaba1f87ff084bf291f0903e73ffff21d03948c63194a000003808741c00,0x3073e0e7390e439087210e739ce43fc6394a43948e421d0718fa3f9e5290e5294a5291a461e0e03833940e52948c6318c6199ce738e421d07423a8e9cc694a52,0x22c2a8e50920380466294cc11d85294a5688a428ce52fc65294aa28de501ca5294bf38fe339e523ca5297ce7f9cff38ce421247fcbe797e5f97ff2ffc07fca47,0x3f4852118421f8421f8461087e127c2179c2181fe7f90e7937e4ffe59384610842a0a42908c210fc2108c21084810843ff842f0fce118c7f18d291bcac00991,0x2276158728590094e53252739587604f009c250a8ac67c25f94273b18164183085816043f38423084211852148461087e1084610843ff842f0fce10fc210fc21,0x18760c6738d833b3e761c6c41d87433e361fff39fff3e863d1fff3ffffd7ffff9d8761d8761d8761d8761d8761c6c19d8761d8761d8c431ec61f4239ca861e3c,0x5f1085f10080fffe9fa7e9fa4421004910800480096312248929fa40948fa0f8fe4fa481f91e12d4a7ffce7ffcfa18f47ffcfffff5ffffe761d8761d8761d87,0x17f5afe78ad715c5655acbf840bf2961f5fd7ff8842108400319f4a5204fc63f8c7f4fd3f4fd2200802008020092000000000000240048042010441104412449,0x42108420885f1044117c3ff84a1f87e25283f108421084a10841104a11643ff87ffff3fffafe5ffd610fd6b384255aca1840bf2960c59d8ba50eb651915d17f,0x3fff87ff28425087e1284610fc3fffc210fc2108421f843fffffff97ff2fffff97e31fffffffffffc421084210842104421882208bff087e2087e1f884110842,0x209825292a8ab5295f5a8eb57ca55aca5297ff2fff429791294a559605814a529405395748ac425aca55aca5826092a8ab5296a3ad5f57fffffe10fffffffca5,0xab594a55804b4316be456c28965806012a8ab52b2a57d6c3b15f2956b288a5814a5ffcbffd0a5e44a52956581605294a5014e5fd16be456b5ac425aca5288a2,0x2115c5655acb0817f05fd65f956bf9e2bffd7df94aa50802114a56444c2a84580841288a257cec130a5294aa294022b225614a52c0a5814a5294bff9d85617e5,0x1450c0a2094b5654ecffe10ff3ff297ffff3fffc3f0fffffffffc10be21084217ffc17c5510855107f5ff3e2ff056f8aa210842154421084210b36ffea2fd170,0x14a5e5585b0ecfffffffd4affd4a087ff084fff9f5f1ffffffd873b3ecf9de7fb021294ab59430804a5ffcbf2ad6c3b1745b28ca1eb5ffc42ffcb0a89958b0b5,0x118842109421082510041108a5108430ffe15ac455890c5af915b0a2594a18054b2a8ab]) (hintWords 512 56 [0x1a0d06e343a8d068271a0d068341a0d06e345409e3e378f2a23f1e538d06834188c4623c3c0f078781e1e0e42e3c0f1449f8e8dcea9f8e4754871524713ea2,0x3c0f078781e1e0f033908dcea341a29c68341bab46834900dcea76560dcea341a09c8a273989ce7201a9b46a351a8d46a351a8d554a91a0d068341a0d06834,0x5d2e5743319ae972b85d2e4d2b85b2d56876592c562b1588d46a76592c562b1588d47caf582bc6231188c4623c1e1e0783c3c0f0f121390c46231188c4783c,0x5c2e974ba3cb058231369d980315c1d974ba921c57ebf5c165745e2f2e8bcba5c2e0ecb83b1d8bc5e5f2064676388797a762d1c4e2592c8d174ba912e172ba,0x5c178bc925c2e1705e2f494dabd3b2f4b46d1a9b524921a184bcb95cae0d2b85c19d4c9230a48c2a6323b04e2731bad4c923089d2461619e4bc5e4ea74bc5e,0x16468753aa14783c1e0f0563c1e0f0623c1e1e0783c1e0b0783c61b0c66c549b15286d36c997ebf3b2e0ec71])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7_3 := [[AP,DU,FF,GZ,IK,JH,KE],[DU,FF,GR,GZ,HC,IK,JH,KE],[DU,FF,GZ,HC,IK,JH,KE],[EC,FF,GR,GZ,IK,JH,KE],[DD,FF,GR,GZ,IK,JH,KE],[DU,EM,FF,GR,IK,JH,KE],[BI,DU,FF,GZ,IK,JH,KE],[C,DU,FF,FM,GZ,IK,JH],[DU,FF,GZ,HK,IK,JH,KE],[AH,BO,DU,GZ,IK,JH,KE],[BQ,DU,FF,GZ,IK,JH,KE],[BL,DU,FF,GZ,IK,KC,KE],[R,BL,DU,FF,GZ,IK,KE],[BR,DU,FF,GZ,IK,JW,KE],[DU,FF,GZ,HY,IK,JH,KE],[DU,FF,FH,GZ,IK,JH,KE],[DU,EX,FF,GR,GZ,IK,KC],[R,DU,EX,FF,GR,GZ,IK],[C,R,DU,EX,FF,GZ,IK],[BV,DU,FF,GZ,IK,KE],[DU,FF,FJ,GZ,IK,KE],[BE,DU,FF,GZ,IK,JH,KE],[DU,FF,GB,GW,IK,JH,KE],[R,DU,FF,GW,GZ,IK,KE],[DU,FF,GA,GW,IK,JH,KE],[R,DU,FF,GW,IK,KE],[R,DU,FF,GT,GZ,IK,KE],[DU,FF,GE,GZ,IK,JH,KE],[B,AM,DU,FF,GR,GZ,IK,JH],[B,AR,DU,FF,GR,GZ,IK],[B,R,DU,FF,GR,GZ,IK],[R,DU,EI,FF,GZ,IK,KE],[BA,BW,DU,FF,GZ,IK,KE],[R,CB,DU,FF,GZ,IK,KE],[BW,DU,DX,FF,GZ,IK,KE],[C,BC,DU,FF,GZ,IK,JH],[DU,FF,GZ,HV,ID,IK,JH,KE],[AM,DU,FF,GZ,HV,IK,JH,KE],[AC,DU,FF,GZ,IK,JB,JH,KE],[AC,AR,DU,FF,GZ,IK,KE],[AR,DU,FF,GZ,ID,IK,KE],[R,DU,FF,GR,GZ,ID,IK,KE],[AH,DU,FF,GZ,IK,JB,JH,KE],[AH,AM,DU,FF,GZ,IK,JH,KE],[AH,DU,FF,GR,GZ,IK,KC,KE],[R,AH,DU,FF,GR,GZ,IK,KE],[AM,DU,FF,GZ,IK,JZ,KE],[CO,DU,FF,GR,GZ,IK,KE],[X,DU,FF,GR,GZ,IK,KE],[DU,DZ,FF,GR,GZ,IK,KE],[DU,FF,GR,GZ,IK,IM,KE],[CP,DU,FF,GR,GZ,IK,KE],[AV,DU,FF,GR,GZ,IK,KE],[AV,DU,FF,GZ,IK,KE],[DU,DX,FF,GR,GZ,IK,KE],[DU,FF,GR,GZ,HG,IK,KE],[DU,FF,GZ,HG,IK,KE],[DU,FF,FK,GZ,IK,KE,KF],[R,CA,DU,FF,GZ,IK,KE],[DU,FF,GX,GZ,IF,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_3 : LevelN true n52_T 7 n52_d7_3 :=
  levelStep_fast (nl := 88) (nx := n52_x6) (hintZip n52_h 2055 (hintWords 32 102 [0x533885f3884512cad1084211445108e739ce239c452954513225614a52c0a5094a5294a5294b8c8f0761583fa86312c7f108a26444c2a845140a1114a261c4c,0x2161435288552942c0d58158842114a21144011442140a200a0210be1ffc2b58842808536085de898512ca410842115c2100451088422c9ff898462d6210a02,0x2ac286a511601a94a161eac5adce5b84210962089df1084b1084b588a212182172226144b294301144517fe261d831c21f48fe9f94a214205287e2107e20c0ac,0x1c612d624516b1c56b10935aa4c212feb3ad61f8561814a151421f94a1604ecf843f0b02c0856bfffff5fe05fc6332a9455afe52ffffffc6310b2d1fc5581591,0x3eb5fd678fffffaff0842050c04c4c185840a5142094960548f096419892d652a4486253c8a58512ca948830094c54e30961d9890848a2d6b92d295accb73967,0x2315ad081c571fc6719c7f19cdf1fc21ffffffffffffffffffd6b297fffafff2ad655c20b2c3eb5fd6739ceb3ae8b5ad7f5d287a2d6bfafff2ad655ad7082cb0,0x16b1fd6ba516b450685a288a2d1f1a16bfa168fa3f4fa28b39d6bf9d67f9fe8a1de7a1fff3a3eb5ad6bffd6b1fd6bffd6bf8d7ffffebffd6bf8d7fffffffffeb,0x18767c210842160581087e5294a5088a928c252fc25294a129401294a5294a548c3f283e5294a52a47f298a2644ac294a528205284a5294ac3958b5ad6bfffff,0x3ff87e52fc61f84635042108d451943f187e3094a5294222a4a3094bf094a5284a5294a52a461f941f2fc3f0942a2c03f0942a294bff97e5096050fc61ffc21,0x639084229591130aa1145010442288a21e0ec1303f817e128545087e12fca1f842c3b3e10b02c0843f51545f87e1285452ffe5ffca5294bf287fff8fff2a945,0x1853b0a5a1caca3161ffca5586012854529605287ff0b0ecf842c0b03ffffff297ffffffffffffffe1f87fff5ace7fffe210842fffe317fffa88421084238bff,0xe7544e739fe73a8e7f9cfff9e9439f4719fe7f9fe761cecfb0e779ceca50e75b28b2d1450c201514ac650ec5ad54a7ca5a1ca5494a549ca7494a529425814a5,0x16c0b0ec67d8cfb19f131876316c3b02cab0ec1318c4318cfb18c6756c5abeb61d8b38fe328cff214ec21ce057cec2909f2c84727c230fe10fa53f29442840ff,0x21fffc2547ffd5fd6bfc3ff2a3a611445508a8e8962514a217d7f0fd612855f10842f884250962a8843104421084b108420885f3b04c17d4a8b04c8895f1318c,0x2158428086c10842708681a07e178421fd3e10ffe1a1ce10f427784e108c210a021e842188442f856b0843ff896b1582b58e2b08841ad43f1097f59d6b0843f,0x3eb4296b19e36fafef5c631fc63388e3f8fe3ffc51f88e318c7f163e316463f89ce78fe2c7c4ec3fc2108561587eb0846b084211affff843d505673ace109ce1,0x6bfafff5ffeb5ffff5ffeb0ac6b89e2739fe73e8e33fcff3ffe7ffce738ce739fa73bce73846739e673f4e73c6210ad6b1ad738ad638ad735ad635ad6358d76,0x1e73b0e7f9ce3384ff09cff3b1e73b0ff0856b5ad631ad631ad631ad631afffffd631ad631affffffffffd718ad6818e2b8fe238ce338ce6f8cd6b5fd6b5ad6b,0x16b18d61ffc21ffc2b39d6b19d6f09de7087e709fe7f84215842b0ac2b0ac2808421faec10ffe159c2738427384e73fce7d1c67f9fe7ffcfff9ce71c4e73fcec,0xe73ad655aca18402852ca55b18b3b1745d2872b28c5294a52bf65fd1442d0b423e8fd3f4fffe81d914a3fe73ffeb5ad6b0d02b184630ac230ac23084210ac63,0x11390abe60942b52d6b]) (hintWords 512 56 [0x673399c2e3c9e59cc1608a8db27192fd7e28193359a9d192759633198c85cb95ca753a5e192e572694e8c8d2c92746cb2b464ac0dec88f16468341a1d13059,0x39078e076384a1803f938fc6633198cc66783c1e0567819ae064325cae172325c8c9728f5c23d3a8f1923d728f47ae464b9478c4623118b385c32673399d28,0x68b4582c13c9e4da6d40a05026d369b5346d388c46233198c4642e3c8c4da31369b4f276188f0623c1e1e4783c188f0e41e381d8f231189e4f2793b0f0f2ba,0x97ae064b82f1b4da339735cecf596cb256d70f3593237490d1e8705a2c0782b1e3bc792a428f058793c9e56cc05d4a8623160b046231191b4db29369b4da2e,0x1b9cc6e731bb6db61e934925e59398dc6e3739b68bc9d3b1d91e6991c0e58d940a68ec76968784f2b7b4c9a2d192cc548765212a65314cb60b46d68b44db30,0x92600cd70dc198cca85460150a9359a371b8dc7dbe6533097214622e3b1d8f03c9989e082c7c165b6db911cdb6db])) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7 : List (List Nat) := ((n52_d7_0 ++ n52_d7_1) ++ (n52_d7_2 ++ n52_d7_3))
theorem n52_l7 : LevelN true n52_T 7 n52_d7 := (LevelN_append (LevelN_append n52_l7_0 n52_l7_1) (LevelN_append n52_l7_2 n52_l7_3))
def n52_x7 := toC16 n52_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len7 : 252 = n52_d7.length := by decide +kernel
def n52_d8_0 := [[DU,FF,GZ,IK,JU,KE],[CM,DU,FF,GZ,IK,KE],[DU,EG,FF,GZ,IK,JH,KE],[DU,EX,FF,GZ,IK,JH,KE],[DU,FF,GR,GZ,IK,JH,KE],[DU,FF,GZ,IK,KC,KE],[R,DU,FF,GZ,IK,KE],[CV,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IT,JH,KE],[CX,DU,FF,GZ,JH,KE],[DU,FF,GZ,IK,JQ,KE],[CY,DU,FF,GZ,IK,KE],[DU,FF,GZ,IK,JH,KH],[CZ,DU,FF,GZ,IK,JH,KE],[CZ,DU,FF,GZ,IK,JH],[DA,FF,GZ,IK,IV,JH,KE],[DA,FF,GZ,IK,JU,KE],[DA,DU,GZ,IG,IK,JH,KE],[AG,DA,DU,GZ,IK,JH,KE],[DA,DU,EX,GZ,IK,JH,KE],[BW,DA,DU,GZ,IK,JH,KE],[DA,DU,FF,GB,GZ,IK,JH,KE],[P,DA,DU,FF,GZ,IK,JH,KE],[DA,DU,FF,GR,GZ,IK,JH,KE],[R,DA,DU,FF,GZ,IK,KE],[DA,DU,FF,GZ,IJ,IK,JH,KE],[Y,DA,DU,FF,GZ,IK,JH,KE],[DU,FF,FU,GZ,IK,JH,KE],[DU,FF,FX,GZ,IK,JH,KE],[DU,FF,FY,GB,GZ,IK,JH,KE],[DU,FF,FY,GR,GZ,IK,JH,KE],[DU,FF,FY,GZ,IJ,IK,JH,KE],[DU,FF,FQ,GZ,IK,JH,KE],[DU,FF,GZ,IK,JN,KE],[DU,FF,FS,GZ,IK,KE],[DU,FF,FT,GZ,IK,JH,KE],[AG,BF,DU,GZ,IK,JH,KE],[BF,DU,EX,GZ,IK,JH,KE],[BF,DU,FF,GB,GZ,IK,JH,KE],[P,BF,DU,FF,GZ,IK,JH,KE],[BF,DU,FF,GR,GZ,IK,JH,KE],[R,BF,DU,FF,GZ,IK,KE],[BF,DU,FF,GZ,IJ,IK,JH,KE],[Y,BF,DU,FF,GZ,IK,JH,KE],[DU,EB,FF,GZ,IK,JH,KE],[DU,EE,FF,GZ,IK,JH,KE],[M,CE,FF,GZ,IK,JH,KE],[CE,FF,GZ,IK,JU,KE],[CE,DU,FF,GB,GZ,IK,JH,KE],[CE,DU,FF,GR,GZ,IK,JH,KE],[CE,DU,FF,GZ,IJ,IK,JH,KE],[CH,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JR,KE],[CT,DU,FF,GZ,IK,KE],[CU,DU,FF,GZ,IK,JH,KE],[DL,DU,FF,GB,GZ,IK,JH,KE],[P,DL,DU,FF,GZ,IK,JH,KE],[DL,DU,FF,GR,GZ,IK,JH,KE],[DL,DU,FF,GR,IK,JH,KE],[AW,DL,DU,FF,IK,JH,KE],[R,DL,DU,FF,GZ,IK,KE],[DL,DU,FF,GZ,IJ,IK,JH,KE],[Y,DL,DU,FF,GZ,IK,JH,KE],[DU,EO,FF,GZ,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_0 : LevelN true n52_T 8 n52_d8_0 :=
  levelStep_fast (nl := 252) (nx := n52_x7) (hintZip n52_h 5774 (hintWords 32 102 [0xe2008098060c03e000000190881d91b1a3a8fa1c003bd67bc84dbc84ffdefdbdff213ff7ff9f7ffe0201c0701c0701c0701c401016f3de078300f83e0003c0,0x293192131826318c6098cd319a930489305a1305a1305a6305a630406098c6481c97040e705c070020704c6318c1019c63046420fe425be31cc040380e0380e,0x28230962a892030ac8350c2da0d430a6b3086b30a49309a9308c6108e713a917468b01d69ad52720846318403b8e6124280a7394a028ea02d48539084210b42d,0x8114842908511045212c59a8b21008c2008c2f88ff38ac18fe21590eb092b5207e201de7008e211054a084b589145f62b1492990aa9aa6a9aa4c23088610a22,0x63ffc639fc639fc63ecc639cc639ffffebc63eee63d8e7318e6ffffafebfa20d0425ac560aff10b444091a908421a86a16b45647c3f16f9f0a0535fc435fc44,0x25f0ca53098c1f9a46004120182005c2d6802318c7f18edf18e7f40d1340d1647d0f18ff318e6ffffe8fbd0340d1bb0fe8fa108421f647de818c6318c63b587f,0x3cf03c030601201800324240a4844fc3ddf4290a4210842d0b4293012130020300c1918d20182901138083180e0180040068026000d2490244fc280f0320a032,0xc0300c0300c03100407900f7c1804806000df2127f44f7347e529980037813ffc03211032107f40f6344884fa3b244872f80c0300c0300c0300c03100407900,0x8440ec8d8d1d44906000de0791eb3c1c2111f213ff4737c44884fa39244bf2f80c0300c0300c0300c03100407900f701f07c1804806000dd21112213e8ec900,0x7f40f6347e4427fe8ec9121cbff0181f300c0300c0300c03100407900f7c1f00c1804806000c321072212d21ca60300c0300c0300c40101300c1804806000c3,0x2a9aa6a9008c2008c2144541184b154492080721c02252248d1603ad35aa4e2118c61129f11288111631117f1112d1113f1184010046100e4110e010c8440c84,0x3fffbdfffa3bbea11d9225f97c06018060180601bc807be0f83e0c02403000627c8827c9f2489f3000601080f889425102f888b22fe2fd17b8ae4222489f8aa9,0x3feffd445288ad7d5f56fff5294456bea56d4a0015f213eaffd5a52b5a52b5f57d5ffa94a5014a029405280a52bfffabff27fe4ffd5fffd5ffebf3fe95f54fff,0x6000c00180030006000c000240300060001f2137f213ffdff7fdfc84fffffdffffffc1f07fe0f83e0f83e0fffe0ff89ff13fbf7fdeffbdffffff,0x326318c6318c6318c6018c6318ce318c6318df318c6fffe8ffffffa3fffa0000001ff8000000000000dffe4d9350d936463180000000003ff00000003e000000,0xc6318c6318c631cc6f98c6390c647fe8cfff94211d4224dfff326a1a86c9b2f83e0739c0fa1ce039c0fb80e03806318c6318c6318c6318c6348c6318c6338c6,0xe701c073800039ce73908741d1d41ce4212473a10794a52018e639cc7398e6398c7918e739ce4390ff410e73901f380e0380c731cc439cc73188631cc7318c7,0xc564b4529ce739c843fcfdff4e7210e7eb4edfb7e039c07380e03ffe039ce007ce0380e001c06f9000380e6000e001800300c030000318e739ce0380e001e40,0xcc87e41fca066075ad6b4df909a4335aef74cd6a5afca5201b4606806d6bffd6b5a0699fd699a2975f4eb5f1e9330eb5fe68332eb5fd68a1840332e8da67f5a,0x161257f5207ff110c467fe4309873884f7e9add7e529631f7e14a92958fa65218e4918652fbe41fc24a1aa500c2019494af908f63dec6b75a31a40001e66630c,0x3e86310cb210cfa10c433ff690842350cff7bdfb34f7e8843fe47fe65f97c069181f01884213ff213fff900467fe461c423fc4427c84158248fe240fd6427c64,0x3fa7ff5ffffe8fffffffd1ffffff67d9afb3fa67d9f623e8621ffffd1f433e347d0cfcd1a433e34690cfa10cfa10c423ff4310cfb3a842188623ec47d886219f,0x182d1084d689a4335aef74c2135f6e8e701806cfc84ffc84d100467f4461ca53fc4420c8410e848fe24a4ca420f442fca431183d10c56261049ce52bfffd7fff,0xe081ce09820039c00800001084d3de73e7e427de4528e211fe22106420874247f1253eb2286a22d35aa4e71089a63dec213ed6bcc001984230cc20c82f91e6,0x23904220121e853f7a7e17f5e16a429f8421085a1685a920489705a1705a1705ae705ae704000a5c0485c0081c07002e00020099c0018290392e081ce0b80e,0x28bec562c2538155354d53548002b21d470b7c751c29adc21adc2c25c26a5c200840108511504e12c551240230802309c23b8e27522e8d1603ad35aa4c201dc7,0x42114451084239ce7388e7108e2108e5294a5688a42bce52f5e5294aa2946549705094a529605080a5714a0295c5294a5294b8c14072964529742a50425ac5f,0x4589685294a0295c5280a5714a581525294a529ce539ca5394a539fe2109a213ce2174e21144a29042c0842c08428882218962bd442f8440115c21004570842,0x280b5bf0b5b308001490090b8010380e005ae68001005a677da00182901138083180e01800400680370800d6982000005288a5288af394bd394a5297ed29445,0x84fff7cdf36d213ede378dfb7e0201c0701c0701c0701c40101ef83dc07c1f0600d07c0007809090292113f0ff7f0b5214fc210842d0b42d490244fc2d0f02d,0x4201ce0112912468b01d69ad524100e439847108032106d212cd1b66321103b2363475ad40080701c0701c0701c07100404c030600d07900f3c000001c2137f,0x1c6719c6719c600000719ce339ce1528212d62fd17b8ac444a7e2aa6a9aa6a900044a7c44a204458c445fc444b4444fc401080210a22a09c258aa24804610046,0x87108822084438884110441104413882318dfffd1ffffff47fbf435bfffdad6b5ad6b5bf07c0e701ce0380e0380e07c1f039c07380e0380d701ce018c6fb8df,0x65984a5ff0a5294a509605994a02b3e5280ac2974511ce211082f9ffdf9c44213023e1a76e1b80004e389c71384e139c26b84239c4439c8739c0701c0701047,0x6152bea5060a540308054a9284a2098a5314a295ca514055298ac300c87d41faa00604a5294ad11485fb0a5ef4ac295452e1a52b8a5014a5d68acd30ba29525,0xa25148210b0217da2108ae1080228844213ff1308c11c42f8842f8842b0442fc44258862f8442bd442f8840133e21004c10882528ad515586a9585614a4a869,0xbffb3ec2b14cfb3ec43fef2a19ff8d83ffd9328d832cd9fffd9fffd8f7950867d9f677eafb3ecfa99f2b19f67d8cfb2df433fffb10cffc4211042fb042ef44c,0xa5114a5117ec297bd2b0a52fda5288a5297e5210ac230a72944511474297f1294a5297e5280ac194a02b125814a521545517ffffcaa517e5f97ff294a52ffff,0x40000001000013000600400000011144552842f894411c42108421d042fc4425894248aa2108822958253142f89a2114a203042f904c0304310be210182,0x2100c0100e0380490e429ce53f0bfef0c9214fc210842d7864d0a4c0484c0080c0304c601832480244802808032080320003200026304c6004003052002401,0x1528212d62fd17f8ac4948aa9aa6a9aa446108c2144541184b1544931848a0059a005958059580594804d48046100401184011c07102910468b01d69ad527,0x3e0f83e0f83fef7fea2294457dea53d4af9098563eafa95857d5f5294a5294a57d5f07c1f57c0a0014a77c1f07c00f81405014057de0529e0501405280a02940,0x3efc61e70600f79c05d174990d2193c2590ca184020280d2383e0314fad14affffeffffff7bfef7ffffffdffffdfff83e0ffc1f07fe0f83e0f83e0f83ff07c16,0xe43fcfff9cc039ce73fce7c1ce7380e779ce711c47148e73c8470c62159c6bf84f5bd4e1008e639c073984721c427bdaf934e421d077bfaff9dad93c0601b18,0xc6018c639cf93bce741ce7e9ce721cff69ce601ce7f9cff39c073bce7394e5388e715231a14e3280a731ce039cc53a610490e529fe739da73a0e73f4e73fcef,0x84ca108ea112690999350d4364d918c6318c6318c6300c6318c00000000000000000000001806318c0318c0318c0318c0318c0318c0318c0318c0318c631806,0x1807c000000321103b23634751f43800703c8f3c1c2137f213ffdf37cdfc84fff9fe7ffff8080701c0701c0701c07100407ba0f701e0781807c000000821119,0x551244039c02252248d1603ad35aa4e2100001129f11288111631117f1112d1113f1184010046100e4110e010c841fc84b7c6398080701c0701c07100404c03,0x210b8010e830868200b3e1d312148661087e108665087fa09421994200b3e1080ac914a184054a084b58bf45ee2b11129f8aa9aa6a9aa40210042144541384b,0x2f487410843f0e03085d2148461087e1087f0087ea0c0219054184121485810b1a1085c10040c807f88300c87c21f86006043a48421d0521487ec087a10b341,0x9f0fee90852108421b86e1487ec087a10b341784212243ff842e00524090240fc270802cf848cf8821fa422b0421f842158461087e20802cf842013242106a1,0x844fc3fffc24ba7e10fc21f87e14909ffa43ff87ffffc3ff8489390e9204e4384ff3fc8121fe4384ff3fc892048448481090212048120481ffc810e7e1f9024,0x3ec431273a524227e7e7f87493e93ffe7fffff49ce921ce439cff3fcff3fd244912921d24224892265f4fc89213e4ba4e93a6e9ba7e9fa4e4490e925d2909c29,0x3e1ffc3a0fc3fffffffff41ffc3f67d9a6698f0fd9f7ffecfb3ff1b07ffb27a1b07a9b1ef0a3ff67fe867fecfb3ecef5e16059f67d9f67d9fffd8cfb2df433ff,0x1204b124601891a45f4a40c1252926b494fd894f789611294a4290a5c0490890259f49189840e24a443a253f8a5254e8bf2a40960d29015894e4a54c20ffff5f,0x1a6319a631806319a6318c63380e039c07380e0380e03806319c6318c0338c6324894bde9490894a4e24a443a253f8a52b4a9294e4424d5294b12f611214a42e,0x10842339ce508475086b5ad6b5ad6b5ad698c6318c6318c6318c6334c6698c6218c6698c6698c6]) (hintWords 512 56 [0xc0ac3edf0fb784c130b8a8542d150b0542a160ac4e2a0b8a03c28140a45228140a0501e130984c13130984e1e130804020100703e190f06432190c8703217,0x208ac822b218ac5618158ac824220908824173395c82b158ac4c26130984c261338c4c2613099c41e0f079c23a0f0ac561e0f07c3c391c8ac56e0158603018,0x768ac56497612456492495c92eb25121d4482412090487492094482412056482412490492405c9047158ac562b15909d02b2139c822b208ac8227208ac822b,0x7c84df0f779bacaa2b72384721f7b3d48af4799288ae71d3a85617271389c4e271389c4e748ac2e4c30985e46130bc44e4c32931e0ef30984944c138acaeee,0x188c4582b170fc663c7338c62e2188603ede150cc5631198f2022b803fc6efe1b8d46a351abf5d837740d0682b7e0983c1e7037c6a35133edf4f42bb947218,0x1c8e4562b15858562b15c1c4c130b418e705391c84f057915c4c1e0c412070278bb8c02b130784c31188fc62317f8fdea3c198f0663c198f0663c1989c7833,0x158ac562b868ac570c1b8ae12341a0983c1e838985639098ac5639158ac562b3b9389d0b2713a142b3b9dc9c4e849389c4e274209c2b130984c260f0783e1e,0x3d1e8f47a3d1e8e8723a09ce9108587a1e2b158ae1d0a0f098f23118c305a31159e05678139e06231171e4782b188c4582b3c8a85479160ac622b159e4562b,0x1a8d46b12881fe227f2592ce44b25c5226172492c9312249244e4924c4490480b9202e48241209048241202e4824120904824120f87c3d9ecf67a3d1e8f47a,0x1a0d02e1e1a0d06837139d46834138984e1e1309d00391384c4e131389c4e391389c4e26130984c2010080401e0f07c321e0c86432390c8e433158a1f0e67f,0x1e0a85427189e0782c164705827160b2362c1389d088241a0904834120d04824120904824120d051a388dce3191bc622e343a9d468343a8d0ea751a0d06916,0xf09c4e270f0986231138a8631a150f0623c3c0f0f03c3c0f06231150a8543c1e09c6231160f05827])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_1 := [[DU,FF,GZ,HU,IK,JH,KE],[DU,FF,GZ,HW,IJ,IK,JH,KE],[DU,EN,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JL,KE],[DU,FF,GZ,HN,IK,KE],[DU,FF,GZ,IK,JH,KG],[DU,FF,GZ,HP,IK,JH,KE],[DU,FF,GZ,HP,IK,JH],[AB,DU,FF,GR,IK,JH,KE],[AB,DU,FF,GZ,IJ,IK,JH,KE],[Y,AB,DU,FF,GZ,IK,JH,KE],[DU,FR,GZ,IK,JH,KE],[DJ,DU,FF,GZ,IK,JH,KE],[DJ,DU,GZ,IK,JH,KE],[DU,EA,FF,GZ,IK,JH,KE],[BO,CI,DU,FF,GZ,IK,JH,KE],[BW,CI,DU,FF,GZ,IK,JH,KE],[CI,DU,FF,GB,GZ,IK,JH,KE],[CI,DU,FF,GR,GZ,IK,JH,KE],[CI,DU,FF,GZ,IJ,IK,JH,KE],[CG,DU,FF,GZ,IK,JH,KE],[CK,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JS,KE],[CR,DU,FF,GZ,IK,KE],[CS,DU,FF,GZ,IK,JH,KE],[DR,DU,FF,GR,GZ,IK,JH,KE],[BK,DU,FF,GZ,IK,IV,JH,KE],[BO,DU,FF,GZ,IV,JH,KE],[DU,EU,FF,GZ,IK,JH,KE],[BW,DU,FF,GZ,IK,IV,JH,KE],[DU,FF,GI,GZ,IK,JH,KE],[DU,FF,GR,GZ,IK,IV,JH,KE],[DU,FF,GZ,IK,KD,KE],[L,DU,FF,GZ,IK,KE],[DU,FF,GZ,IK,IU,JH,KE],[DU,ET,FF,GZ,IK,JH,KE],[DU,FF,GH,GZ,IK,JH,KE],[DU,FF,GZ,IK,JK,KE],[DU,FF,GZ,IK,IQ,KE],[DU,FF,GZ,IK,IS,JH,KE],[M,DU,FF,GR,GZ,IK,JH,KE],[DE,DU,FF,GZ,IK,JH,KE],[DN,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JP,KE],[DU,DV,FF,GZ,IK,KE],[DU,DY,FF,GZ,IK,JH,KE],[BK,CL,DU,FF,GZ,IK,JH,KE],[CL,DU,FF,GZ,IZ,JH,KE],[BW,CL,DU,FF,GZ,IK,JH,KE],[CL,DU,FF,GR,GZ,IK,JH,KE],[CM,FF,GZ,IK,JU,KE],[DU,FF,GO,GZ,IK,JH,KE],[DU,EG,FF,GZ,IK,JU,KE],[AG,DU,FF,GZ,IK,JU,KE],[DU,EP,FF,GZ,IK,JU,KE],[DU,EX,FF,GZ,IK,JU,KE],[DU,FF,GB,GZ,IK,JU,KE],[AL,DU,FF,GZ,IK,JU,KE],[DU,FF,GO,GZ,IK,JU,KE],[AS,DU,FF,GZ,IK,JU,KE],[DU,FF,GR,GZ,IK,JU,KE],[AW,DU,FF,GZ,IK,JU,KE],[U,DU,FF,GZ,IK,KE],[DU,FF,GZ,IJ,IK,JU,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_1 : LevelN true n52_T 8 n52_d8_1 :=
  levelStep_fast (nl := 252) (nx := n52_x7) (hintZip n52_h 5916 (hintWords 32 102 [0x2c8fd3e2df3f440a6b1886bf89a24b522aa6a9aa6a9008896a6e214842908511505212c023080230855127e23bce2b523f8d1643afe201de700924ad48938844,0x1806318c6300c0318d0856108560f3c21c3c21080ab014230a16102b4b01c20d843e5842108421070205817273c0e784130840e2a50425ac56a2ff15b5a2,0x1042232426508475086b484cb5ad6b5ad6b4c6318c631806318c6318c03180631806318063180631806318063180631806318c630000000000000000000,0x1b76a0040380e0380e0380e0388020260183c8079e0b81a000000e109ff909fb7f9be7da425db76ddb76dc040380e0380e0380e03880203dd07b80f03c0b81a0,0x721c024d6a9388401908319083b0c7b18eed213f76dda368db70100e0380e0380e0380e20080f0c1ee03c0182e0680000006420c642207646c686909768db7,0x1645fc56a2f7158002253e22510222c6222fe268889226e2aa6a9aa6a968889226e200882009c2144541384b008c2008c2154492080721c02252248d1603ac82,0x3e4256a43d484a92a4afc95cfebf25484fdbfcdf3e4f93e4f93edbb6edbb6ed212e0701c0701c0201c0701dee83dc0781e0100405c0d0000007c44a129f17c44,0x230816102fcb004183840056421929609854e7ad484ad8fcff0e46d6c7afcf5fd7f5a909ffd4fff9fffffebffd495390f521ce439cff3fc95390f53fcff25495,0x235aaeaaad6b910aa94c20cabd84ad610abaa0a8195afc95601951d45fad40c142158421587d908739064210ac210841c081090611903c21f14203ac043a421f,0xc6300c6338c637dff7bfefffdeffbdedfb7edfb5ed7b7e0f83e0f81e0783e0681af03c1f783ef03c0f0600d000000561583df5a90893d53f156a3ad443a56bf,0x1b26c9a86a1b26cb2631b26319063190631be6319e631a4631a46319c0701ce039c0701c0701c0319c6718c6c98c6218c6418c6418c6998c6198c6918c6018c6,0x234590eb492b5224e2111a201ee700ba8ca1f9cffe87fde89665f4764893e5f7bb2efa1df7b9ee7bb0e93b26c990641be679a46919c67190842339ce50847508,0xf080002e300004a2a50425ac5fa2ff158b094e0554d5354d5221084288a82c0962a893fc0914c0b9440a6b1886bc0b0968889008c20080230b023e0e2c5238,0xa94d529485270fd2f485290812749d390a4092e529004af7e000000000401000b39129f85154a2801f360a0280d0824044bc2006de00b80103420060003bce0,0x3b0842d0842170021c43500870103c270a429084210e0a10e06128420287e10e0219943f904bf2843081fe90252939ce93a52738929151314952a2a539324a0,0x2100fc214852178421d8421f85e108649b842e0052709c270843809de138702087090882108561184810804120438087e20fe4117c410d421784370a4290bc21,0xc0298a0298a0298c0298c63140531805319294bcef4a5e14a76748489485214b80939d3849de93a6078244948a898a4a91970548d211a53f28529fe525f9529,0x206800208182085c2d8002821119290a8415e82c8849210841652294c5314c5300a5298a5314c0000000000001400780a000006014a6300a6300a6300a6300a6,0x300c00000012120530241e183e708060180601c42109c1240242e0060e040308052022701063018031008210004000031020490f85107871040710fc1b09c000,0xe0380e2008098060c030000000190881d91b1a3a8c21c00381e479e07909379093b4e7b9cf0427f0fc4f0fc4c040380e0380e0380e03880203d3079e0981e0,0x420084288a8270962a892201ce0112912468b01d69ad5271080000894f88944088b1888bf888968889f88c20080230807208870086420f0425b031cc040380e,0x16b291645ffe57156b2108b5acfffac0b63d6467c4b5fd6b1582b5fe2b0ad61ad43f12c0b63d6b009921096458a941088b5fc4fa2df1588894fc554d5354d520,0x3c00014000142ca8560a95f5282a5294d0a8255154a57d4a528052954502947510e7528f2528072c8ea028aa5294e5295e028ef3a94b5c16b8421362d7dead85,0x6329ca318c05394630d4352b4ad7d4afa95f1ffeaffd5a52b4a0280a5294a329465280a0000000140001530000000000528000280a02940529c0501405000a,0x14aea95294a4a4215a52b5951946328ca42946519433294a31a4a3654631146359065195b41946500ca32bc3328ca928c66a8c63194e0380e501ce5694a0380e,0x1fa0071ac684738bf43c7f13d0ea3aaa9aa4ea39c0729cb93a94a39ce7294a729ce7fa8e739ce73e4e701cb939c072a8ea3fcff3a8fe39cef39ce85214ad2b48,0x13f0ebe30fd214fc210843af84630fd240913f0d91f0f03be7c280b74008f570ffe148c690e3e1d0c7a0ffe1004d807cc14e869f875f7875ad69e1d3fe19841a,0x3bf7fdfbf88e7158278fe2709c6721ce71dcf50d7e709ce339cfb39cff39fe710ce7f9c5a3a8e438ce238a5f1ffe7728e739ceb5aceb39ce739ce7fa4230a743,0x27f40d1340d1647d0f18ff318e6ffbfe8fbd0340d1bb0fe8fa2c845908fd9e318c6318c7bf8f831ff831f3831ffe31ffe31ffe31fffce7de31f77b7bc637bf8f,0x43a2c715804458d6310929155354b4434b53f155354884210a22a0046100461086258aa24fc4719c43a47f1a7c4038ce012c875a6b549c4220c631fc63b4c63,0xca02940519463014630146301465014650146501465014630146318ca00000028000280a50000000c0528c63180a028c61528218c5640e8316c63a204312c6b,0x3e118ee1000292012170020701c170020099c00182901138083180e00300400f80370800df8020000085114a22b2852baa54884929085494a928c6028ca5294a,0x7b18f0427c7cc0f031fc040380e0380e0380e03880203c3079e078060c0300f8000f012120524227e11ec614852108421ffc231870920489f8501e0701405bf,0x2252248d08201c87009603ad35aa4e2100642206420ec81ec68c109647708c0c730100e0380e0380e0380e20080f201e7826018300c00000006420c6420fe3,0x467fe4009921088b58a94100022506225102189645887458e2b1888b22c6211129f8aa9aa5a222489f8aa9aa4021004214454008c2008c21384b15449100e7,0xde998a6280c531645319a5318c6280a6338a630c7f21084f8d831f47f6694ad1084fffea729c42108b39d7ff91846609f1109f210560923f89027386b50fc44,0x2060821f0be000a108464b92a105ea0b294a4842105948b9298a6314c534cc5298a6294c6914ce0380e701ce015c0fb8ae03806315c5364a6310a6320a6320a6,0x3e14c1f0f861f9c3f00c3e1806019c2109c138fa438f86187c3e187e014e1e9f871f786187c1e183e01c6318fc081243e144381e41019c3f06c0109ce0680020,0x7646c68fa3e84210878c7f98c737fdff47de8b21ff7a393e4df37ced39ee73e7f9f9f3939bdf3fffff9f3939bdf3ff39f7f5fddcdfb7ce6f7cdfc7f5ff7fd21,0x6258aa24ffe2453e2e51029ac6222c02fa5a26a7e230802008c2f88ef38bf48fe34590eb4d6a9388441880779c0218c63f8c7698c73fa0689a068b23e81a068,0x5014a22e4b6094bfe14a52fc252b5a5294a52a8ab290a72e0a5294ae294a029cb2294052c8a5014a2a50429ad7f17e8bfc5624a4554d5354d5221084288a82,0xa02946318ca0280a0283e3fffeff8c05280a0280a02800029405000000000000000014a000000000a503ca32bc657cca0715e5f94c5294c500c05294b0294a0,0x16bf8575bd561f8973597eb5fc459084b3aca5594a52956739ca7294a711565fd0a5fc4a529525a972529405294e5594e5394a5297e5814a5394e5c94a029725,0x639fd0347d0f44d034591c40d0347bcf1a068ea388da108b216b82d70842675af675acab5948bc2d7fffcae2ad6739d675ace75f9677aceb12d62b056bfc561,0x13f637ec033dce310c9f3ec1be6c7bc29c7d2cc719fc3f01ffc2061b00e198963d9f6338c63d8f63c2c7fd886018f601986618f18f6318c6398e7c18edc7bf93,0xeffc00fb89f239dffb9df7b9dffb9df7b9df0000e77dc07010e7380e0380e07fe007feef800e703e967189fbd3f63f8f671214fc3f6703cf859f0fc3f49184,0xe021ce701c0701c0ffdc007feeffdc4f91ceff1cefbdceffdcefbdcef800073be003bee703fcffffffffffff3fcfe3fffff1fc7f1fc7f00f83e0f83e0f83e0,0x1cefedee73be00030e77fee77dcefb80e021ced0340701c0ffc00ffddf001da07f9fff3ffffffce739cfffffffffffffffffc1f07f80f81df07c1ff800003bee,0x1ce8e1ce8fdce8909f89cf1438e701c0701c1f39007ffc9f7440771c117ffff7ebfafbf5f7ebfffe3f8fe358fe81f07c1f07c0077de0003e0ffdc4f91cefffee,0x1f769fa7ea739eb5ad635fd3f40d3f40d7f1ac7f518c6312123ffc7f1fc7042623f8c71fc7f00893e4003e08c5df07c1f07c1f0023ffba2e8edee8ba3f73a2f,0x3fafff5fffddf0681f7681afeb1a069ff7fdfa7ebfffbf5f7ff5ffffff7ff9fd3deffffff2689ffebffffdfadbfeffebffd3deffe3f8fe1f8d61fac7ff8069d8,0x18ffb1ec031ec033f86636c7f1fc7e9fafbf5c7ebfffffffffffffffffd7fffffffffebffd7ffffe358d4ff8d6b5afebfafff5ffebff2689ffebfcffffadbfff,0x1f7300cfb30c031ec7b1ff7ffec7f1ece7f9fff3ec7bdffffdffe73846139f67fece71ec7bfec7bdffc7f0cc3d9fc3f18fff0063b00e398f63d9cfb1ec7b1f8,0x87f91ff671ec7fdfffb1fc7b3fffffff7ffffffd9fffffffffecffd9ffffffffff86619cfb30cc331f67fecffd9ffb3ff2309ffb39f67fff63fff67fff77c0c,0x23ffc48427c9ffc63fe7fffffff1ffff17c76ffc7f1ffdf17fff121091c10988fe31c7f1fc63fffff008bb00fba3f89fe78dac7390e439087211f101de7047e7,0x23cffffffc4848fe31fffffffffffe3f139e3cf9ce4390e421c84f9c87f93ff8f23f8be3f8ffff8bfff8908477c1107dd1f03e7fc7f8f9c118c63189091ffe3f,0x8727ce43fc9f18c7f1fc63fffe31ffff18fff18ffffffef18fff78fe37bfefffdff7ffe318c7bd8fe3f8fe3f8df61fde38c63189091ff23c8f09f2109f8fff1,0x2318c5f12108f27fe31c471fe9ef8ffe38be3b78e3f8908489091fc63fd0c7afc7e3f8ff189091fc63fd0c7a045c300dd1fffff89cf118ce721c8f880ef38227]) (hintWords 512 56 [0x13c7c4e260f0986e378f47468753a8d068751a1d4ea341a0d068340f1c868341a09c4e26130984c26130984c26130784e1e0f09c4e263a0984c2613098e426,0x130783c26130984c26130784c131349e44734389a4d2109c96408843c8ce4741349c2e74934942e179248cca65394882e74394844f20158ac562b0b85c4c1e,0xf0ac562b0e0ac942b0b8ac561e95cb02626941d8ece8139d04f2b098984c271384c262b44a244e2713a26541e73ca5122b158e07128158e094893a9d46834,0x390ae5e271389c4c260984c568c460dcea753a8d068260f0784d2e968984c1f0f070e81f0984c4c1309a311826131c84c279509c582c160ac4e270b87c3c1c,0x15cc8ec760f4c04d34134c43d3346a36648d46a34952f131c8302613098e426131c8e4279889c4e27160b0582b0b9c83c1e159c8564a158ac5627138604f30,0x25ce26e2b158ac9a4b26cd89a4d269349048241209048240666a48240ac90480e120904824120904824120e4270f06432190c8984c19099c894190c89c321e,0x24120904824120964b4a12c973c9d8649a4b26ce8324d0c934324d0c9343248241209048240649048243a490489c920904824070904824120904b258ad224b,0xcc45d740158ac564924924902b241209048244fc561c0c92090ea24120964b1592c382b2492c9249249249048241209048244f890489e8ac9048240649048,0x2493493460c86433450c86432190c86438190c8649a4d26864e070a20e4381c0e064e019a186432190c866841c0e07282390e070381c0c864ac702b064321c,0x3907872190c87832190c864321e0c864381e391283219138644e1c268649a19268649a194ba5d2e19268649a49269249a4926924924d269349a4d100649a49,0x390787219268649a1e0c8643219268649a19268649a4926924924d269249a49269349a4d10064324d249249a490f06432190c87032190c8643219269349a19,0x2688092490f06432190e06432190c9349a190c85c334a0f0783c190c878321e0ca6033430c866921ea40783c1ca3a60381e2c96674190ccd8b22713c49d81e,0x2fcf0bf388a3b83f4ca5d28381fa207095400e070953b254dc58170b8b05913163b4581f0f87c9417a58643219268649a19268649a49269249a49268649a4d,0x2981e0e5383c1c0f078334d0c8703c1e])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_2 := [[DU,FF,GZ,IK,IR,KE],[CM,DU,EG,FF,GZ,IK,KE],[BK,CM,DU,FF,GZ,IK,KE],[CM,DU,EP,FF,GZ,IK,KE],[BO,CM,DU,FF,GZ,IK,KE],[CM,DU,EX,FF,GZ,IK,KE],[CM,DU,FF,GZ,IK,KE,KJ],[B,CM,DU,FF,GZ,IK,KE],[BW,CM,DU,FF,GZ,IK,KE],[CM,DU,FF,GB,GZ,IK,KE],[CM,DU,FF,GR,GZ,IK,KE],[C,CM,DU,FF,GZ,IK,KE],[CM,DU,FF,GZ,IJ,IK,KE],[E,CM,DU,FF,GZ,IK,KE],[CF,DU,FF,GZ,IK,JH,KE],[CJ,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JT,KE],[CN,DU,FF,GZ,IK,KE],[DT,DU,FF,GB,GZ,IK,JH,KE],[P,DT,DU,FF,GZ,IK,JH,KE],[R,DT,DU,FF,GZ,IK,KE],[BK,DU,FF,GZ,IK,JH,KE,KI],[BO,DU,FF,GZ,IK,JH,KE,KI],[BW,DU,FF,GZ,IK,JH,KI],[DU,FC,FF,GZ,IK,JH,KE],[DU,FC,GZ,IK,JH,KE],[BX,DU,GZ,IK,JH,KE],[DU,FF,GB,GZ,IK,JH,KE,KI],[DU,FF,GR,GZ,IK,JH,KI],[DU,FF,GV,GZ,IK,JH,KE],[DU,FF,GV,IK,JH,KE],[AX,DU,FF,IK,JH,KE],[DU,FB,FF,GZ,IK,JH,KE],[DU,FF,GU,GZ,IK,JH,KE],[DU,FF,GZ,IK,JI,KE],[DU,FF,GZ,IK,JG,KE],[A,DU,FF,GB,GZ,IK,JH,KE],[A,R,DU,FF,GZ,IK,KE],[DB,DU,FF,GZ,IK,JH,KE],[DM,DU,FF,GZ,IK,JH,KE],[BK,CQ,DU,FF,GZ,IK,JH,KE],[BO,CQ,DU,FF,GZ,IK,JH,KE],[CQ,DU,FF,GZ,IK,JH,KJ],[BW,CQ,DU,FF,GZ,IK,JH],[CQ,DU,FF,GB,GZ,IK,JH,KE],[CQ,DU,FF,GR,GZ,IK,JH],[C,CQ,DU,FF,GZ,IK,JH],[DU,EF,FF,GZ,IK,JH,KE],[CD,DU,FF,GZ,IK,JH,KE],[DU,EG,FF,GB,GZ,IK,JH,KE],[P,DU,EG,FF,GZ,IK,JH,KE],[DU,EG,FF,GR,GZ,IK,JH,KE],[DU,EG,FF,GR,IK,JH,KE],[AW,DU,EG,FF,IK,JH,KE],[DU,EG,FF,GZ,IK,KC,KE],[R,DU,EG,FF,GZ,IK,KE],[DU,EG,FF,GZ,IJ,IK,JH,KE],[Y,DU,EG,FF,GZ,IK,JH,KE],[DU,FF,GZ,IA,IK,JH,KE],[DU,FF,GZ,IA,IK,JH],[D,DU,FF,GZ,IK,JH],[DU,FF,GZ,IG,IJ,IK,JH,KE],[DU,FF,GZ,IG,IK,JH,KE,KL],[E,DU,FF,GZ,IG,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_2 : LevelN true n52_T 8 n52_d8_2 :=
  levelStep_fast (nl := 252) (nx := n52_x7) (hintZip n52_h 5945 (hintWords 32 102 [0x1f7040073801405014203d40421087e1005c140501705c870c6318c631dac3b0c7f98c7398c73f8c7d98c7398c73ff6dd78c7ddcc7b1cf731ec737f5fd7f5fd,0x90000e14008d400b801001400002000028080380803fffff8f87ff0fc3f083e0f83e0f802effc00fb881239c19b9c11b9c10002e77dc0701c070020707e0,0x1f4290a521535290a429ca5214a72ace42b6e429ca721cafabff0fc3f0a82a0280a5295f0000a004000000a500200040a503a1e85560fd41084215054105818,0x3e002800578000015f00000559005015b9814052b4ad7fffc694ad2beaf814e50c0a57d5ffa89f229df0015853bff53bee729c07034a501c0703ea57ddf029ca,0x288051d4b3914db914751c83ab4ad7c7ffe94ad280a00c0a0280a501400000000140500000000a5006a1a95354d4a9abea9a9405281307c00510005380af800a,0x3ea5294a00c1421294c1098a7c7fc0284f900007c1f07c1f0029373a8373a9873a9f73a8427e873d0e0380e0380e401c9f7500771c14a52944229d45114451df,0x84f80801a80a0286a51144b03e00280af83e021084fa94300140500040014a52940500000280a00000000000294000000029401a80a0290a2288a50d435286a,0x284210842109827c7f190000009f07c1f07c1f200802008020080f801f210844210342108423e007c88200001909f1909fc109ff909f713e0013e4203e8213e8,0x84a7d4af9000028145294a50140050e03d0ea380e0380e051c00a529457e9f553b4fd3eaa015407cee0526a0506a053e0053e005000500e0a00e0a2280a7680,0x34308fe3fcc8120e61fff43187e31e3431e83ff840176013705fa1eb5ad683af8661069fa0071ac6861187530cc6108421986d34077398501c0661fce7422a94,0x7309081a6084c53e31e036fffe1005d807dc1fd0ff3d0e43902421c817840779c01390e4a06811d83f186c10d821e86d64077fe8501c06c1fd8e3d0f5f08c3f,0x3e121084210842102420484210812046308c6108421f846120c842106420464206c40b8800808408084090800a02408c240d084a7e84093e4f8461ffe93f8c23,0x94d0c7a051c300dd4fffffa1cf4390e49d00719c14390e4390e4a5294d0e831d074b0d14d8c74450741d0741d3e339084213e4210811846121084c107f1fc3f,0x8421084210842134318c7a18c63f8c7f20c842106427c8427c8423880200842008421080259042109b1908420e842106418e8421284253431ebf418c639d284,0x4000800000000000000000300423180230802308023180231802318023180231802318c61004630046310642108421084d0c7a21084d7c7afffff2108421084,0x1800415a802000018490244fc280f0380a038afc23acc20004d50041530415b85b500444208442090847508110824210894a52008423084611802308c611846,0x398e63f8f8080701c0701c0701c07100407ba0f701e078180600000009090292113f0f77d0e1214fc21084350d4292012170020701c1ad438483044e020c6038,0x332a40967d29015922953a48c841e084fe06398080701c0701c07100404c03060180000000c8440ec8d8d1d4610e001c0f23cf07c84ffc84fff7cdf378213f8,0x12a806100c92a48d224a44c4c5954a52e1092c49d80643e90fd300302b5a52b4892917d894f62965529489c24a529d6b490259f49d894cc294ff890952b28610,0x18379d6c3b0ec3b0ec3b1ef5cd6360d7367fff67fff623ff67fe860c6c5b28cef47f67d9f67d8cfb3ec67d96fa19fffd8860c6b4a5294a463c25230a53f1a430,0xbffb72d0b7f90e700014c5964c006400008420080004b2001ca43800029c000100701c183e00303800010003bce002d6b5afff5ac635afff5afff5fffffbd63,0x39ce0380035654a2a8a31b730cc3f9fe7e0014c5fe4c00640000842008000001fc8007290e0000a7010e33801b180ee07c1f00004000ef38000070390a8aa,0xc6318c0338c631ce73e4e7cfce3f8cf9f9cf9c9fff3fc7ff800639ff9300e001c000000000320380e701ce701c0701c07000e00380739ce701c07c80e001c00,0x252fe4c631886318c8318c8318df318c3318d2318d2318c0318c6f10c631ac8318c6da0c631a663186631a46319a6318c631004039c07380e0380e03806310ce,0x1a0000001908819083fa07f1a25f213ff4764890e5ffe4df21be837d06f986691a4621084fa09f791e419304910c471904223242650847508948849490842252,0x653908719c63d8fe71fc63f8cb22fc72f8c0e039294e93a1bce03806420c6420fe31fc636909f6fda368dbf20080f8c1f781e0181e06832020320c8320c81a0,0xff38ce4213f991cfffcb27cfcffc8f38ce7f9c80f907cfff9fe73fce7390e439087210e039c07390e4d68611846519463b8e0187c611ffe318fe3f90e521c73,0x2921121cfc3fc8f3f0e73ffe42009b20f98292113f093ef0bc8323c2423fe40fc2023de00e49821ce738ce71fce3f8cf7fb7e769fff3ffe7f8c7fc60ff39fe7,0x79fe7f91e7f9fe484213e327de479064791e4c91e44848149089f847f187e920489f8461f87e1187ff18463f85a900489b86c8f8781df3e14067ff846398484,0x731c6420c6420ec31fc63690926c9b26c9b221084b0c9f791e419244692f725c8d1b6edbb46d6b5ad236e41908319083f8c7f18fe427fe3fffe3f8c7fc9099,0x843a0e8ea0e7210e7420f294a473180639cc6398c6318c6300e6380e6380e6380e6380c6380c6380c6380c6398c639ce701ce039ce0380e0380e031cc631c07,0x12108421f84616a481226e140781c0501c63e118e61000292012170020701c17380e08026700060e127c1d3809f0709c070040038037080ed3802701c0739ce7,0x80f201e7826018300c00000006420c6420fe31ec63c109f1f303c0c7f0100e0380e0380e0380e20080f0c1ee03c018300c00000012138524227e11ec6149024,0x3a3d335a1e80e0693ad275a3b0ec1ea61d6be3d04bad1430806653834cfe8e02b2452e9291908819083b207b1a3042591dc23031cc040380e0380e0380e03880,0x3fff8de719c6c3b0ec3b0ec3b0ec3b0ec18c6360d9f67d8360d9ff8d8c18ce338d8338d9f38d9f38d8838d9f3a19f1b2c81b06cf8c6c4335ad6b43390871b35a,0xc2308c231a423080411080210040100401006308823788611840308c2408c6408c6988c6188c6908c6688c631840118c4118c7ffce7ffcfa18f47ffcfffff5f,0x812108121084206a4a8484210892048900501207812067520475207e409aa0082a6082a4092a0088841088412108ea102210921210844a52910c211846108c2,0x22e08a25142248845288021004210042a0a225886248842008e29084011482100454848149089f85ff784890a48108421a86a1490890e3e1fe1f80d6a149089,0x46100805afe210962108401080058042509e228965f8a02114a200842109f410b711096248aa210880109e710be21004520840117ff48842488421004200042,0x40380461005e200420084000840f8c7f18c000085f07c1fffc7f1ffe00084010040100401000010800000000000000000000021000411044110441104411842,0x444a7e5148a548d3fa2ff15d5354d53548a22a080258aa2482910468b01d69ad527008400505412c4b12449118821004610327a0a8258962fa4490080010007,0x47108941504b12c444b44d2244013457b90429084290bff3ad694a52b4892913e894ee294d5294a7e270929d252f7a48903d274a5214bc254aca1840242a7e9,0x9249084aa6a9aa6a9f913502415482a9a8124227f45fe2baa6a9aa6a9fd05fa09625888448a22a0b0258bf517d201080217e91fc68b21d69256a448be03fce0,0x4359852304c6108e7138317442b71d61ad427108c6100ee3985f18fe31d5354d53548f3fcff23ca6b5490842108421089ad5242108449124491296a48949089,0xc2451a2cd1a2cada2cada26a5a22240230802008c201da2c9c021068212d624057d8844148821086a1a8442108511044612c55105a6159060985b4182614d66,0x2d684a5280a13042d084c50c201c04180874d08a941096b17e8bfc5626a52d155354d535488c21184288a8230962a893f11f2717e91fc68b71d69ad527108c6,0x2d8042d506010c201c05ad0a429084210b421098d00b410098300042d0c0c108038087e90842d0a4290a0210f4210b42109610284c1334200a429084210b4a1,0x2d0a4280843d0843f0fc210fd22c87e1104c1334200b4410b521104210ac2d08840104c10b421308350a721c07ed0841808487087e90b421086105242908421,0x5f08be2f885f10be217c4117c5f00b22f8042688812352208421685a100881ffda11673ff8bf9c8be1fffe1fffff17fe2f885f093ff2043f688216a4210842d,0x2dfe7f9f1084217c5f17c5f11124489a96a5a96a5adf8bf9163ffc63f8fe3ff10be927fe44e5a2689a2689a210040109ad4fc4d1083910b3917c3fffc2d68be1,0x11fffffffff9fe7ffffffffffffffffffff7fffffbfffc7f1ffbf9fc7f1fe7f9fc7f1fe7fff7fffffffffffffff9ffffffffffffffff7ffbf7ffbf17f2216722,0x3fffffffffd0147fe8fffe808fe80cfe808fe80d901423ffffffffffe1ffc3ffffe80ffeffa0280a03d420210851f0a3e14050140501fa03f4079fff7ffffd08,0x93052d489a949822027e94a539ffd2940529ef121ca44248521498092c20512522a26292a46569526485a9498a129610ffd20fa5243a7ffffedf0ffe1f87e1,0x5212c023080230859a8b29f8807f9c02b523f8d1603afe201de700935aa4ff10be04e529ffc421252212522a26295a54910aa9ffd243a5290a781ca429484c9,0x3fc07c1f07c1f05c0d003e007c1f17e9ca7c5f17d7f5fc56a2ff158002b23f4f8b7cfd1029ac621afe268ae96a6e2aa6a9aa6a9308896a6e200a4200a4214454,0x6db824090240901a06d860ff01f00c17034000000320c8320c97234920008021016ff3fcfdbffff3fffffedbb6edbb6edbb6e0902409024090240bb41f6dbe0,0x14a5655f5280afbd4a22be5288a5288bf514bce14a529462297e229625a14a5280a5194a0297e52961029605294a5294b02ffe507ca729485fd863f8c6dbb46d,0xbffbca5217ea2fd452f385294bf29405280a5214b02c0b2294a0294a02fca52a94a50842288aa5016522940517eb52c8452beb5294a52d4a5c150fab255154a,0x2294a529484297eb297e5194a529605294b0]) (hintWords 512 56 [0x4fa81415a50566b0200ba8d44a34fa7d3e9faba7d3e9f1027d3e9f4fa7ead55502814020a7a3944a2aa2814153502813e9f4fa7d3e20a927d3e9f4fd46a14f,0x10080415f10082bc201008038a0af4aaa0a02287aba2051a8d3e9f4fa7d3e9f4fa7d3e9f4fa7c409f4fa7d3e9f4f882b95b5028146a34fa7d3e9f4f8813e9f,0x99c8e4721c9c84c26130984c1f130e472721309826a2ab2894ca25128ac620105554aa5aa07040a25128840a21008040201058ab4201054ec22713d46c01e,0xb685c2e3ab40ad103b158ec763bb60ead76ab4da2cf66540ad4f65188c4623c3c0f078781e1e0e42e150a85c2c1e0b0e43c138b8f03c160b0582cb20b0e439,0x1389c4ea81309ce6275409c4e27542a04e2739dd04f6f139dad2a8b98984c2713dc84ea8b8aad56a8b85bad8173a0784f700b85c2e740f5bc3d6e1d0782e74,0x3c0f0f0781e5e85977150b459791cde03e1e1cddd5c133a05c2e74138782e273a09c4f7615daeea270b85c4e74138784e2713aa2e4271389c262bb55944ea8,0x1354a6a275badaf826139cc4c263b1d84e27130984e26be8984c2b4460056b3bfdf9622b58ac5637dbe5ec4c2b5389ce82bbd8986231188c4623c1e1e0783c,0x6130906c341a0d068361309068341e28e38938e230f86c28d46a351a8d708160f0d4ec75a99d66c763b1d4ec753a9d86a353a9d706bb470d46a75472ef0581,0x5cae850b9142eb02ba5cae972ba5cae972ba5cae972295d0a050b915a3d708f158ad1e2b478ad1e2b47a751eba47ae51e8f5cae51e8f5cb0d878b61b0984c2,0xc11e4f2793c8cc5678601e05678159e0f079199e0f033159e0f0333c9e056b85c23970b85de2d74b85d62706ba5d2e91cba5dae972ba5cae972ba5cae972ba,0x139284e271309c2cf01309c4c26c6e304c4a130984c261309c94260b3bd1c8e4724456bb5dd52702b4730180bb3c9e714793c9e46679199e46679198cc5479,0xc6a994c923089f222bc8631882b491844e2613294be2b788783c27139284e27131284d8f136384c16])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_3 := [[Y,DU,FF,GZ,IG,IK,JH,KE],[DU,FF,GZ,HL,IK,JH,KE],[AG,DU,FF,GR,IK,JH,KE],[AG,DU,FF,GZ,IK,KC,KE],[AG,DU,FF,GZ,IJ,IK,JH,KE],[Y,AG,DU,FF,GZ,IK,JH,KE],[DU,FF,FP,GZ,IK,JH,KE],[BK,DU,FF,GB,GZ,IK,JH,KE],[P,BK,DU,FF,GZ,IK,JH,KE],[BK,DU,FF,GR,GZ,IK,JH,KE],[C,BK,DU,FF,GZ,IK,JH,KE],[R,BK,DU,FF,GZ,IK,KE],[BK,DU,FF,GZ,IJ,IK,JH,KE],[BK,DU,FF,GZ,IK,JH,KE,KL],[E,BK,DU,FF,GZ,IK,JH,KE],[Y,BK,DU,FF,GZ,IK,JH,KE],[BM,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JV,KE],[BY,DU,FF,GZ,IK,KE],[CC,DU,FF,GZ,IK,JH,KE],[DU,EP,FF,GR,GZ,IK,JH,KE],[DU,FF,GJ,GZ,IK,JH,KE],[DU,FF,GR,GZ,IK,IZ,JH,KE],[DU,FF,GZ,IK,IX,JH,KE],[DU,FF,GG,GZ,IK,JH,KE],[DU,FF,GZ,IK,IP,JH,KE],[N,DU,FF,GR,GZ,IK,JH,KE],[EC,FF,GZ,IK,JH,KE],[DD,FF,GZ,IK,JH,KE],[DU,EM,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JO,KE],[DU,FF,FI,GZ,IK,KE],[DU,FF,FM,GZ,IK,JH,KE],[BO,DU,FF,GR,GZ,IK,JH,KE],[C,BO,DU,FF,GZ,IK,JH,KE],[DU,FF,GP,GZ,IK,JH,KE],[DU,FF,GN,GZ,IK,JH,KE],[ED,FF,GZ,IK,JH,KE],[DC,FF,GZ,IK,JH,KE],[DU,FF,FG,GZ,IK,JH,KE],[BL,DU,FF,GZ,IK,JH,KE],[DU,EX,FF,GZ,IK,IY,JH,KE],[BR,DU,EX,FF,GZ,IK,JH,KE],[DU,EX,FF,GZ,IK,JW,KE],[DU,FF,GZ,IK,JW,KE],[BT,DU,EX,FF,GZ,IK,KE],[BT,DU,FF,GZ,IK,KE],[DU,EX,FF,GB,GZ,IK,JH,KE],[P,DU,EX,FF,GZ,IK,JH,KE],[DU,EX,FF,GR,GZ,IK,JH],[C,DU,EX,FF,GZ,IK,JH],[DU,EX,FF,GZ,IK,KC,KE],[R,DU,EX,FF,GZ,IK,KE],[DU,FF,GB,GZ,IK,JH,KE,KJ],[DU,FF,GW,GZ,IK,JH,KE],[DU,FF,GW,IK,JH,KE],[AY,DU,FF,IK,JH,KE],[R,DU,FF,GZ,IK,KE,KJ],[DU,FF,GT,GZ,IK,JH,KE],[B,DU,FF,GB,GZ,IK,JH,KE],[B,DU,FF,GR,GZ,IK,JH],[B,R,DU,FF,GZ,IK,KE],[DU,EI,FF,GZ,IK,JH,KE],[BW,DU,FF,GB,GZ,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_3 : LevelN true n52_T 8 n52_d8_3 :=
  levelStep_fast (nl := 252) (nx := n52_x7) (hintZip n52_h 5743 (hintWords 32 102 [0x2d48fe345b8ebf8807c9c024d6a93fc42c98451154a10c4217c42144541284b154421092257ce21105f2954250942f88402880510c42a8a02908450144200be2,0x2b9aff35ce7e4fd7e4a8a941096b15a8bfc56630914f8b3440b2b18b2bf89a24b522aa6a9aa6a9008896a6e211842308511504612c023080230855127e23e4e2,0x3f0ffe1dfffbffc1fffc05fc8859c8adfe7f9f6b456f8bfc17c5f10be217c42f8be2f8be01080217c5fce456ffffcffffff8bff17fe2167e227ea4afc5fafeb9,0x2062c0a54c0903c39fff3f0fc10847e1f87ff0fc3f08421ffffffffff0ffe1fefff0fffffffffcff39f87ff0fc21fff7ffeffff1c07ffc27f1c07ffc2701c070,0x129254f584115e5735ac21531ab5682b5057f5342a3a8bf5a9a02842b0842b042210e7210840428421081810814b0ffe00fc3f9142a2a42302c205f960684070,0x2421ae42925a2224c200840108511505212c52a8a49008c2008c211ce2c52388d1603ad35aa64201f07008e2102b0ac3ff10922127fffe455a8a958d57555442,0x25294a12c0a529645280a528705060a92a4a1284b2294b2294a1298a5014b229405294ba2c8a2a50425ac5fa2ff158a494c8554d5354d5200091490b9440a6b,0xb2108022884411c41514212c1500871f0a429084210ca010c941804308483208829104210a8252c950280b008038080b0304320c005094a5294222a4b6094bf,0x212854510a460940508401c040509821904202843f1084110ac110be1108a25142210822108b210802288580e3e11030290842908420882258a42c844610802,0xa3ffcb328ca32cca8407ff2ffef2bfff2d8360feca08421b28b6287f60ffe1b1501b05050fc41089a90b4214e43892421224210842190641086a12064148421,0x3fc294a528525294a5814a5ffca0f944511685894a529645280a5914a0295252948539545517e1f84a1514a82a0a5297e8ffca80fffff954a287ff0fca5fffe3,0x1a5294a5017e5014a429645280a5295415044211445529a15040a2a8b252b2a52bea5015f92d405148a501655a88b5294a5a94bca94a229ea2944529445b04a5,0x4257c4210a82889625092210882388a508942508224884528802f8805148429084028845294a5814a5ffd6521465f94a5297252948579545b04a5ff0a529425,0x300ca1084e09329215283052a01342060a5d94e02ec603052a017420e0994a34a040921f0a21c0ca080ca1f83600818d034001040c104301940011144552922,0x2c8d8d1d44906420ceb23ef7711947f399d913dcd12ccbe8e4912fca79364c8320d337cd2348df765db43b7c74ddf761d2719ce324390a60a87c30faa100c030,0x2345a8eb4d6a93884631848a7c59a205958c44580594b44d4fc4610040118403fc5938043ce472ccad21ca79364d330cd2348cf765d370dd8749c6738c346503,0x4b58ac15aff1584420d6a1f8966597eb5984592d79c63ff5830b590eb152821656bf8bf45fe2b12522aa6a9aa6a911842308511504a12c55127e23e4e2fd23f,0x2d6dc200052d0242d0040d0340168001004cd000c148069f841f785e018020685e1001ad004000016b82d708410a5afbd5acab5964bfac4b58bff29966facab,0x5f1885f10805100a2f8845128ad108421084b108451144218fe71089f1ffe203c4908c2918d3f08fe30b5214fc210842df85ad0b5240913f0b43c0b4280b5a6,0x12d10d2d4fc554d5201080210a22a00461004610b2258aa2488e710e91fc69f100e33804b01d69ad52710802f8842f88428882318a42109b715442f882210d42,0xa9298a1294a5298c530405314053152eca701763012b8650b9a1c140e94805314a6152820005640e8316c63a204312c6b10e8b1c5661116358c421a53f15535,0xa0298a5294a5a953f11f2710e91fc69f280f9380a571ca9ad527294c90e4292e4bf097e32a42908421097e1934b2490a44fca80f0b20a0ad280b22dca6304a6,0x300110820c62110835a87e229a4affca61296b21ce41528231848a0cb9a20a31172b28e851c4a0290b928ca24a4554d52d2e52d4fca54d4a5308a611625a00a6,0x1f37cff39fe736fdbf6fdb36bdb307c1f07c1303c130340d781e0fcc1f78260781e068000000636e64d6b50a18fa3fa8aa51659ffd6212fff298a6c6478fff00,0xc1483e9f841ff8600fc03080400001e1041b0007a424fe424ff39ee736909f6f5b36fdb30100e0380e0380e0380e20080f4c1ee83d307bc0c01a000000fcff3,0x1b06e60df01306c1b03400000090fc2987e1f0c3f38360187c300c02d84213825a0485a00c1a0800300402d8102487c2d8702d8202d87e0d81a00040d000410,0x6db346d98d0340ec8d8d1f6b5004010040100681a04010f00c1300c0f03416403ef000000727c9fe7f9da73dce6dfb7ede366dfb660e83a0e0260e8260681bb,0x5f4a7e2aa6a9aa6a900048a7c5ca205358c445985f4b44d4fc401080210a22a0b2258aa24804610046108e717e91fc68b01d69ad53f100ef380471080318c6d,0x3fd108a2595a210962108422fc42008a217fff5ffff101e2f8842f8842b0442fc44258be110af510be210045f884011442f9042f9c421528214d6bf8bf45fe2b,0x1ad0040000063142026b72d6b7f91ffe3fa5a4211a9185adf8da193435a85ad211adffda4841591a8aa51442314a6065e0016a4687eda80a15ac42140429a842,0x29ffd280a3880b5214fc21405a10b42d0b524091280b4260b4280b5a80b5a8080014b4090b4010340d005a0004013340030520fa50107101f83e0081a140400,0x141485210f032085a15064920489f85a1006414064af864a984c60a4ca4854a0a94a504c6518200994051829765380bb180e14a705cd0e02074a400994a32428,0x80203c8079e098060c01a0000001d91f1a06318ec81fc6868db66f5a868db30200807d00b20080200d035e0182c807de098060781a000000487214e549b055c,0x1a9f880210042144541204b15449008c2008c211ce21d23d8d1603ad35aa7e201c67008e2100642206420ec81ec68690966f5a868db30100e0380e0380e0380e,0xd249024480280f0320a032afc32acc26304d50041530415c065500459453344084b5887458e2b10d29f8aa9aa6a9aa40015903a0c44cd0c21ac621ac621a5a2,0x17f42d735ad66588cb149725996e72c075acee32dce5a4390a7394fc3dff4324853f084210d4350a4cd484cd0b4cd304d5a9829765380bb180e1d8706b5099ce,0xb342d7f42d665896628a5082ccb739677197a72c4b589145afb15ac424d6a93084b1ad6059d625ac48a2d7d8ad6212d62149754d5294ad6b508c25996b58d4b,0x242aa6a9aa6a9308c2c984288a8230962a893930ac8353eb30beb30a4930a49308c6108e713a917468b71d69ad527708463184e3b8e61084b5c9694956b29965,0x22b4d6a988854d99148ba8e8d3e8ca3f9cffe8e6f889665f4724897e5fc9b2641906f9be691a46fbb2eda1dbe3beefbb0e938ce71854a084b589145f62b14929,0x3e3475124190833ac8fbdc25ac42925321553549846164c21184b15449c985359843598524985249846308473896e3ad35aa4ee108c6309c771cc2152825a29d,0xc937d22494b30a53fe24332a53f5a4a1840332a4c917d29314524e30901d389275848f391cb32fc8729e4d934cc3348d237dd974dc3761d2719ce30d1940ec8,0x12b4a5294a54948c294fc690fe0948d49806100c923c6249c61224a4544c5354a52610926143e90fd303082049d2b5a5294ad224a448a253d8a5354a5254a4a2,0x2a9fd05fa096258a5948a22a0be258bf517d201485f00852a0a5412c4b1492d136491004d15ef210a5216291c468bf9d69fd6bf488e711f0214bf211f0710c69,0x3f54d5354d52dfb7edfb7e9ad532fa65f4c9324a5a96a52427f1f26304c10644d6a9f909f27e49263e9aa6a9aa6a996535024154b5a9aa6a9fd17f8aea9aa6a9,0x3fffaff18f563fafab1fc7dff631fafe35fffffffabfcfb11af63ec66b9ac6b1ae6bfffebfffab18febffd7ffc7f1fafe35fffffffbfff7ef5f7efff57ff8fe3,0x17f42d1f47fe85cd6858d685fd085fd085a11f59ceb5fceb3fcff3ffe747d0bf9de742d74a2fa842288a7e88a21764229f4228859d14f9e8b8c56b5ad684217f,0x1a0080000164329425294a52dcb0297e5094a56fca5014a029665288a428d452fc65294aa294a52a4a5294af2975f18fe507cab5ad6bfffff5ac7f5a168f8d08,0x1a1f85a1185ad185adf85a930489b85a1e05a1405adf85ad984000a5a40352168020681a00b5a003420099a00183f483e44fc20ffc3f00c1f0800d6802f0800d,0x2ed1b5a00340db806420c6420fe31fc636909f6fda368dbf07c80fe419064190640d037e407c80f8c1ff83e0183e0680000012120524227e11fc616a481227e1,0x3ffffc7ff954a2ffffffca5f8d4828ca850d5f50c6a1abea1a8a32abe357c6a1908319083b0c7f18c04048120481204880202c307f80f806000000b908d1b6ed,0xc1008c2008c211082c0498c07041902423481c08049480230846423e328ca328caa2a8b61ffe328cbf1ffffffc65528a3f946547c68414a5297e5fbfe328cbf,0xa190c2590ca184033288d237fe2314c94ea58d08241088417c23f8c2220489104210b42d0b440110571203c1482814a5f14a53118c1108421184111846118c2,0x3ff17fe010802163e4c609820c92211a42089817c42f8be2f8be2f89bffb45ffb5a29484297f02f8c729347268884121031f47f435b21a4a5488c230f1806005,0x3e8ffd03421084211f4211ffa11f47c68ffc68423ff1a108ffd08ffd08fa11fffd1f7fd1f4211f4211fffc7f1fdb26fdb26cbff17fe2f886221082f8be2f8be2,0x390b4280b6b90b6b90800135401054c1fa419ca7e107fe1f83e00d6a100000c84156d4011ffe3f8ffff8fe3f8c68423e8fa3e8fa3e8ffffff8fe3ffffffffff,0xa52a7fff9407297e9284bc294a5284b02e4a5014b929405294ba2bca90e429ce53f0ffff0b5214e421084350d4296b40d485a0081a0680350542d490244982d,0x14a5295222a4bfa14bf894a52a4a9294a5c94a0]) (hintWords 512 56 [0x140a1728f1423c506d36e60da6dcbe5b2a351a8d46a351a9d8ea6d3ace8ea763a9d8ea753b0d612351a8d4da6dca0d4ea75c98984c269c89a102633bcb242b,0x15e654b3c15c284cb85c24d70285c6605028142e972ba5cae972ba5cae574285d0a050b915a3d708f15a3d1e8f158a11eb947a3d73935c2e05028140a05028,0xc098266715d598cc7250ac56c625554be2b3c9e45479150ac782b1e0f0f23c1e6687e3f168a8542c1e0f058291e66c56c62c92868802566894c549b15290b,0xcf8984c391307c3e13130984c4a130784d9d256784c59990d0681f2567426260f9286a351a8583c26ce1d4ea260c0604d579f0984c260b8603c18148ac5618,0xd08983018d28984da41356494261385c30180f078304a0c06031a31304ecd582512830180c6883072390603072d089c562b1585c2e981a8d46a353a9d44da0,0x1307c4c391cb319826158af5639d58e755a91304c4c26131d0e8160b898261e0f078562b15df192cad2878e427d412b4f69ad16650341a0983c1ed189b4da2,0x158ad1e8f4ea3c648f5ca3d1eb947a3f60ce0f33968b45a2d19cce5a33968cf5a33f5fae130986a351a898ea753a8d4721809eb42c390feb04c260f85c4c26,0x391cb69b30f5f4e02bd83007faf1f8cc6633198b7542a199e0f078159e0662b19ec8561e5c0cb5c32192e570b95c8c972325c8a763a9190a050325ca3d702b,0xdbed4f279188c45a313c9e4782c1e0ac623c188f0563c3c8f0783c189e478720f0784fb70f0783db60b05afe1eae078e472396d43c1e0f6d0277e0f56c3c72,0xc0cc3e33dc0cc5433198ac6233188cc6633de1b43c6d36eecda1e38ee86a351a8d46a351a8d4da351a8d46a351a8d46a351a8d46ad0dcb43701e098c45479,0xdf07ad95e2b3cf7a8a2522b015d2522a6729188c47e3118ef07e3f188cc6633198cc6231188c46231170c47e31198c4f033188c46633188ac6231])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_4 := [[P,BW,DU,FF,GZ,IK,JH,KE],[R,BW,DU,FF,GZ,IK,KE],[AJ,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JY,KE],[BA,DU,FF,GZ,IK,KE],[BC,DU,FF,GZ,IK,JH,KE],[DU,FF,GB,GR,GZ,IK,JH,KE],[C,DU,FF,GB,GZ,IK,JH,KE],[DU,EV,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JA,JH,KE],[DU,ES,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,IN,JH,KE],[P,DU,FF,GR,GZ,IK,JH,KE],[DU,EL,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JM,KE],[DU,FF,GZ,HD,IK,KE],[DU,FF,GZ,HI,IK,JH,KE],[AI,DU,FF,GZ,IK,JH,KE],[AZ,DU,FF,GZ,IK,JH,KE],[DU,EJ,FF,GZ,IK,JH,KE],[DU,FF,GZ,HA,IK,JH,KE],[AQ,DU,FF,GZ,IK,KE,KM],[DU,FF,GR,GZ,HV,IK,JH,KE],[AC,DU,FF,GR,GZ,IK,JH,KE],[DU,FF,GR,GZ,ID,IK,JH,KE],[AH,DU,FF,GR,GZ,IK,JH,KE],[AH,DU,FF,GZ,IK,JH,KE],[DU,FF,GR,GZ,IK,JB,JH,KE],[AM,DU,FF,GR,GZ,IK,JH,KE],[DU,FF,GR,GZ,IK,JZ,KE],[DU,FF,GZ,IK,JZ,KE],[AR,DU,FF,GR,GZ,IK,KE],[AR,DU,FF,GZ,IK,KE],[DU,FF,GR,GZ,IK,KC,KE],[R,DU,FF,GR,GZ,IK,KE],[DU,FD,FF,GZ,IK,JH,KE],[DU,FA,FF,GZ,IK,JH,KE],[C,R,DU,FF,GZ,IK,KE],[DU,EH,FF,GZ,IK,JH,KE],[AW,DU,FF,GZ,IK,KC,KE],[DU,FF,GQ,GZ,IK,JH,KE],[R,DU,FF,GZ,KC,KE],[CP,DU,FF,GZ,IK,KE],[DU,FF,GQ,GZ,IK,KC,KE],[AU,DU,FF,GZ,IK,KC,KE],[DU,ER,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,IL,JH,KE],[DU,DX,FF,GZ,IK,KE],[R,DU,FF,FK,GZ,IK,KE],[R,DU,ER,FF,GZ,IK,KE],[R,DU,FF,GZ,IK,KE,KF],[R,DU,FF,GZ,IK,IL,KE],[O,DU,FF,GZ,IK,JH,KE],[Q,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,KB,KE],[T,DU,FF,GZ,IK,KE],[DU,FE,FF,GZ,IK,JH,KE],[DU,FF,GX,GZ,IK,JH,KE],[DU,EZ,FF,GZ,IK,JH,KE],[DU,FF,GS,GZ,IK,JH,KE],[DU,FF,GZ,IK,JJ,KE],[DU,FF,GZ,IK,JF,KE],[DU,EQ,FF,GZ,IK,JH,KE],[DU,FF,GC,GZ,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_4 : LevelN true n52_T 8 n52_d8_4 :=
  levelStep_fast (nl := 252) (nx := n52_x7) (hintZip n52_h 6279 (hintWords 32 102 [0xaf3fcaba517ffabf4fd1452d0ffa7cf4f9514fd105528a94952a4a52357d5f4a429506095403080549c25e912522a2629aa4a5514a9024e90161948729800a1,0xa635ca6280a62c8a6300a6318c5014c6714c6595655ffeb2a9451a1032a165294a5f97ff59fe75954729fe7f9fe52ffe842e6519465997fff97fff94632fcef,0x27cdf273eee7bfffbdef7a8421192e4a8417a82b64d9350d4164d2e4a6298c5314d3294a62c8a6298ce739ce739ce715ce2b9ce719c5298d9298c4298c8298c8,0x639fd0344d034591f43c63fcc639bffffa3ef40d0340ec8d8d1f47d084210fb23ef4727c9fe7f9da7fdce7ffffffe7e7fffe7feffb3e7273efe7ffffbbeefbb,0x129f8aa9aa6a9aa442108511504312c551244738bf48fe3458ceb4d6a93885fffc48a7c5ca205758c445b45f4b4444fc4610040118403fc4f3804318c7f18edf,0x1300856184261087e108665087eb09421f8821fa422b0421f8421a8421f8824097e10fc45926e12c8a1148414fc3fb843a7842438454a08535afe2fd17f8ac5f,0x1ce738c6539463180a728c608d3080421187e90848908461087e1086a1086490c9a148c3f093e18402108665087e309421f9424087e1090a1914a1d05e10ae01,0x429214852b2aca14aea94d6b5aa6b54d529ad51946328ca6a94a329aa528c66a8cd518c4518cd5194d519405194d51940518cd518c6329ce739ca739ca7294e,0x63a204312c6b10e8b1c57f1116358c4d125a9155354b4444b5371553548a421484288a80118401184290962a893f11c6710e91fc69f100e33804b19d69ad527,0x32a3294a540ca1aa1254206365468114682146821468020680e0684a0680206818ca739ce729ce72a0a541d0838ce528c63400a728d018a83a09ad15903a0c5b,0x21f141304b4438121f142108084210a22a0046100461086280a02488e710e91fc69f100e33805019e098412710be85214a82a08543aa842509411054210828c6,0x3f0087ea0c021926e10c94148c3fb8438787e2807e980821086a1087e281021f861f106421048138454a0bff1228310e8810c501ac43a40718344480e0310869,0xc5314cd294a6294c6694cd298c4298cd298cd298cd298a0298a0298cd298c6315ce739ce739ce2b9c5739ce314a631805714c608e014c1610861018421f8421,0x1176b6e86b51c9f27f9fe769cf739b6edbb6edbb7edbb64d9364d9364d935ad6ff1fc5a78df313c7f176b6f26b648421192e4a8417a82b5ad6b5ad695ad294c5,0x242580461004610aa24fc47f9c56a47f1a2c675fc403bce0126b549c4290c6318d0340ec8d8d0d1b6edfb6edbb50d4350d4350d4350d6b5af18f1318f16463ef,0x1465014654d4650d465494630146318ca028c6728c61528214d6bf8ad45fe2b6b448a7c5ca205358c445fc4d125a9155354d5354b4444b53710a421484288a82,0x12d1113f1184010046100ff10ce01214852b2aca14ae294d9364a4354d52a4a328c8529465294a54946518ce739ce539ce5394a739ce719ca518d9518c4518c8,0x1ce329463180a728c6122944084b5887458e2b10d29f8aa9aa6a9aa442108511504812c5512447388748f23458ceb4d6a93884842048a0c44a344358c4358c43,0x424214852b2aca14aea94d6b5aa6b54d529aa328cd529465354a5194a319aa3354631146335465014653546535465014633546318ca739ce729ce729ca539ce,0x715b5a2b207418883a204358c4358c4d125a9155354d5354b4444b537109021204288a82409601184011842a893f11c6710e91fc68b19d7f100e338049ad527,0x3ffad47fafe95ad6b51d474ffe95ffebf47d1fad7efa1c67a54e7a9fe7f9eb5f9fe7f8c741d6b51d463a8c75f8ebf1d7ffa9c75d9ea21a283a20421ad6310e8b,0x423fda239fe738ac13c7f1385633ace73fc87a86bf384e779ce7f9ce7f9de701ce43e0e238a5ff9f1f3fc47388e75ac4209fe13fc473fc473fd08a0e9f1fe95,0x3ff38844ffc40f885f3fce7390e7fb0e7e9cecd1fe721c87ffcee01fe239c473ad6139027f88e70098725c473fce7158278fe270ac87584953d4813bce738844,0x42688428882290962cd442204401084211c44ffc5210857108511044312c4213722a885f10442fa842ffc42289453084d1085f1084b10842f84401145f1085f,0x463644610046120463204634c4630c463484630046318c2008c6708c6ffc421344242042ef442f8be290842908425885908be2108c210b38c7fe27604290a42,0x162fac4358d629097ffafea5ac63fac875ffebfbd6242042ce448423a840a4d1350d4364d9644211842308df1184634846118c27384e739ce739ce739ce719c2,0x3eb5fd625fca21afebffcbf2ad7ffffff5ebeb12d62b056bfc56110835a846b5c842591675896b1582b5fe2b0884b5884b5ac750d4210ad6352d7f1ad735ad7f,0x350d43ff8ad6f87ebf8bebf8bff08be217c4288822f8962fd45f0fc5d17c5f17c47f9c5f0c7f10afe7587f5afc3f174ff3fc4710be212d705ae010c2131ad7f,0x37fb0622106360fe21fdb9fffffffef9be6fffffffcff3ffffffdfffbce77fdff7ffff7fddff7de6f9ddf77ddfffdef7bd1068212d62f857f887e2f87ff48421,0x10fb23ef4096b17c4308fe9a86a1ffc5358c435fc431845f10be210c4b15aa2f87e240be240be23fce258ceb0dab5f87e2f9de7f88e217c41a09760fe2108421,0x3ffffd7dffffd5fd63f8d7ffc7f1fac635fffffffef5f7efff57ffffe318c7f18fff18e7f40d1340d1647d1f18ff318e6ffffe8fbd0340d03b23e347d1f42108,0x36a07f6184210d836b203ffd8280d83609ec1f9c2b8c56b5ad76b0feb18c7f1fe31e2c635ffebfcff11af63fc66b9ac6b1ae6b18c6bf8c7f5fe31fac635ffff,0x8923926218c631920338c64ad6b5fd6308fe358461ffd7358c235cc231857f18feb58c6b0dbfff87e147fff407eb3fceb58ceb0dbe7f85e1f9de7f84ff3fecb,0xd549089490894211d421a96a5396a5a96a5a96a526310c9318c6698c631926334c9024c9224c9698c9698c9698c9698c9024c96a4c9318c92112e711ce2388e,0x112ad6b9ad51545655954c621aa6318c631866348d5a98c0a9aa4a9aa831aa831ab331aa331ab2a9aa0a9aa631aa4255ce239c4711c4756a4310c6318d5019c6,0x3ff1fc7f0ffe1fffe3ffc7f1fc3ff87ffffc6308fe118c610843f08c3f187e308c7f18c6118c61b0c28f8c3ffa03ff8c2ff8c2808c230a035212b5212a8423a8,0x4230846118461184633446688c2008c2688c6688c6688c6688c6008c6688c6318427384e739ce739ce739ce71842318c01384630fff18fe31fc6118461f8fff,0x21ffc3ff843ff58c6bff23c8fe031c3ff843fffffffffd7388e038fe1380e0387e031c3bffc3fffc3bffc1fffc04840859c890847508135ad689ad6b5ad6b5a2,0x280b7e808c770ffe148c690ce6198c730ffe1004d304cc148c699867c986631cc3ff866104df3005fd7f5718ad705c39f18fe31c3eb8461f842105ffebfc63f,0x63b4c639fd0344d034591c43c63ecc639bf8fea3ef40d0346ec3fa388421087a1e84846148c699847318521487e19867f087ff08c61fa481227e16fc330ee73,0x3939cde31f6731f07398c737fffc9cf937ce737f5fd7cdf3fffff9bdf3fffff9bdf3fffff7f5fd9edff7cdfd7f5ff7ffb3ece769ee73ecfb3fcff3dede318c7c,0x3f09fff380e0387e031c3bffc3fffc3bffc1fffc06318c6318e731fc63e7fe318fe3f8c631cf9318c639cffffffe318c7398c63f8c7d98c7398c73e7ffc9cf93,0x1ca739ca7294e739ce3394a318c6029ca318731f0631c0709fc701c3e3f8c70ffe0380e10ffffffffff87ff0fc21f78c7f9cc7c1fe031c3f087ffffffff1c063,0x135aa4e21210a429595650a5754a94a525210a92952518d951906528ca3294650d4a928ca31b2a3188a31ac8328ca019465014650d465494633546318ca739ce,0x10815903a0c441d102189635887458e2b1888b1ac6210d29f8aa9aa5a21a5a9f8aa9aa4421085115002308023084812c5512447388748fe34f880719c0258ceb,0x10afa14857d484290a4150857d0afa14ffbffffffff7bffffffff7bffffffeffbfeffbf6f7bfeffbfeffbffffbfeffbfef7fdff7ffff7fdfffdacf10d141d102,0x10a4290a4215f42be8528aa2fc7fb154a2fca840ca844ca828ca82d8a8ffca8f950819505414652d8bf2a3e8415ff1fcaa515ffffd1ff95e547fff2951f4215f,0x2871d3e7a2bea1ffffb7d4a9a91f1abea4286a5595f523ff523e3523f35214352156523ff523e8429ffffe6a57ffffffff5291f47fea7a91f4290aea14852148,0x1141d07f1fc741d3e3fd3f41fc7fb5283ffed418c63fd11f1fd14a7ff41a068b23e87d06719ff4a1cf43fcff3fcff3fcff18e83a22834506318c74b0e881d3e8,0x1635ac6b1ac6b1ad6318ecbfac6318ecb58c6b5a06bfad0818d0b5a06bb23e859ceb7ac6719feb58ceb3fcff3fce81a283a21631d06318e83a2288a1c74f9e88,0x5290908420b291725114c2298a6194a5314a62984e709ce739ce2b9c5739ce314a6c94c2014c2414c6414c6194c5014c5914c6694c6318a0298ce298c842c6b,0x238420382463484630c063806100a46348c23f8c3018e018403ffffe38102487c2880c238202387e0d8121f1c0d00041030410185f00044840845c950828d05,0x11f47d084210fb23ef40c6318c631d863d8c7f18ff318e7318e7f18ff318e7318e7fe73bf18ffb98f639cc639ef9cef7bdea4230a60380c3018e03806030c030,0xcb02ccb1accb928cb6a8cb3194b2116e511ce52d4a5b88e2188a518c65814e5196318c7f18ff318e7f40d1340d1647d1f18ff318e6ffbfe8fbd0340d03b2363,0x1f30524227e127de15906b0909f205e1011ef007247916a22d6b5ad0a5f54b5908b5210a5a94b598c452d4a5296650d4b928ca3180b32c8b32ec8328cbda0ca,0xae23886214a6318c02b8a6324240a56b4fc2bf8c2920489084210afe118c2d490244dc3647c3c0ef9f0a02d5fc235dc242052422439f85791ac39cff21004d9,0x1c93e441088c9485420bd4164424908420b2914a6310a6298a6994a5314a6348a6014c6214c6414c6414c6994c5014c5914c6694c6318a42108e711ce2148e,0x21f0c3e384081240300c0338421383604092170a21c0f2080ce1f8361f81090490890e7e1864700e610c84013401030524227e127fe18107009210205e1041f0,0x11340d1647d0421096413ef24c8323c8f2208f20c8418c841d863d8c7c213e3e707318e7921323cf333c8f3fcf3242109b1937c24c8326c9c2649d224240a604,0x46c88c2008c2408ca408ca008ca188ca908c6688c6318427384e539ce5394a739ce718c2708c63004e118c3211032107640f6347c84b23ff44c639e48442108,0x1231a43ff87e31fc35a840135415305231a7e17fde178c6f0d6a1784157d4017fdff12902165424295d528529094842a4a54b22108c2119481284650c4a118d2,0x908c2918d3f08fe30fd214fc2108435f84750fd240913f0a03c0f0280b6a408eb70ffe1]) (hintWords 512 56 [0x150a84e2b138a82e180c0a0501e14078502814060501e0f0609428140a050c03c9e4f22b158f0782d7a8f37a79150a8f22d160b0521e699e655c016efcd0f4,0x1c8602698130784c180984c2626130e44cf9098987226e0878e0270f8983e390f8983c1e098784c27a18983018e089abf427b8984c260f84c4c2a156f85472,0xf1d386763b7084d1613099f88140a0502816aa05028140b51a8d46a205028140a05aad4663504c72130984c26130604c261309e8c260985c30180989c4e27,0xe4dd2c5478f463861e0f0e42626cae1790988ec5f89a7e5f2b93c8131d4ebc72c87b8c4a4909b0826b9d84b2341a709fa37e2f10ea75130984e1e3989c3ca8,0x1cb5472260f098944a25355aa2613355abce0f3544c266ab55aa26e609872260f0983c264c65f0e26250984c73e68786e371b898e8261bf313226136eb2d86,0x1b8dce6731b9cc6ed71335c4cd713099aed7138ac3e276b85daed76bb5c4dbb136204dc61309e3226e2899fdd01373daa26130783c260fb543cd513355aad5,0x150ab79af150ab142de58b78e27138aa342c16431fe1eeb757a828140a05028e9f483c1ed70783c59cc0a05189c18a794292c9cce7d11b8786e731b8a05037,0x192e974320f0a050285d0a052ba140a05028140c4622a18b006231d830180c0600a84e31188c46231188c454c01889c6231600c4e431600b5802c188c4542a,0x140a04e7213f44942b390ac942b138ac2e2b158ac561e1589c50280984c4c261404c2613140a05028150a05028192e97432192e97428c5ae84e9d140a10828,0x131c84c2a140a050285d0c974325d0c97432192e974ba4ea745028192e974320f0a05028140a1742814ae85028140a05028140a05028140a05028140785028,0x1e0f078791e0f0563c1e0ac79d7149e4782b390704e7213f504e1ce00ace42b0e0af362b138ace4720f89c4e2b15de858171607c2e1716470581715c045626,0x188c45a31188c46227160c46231188c463d7393007ec01f8fc6633198cfb033198cc54333c300f078171e07e78198ac6633158ccf02b3c9e45a79151e4f279,0x391c83e1e0987c3c130f313b21f0f3104c261309c4c261389c56271385c4c26130989426135362b0e834082613130a85a271609c4e2b390c46231188a86231,0x7c3e261304c4c260984ce070379bc3e3987c104e271389c2e1e2506030131307ac61e])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8_5 := [[DU,FF,GY,GZ,IK,JH,KE],[DU,EY,FF,GZ,IK,JH,KE],[DU,FF,GM,GZ,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_5 : LevelN true n52_T 8 n52_d8_5 :=
  levelStep_fast (nl := 252) (nx := n52_x7) (hintZip n52_h 349 (hintWords 32 102 [0x121f8781e7c21f84616a481226e16fc3f0ef9c0a033e7c231cc242052422439e07f91e439cff21004d9070c149ce9b04fc384e43902421c817840779c01390e4,0x151344ca5294a51946044d1244d1b20d13440689a3351a2351a3251a2d51a2632a24245ca8ba2a72944711c43114a318d1029ca34521a0524226c11f06149024,0x2808ebf08ea30fc6148c6908c6118c630d6a1004d5054c148c691847c1846318c35a8461055f5007bdef6318c6245450a8f62a890915462a92952898c454506,0x24230a46348c2318c234852308461184350d423490244a02d09023]) (hintWords 256 64 [0x1326d5d5d5d526134ad5])) n52_cfg n52_l7 n52_len7 rfl (by decide +kernel)
def n52_d8 : List (List Nat) := ((n52_d8_0 ++ (n52_d8_1 ++ n52_d8_2)) ++ (n52_d8_3 ++ (n52_d8_4 ++ n52_d8_5)))
theorem n52_l8 : LevelN true n52_T 8 n52_d8 := (LevelN_append (LevelN_append n52_l8_0 (LevelN_append n52_l8_1 n52_l8_2)) (LevelN_append n52_l8_3 (LevelN_append n52_l8_4 n52_l8_5)))
def n52_x8 := toC16 n52_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len8 : 323 = n52_d8.length := by decide +kernel
def n52_d9 := [[DA,DU,FF,GZ,IK,JH,KE],[DU,FF,FY,GZ,IK,JH,KE],[BF,DU,FF,GZ,IK,JH,KE],[CE,DU,FF,GZ,IK,JH,KE],[DL,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,HW,IK,JH,KE],[AB,DU,FF,GZ,IK,JH,KE],[CI,DU,FF,GZ,IK,JH,KE],[DR,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,IV,JH,KE],[M,DU,FF,GZ,IK,JH,KE],[CL,DU,FF,GZ,IK,JH,KE],[DS,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JH,JU,KE],[DU,FF,GZ,IK,JU,KE],[G,DU,FF,GZ,IK,JH,KE],[CM,DU,FF,GZ,IK,JH,KE],[CM,DU,FF,GZ,IK,KE],[DT,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JH,KE,KI],[A,DU,FF,GZ,IK,JH,KE],[CQ,DU,FF,GZ,IK,JH,KE],[DU,EG,FF,GZ,IK,JH,KE],[DU,FF,GZ,IG,IK,JH,KE],[AG,DU,FF,GZ,IK,JH,KE],[BK,DU,FF,GZ,IK,JH,KE],[DU,EP,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,IZ,JH,KE],[N,DU,FF,GZ,IK,JH,KE],[BO,DU,FF,GZ,IK,JH,KE],[DU,EW,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JH,JX,KE],[H,DU,FF,GZ,IK,JH,KE],[BS,DU,FF,GZ,IK,JH,KE],[DU,EX,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JH,KE,KJ],[B,DU,FF,GZ,IK,JH,KE],[BW,DU,FF,GZ,IK,JH,KE],[DU,FF,GB,GZ,IK,JH,KE],[DU,FF,GZ,IK,JC,JH,KE],[P,DU,FF,GZ,IK,JH,KE],[AL,DU,FF,GZ,IK,JH,KE],[DU,FF,GK,GZ,IK,JH,KE],[DU,FF,GZ,IK,JH,KA,KE],[I,DU,FF,GZ,IK,JH,KE],[AQ,DU,FF,GZ,IK,JH,KE],[DU,FF,GR,GZ,IK,JH,KE],[DU,FF,GZ,IK,JH,KE,KK],[C,DU,FF,GZ,IK,JH,KE],[AW,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,II,IK,JH,KE],[DU,FF,GZ,IK,JH,KC,KE],[DU,FF,GZ,IK,KC,KE],[J,DU,FF,GZ,IK,JH,KE],[R,DU,FF,GZ,IK,JH,KE],[R,DU,FF,GZ,IK,KE],[DU,FF,GZ,IJ,IK,JH,KE],[DU,FF,GZ,IK,JH,KE,KL],[E,DU,FF,GZ,IK,JH,KE],[Y,DU,FF,GZ,IK,JH,KE],[DU,FF,GZ,IK,JE,JH,KE],[DU,FF,GZ,IK,JH,KE,KM],[F,DU,FF,GZ,IK,JH,KE],[K,DU,FF,GZ,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l9 : LevelN true n52_T 9 n52_d9 :=
  levelStep_fast (nl := 323) (nx := n52_x8) (hintZip n52_h 6808 (hintWords 32 102 [0x25ff80c0f9806018060181f37c0620080f23c0fefdf07fc0ffc180481e3781ff03fff13c6fffc4f1bf6f23c6fefc8f1bfff7bc6fffdef1bf2b9af2f1bfe37bc0,0x1f77c1f7581b76c1677c1f77c1f77c1775c1f701c0701c0701c0701c077bc0781e0fbc1f781e078300683ff07c1e07fc0e9088f909ffa3bbea24427d1d9225f,0xe07ddf03880203df07be0f83e0c01a0ff81e0781f2781f2781fb7bfe07f7eff81fff81fff81f6dc176f81ff03de075fd7bfefffdeffbdedfb7edeb5ed7b7ff,0x3e8f83fffbc0ff83ef0601207fc0f83c6f83e6f83e6b0366d82c6f83e6f83e6f82e6b83e6f78dff83a427fe427fffeefbf6909f6f5bf6fdbff8080fb80e0380e,0x1e07b1705fd700000f93c0f93c0fdbddf03fbf77c0ffbc0ffbc0ffb1f0781f07817b83a8ca1f9cffe87fde89665f4764893e5f0180601806018060180678320,0x24d9364d97db76ddbf6b5ad6bf0fc59f8fbf0fc3f17fdef7bb6febc9ad97484ffc84ffffddf7ffb909ffdfb7fdff7f8080701c0701c0701c07100407ba0f741e,0x2e4b83ffb92e0fdaf7b83f6bdee0fdee0fdee0bddbf05c1f05c1eb838fe3dff7fecf7fdefbb7f7bb7f7bb6d7bb6d7bb7f7bb7f76ddb76ddb76ddb7bddad9364d,0x1fbc59ffc7dffc7dfef63fffe3f8ffff8fe2f7bf084ffc84fdbfcdf3f76909fbb6edbb6edb8080701c0701c0701c07100407ba0f701e07817f5eedb8000003ff,0x3c0ffa7fc5c17c781f0781f0781ef036fdbdff7ffef7fdefbfeffbfeefbbefffe3f87e3f8fe1f8c5ef87e1f8fbf1f7e1f87e2febdefec6318c7f1f7ff1f7db1b,0x3eff0ffe7bfcff7dff7fffd2126f2127f9cf739e084fe3b89e1f898080701c0701c0701c07100407a60f3c1e9f81ff3f00c0000003e4f03e4f03f6f4fc0fefd3,0x1e07bc018c63f8fe3f8fe3fdbe3d8ffbf8ec318c63f8c7f18fde1fc63f8fff1dfff1dc7fffc63ffc63f8fff1ffff1fc7ffffe3f8ffffffef18fdf1bfef1ffef,0x632107f18f631e084f8fb81e063f8080701c0701c0701c07100407860f3c1ff3fc3f0300c03e0003c0f93c0f93c0fdbc3f03fbf0fc0ff87fc5c17c781f0781f,0x273fffff9fff39bdf3fffff9fff3fcdff7cfffffdfe7fbf37fdf3ff9ff7fa6ff3fcffbfffffe7fffe7fb7e7b9ff7f9da7ef4fffbcefffcffffcffffcfff78c84,0x3042591dc23031cc040380e0380e0380e03880203c8f02de7cc03060180000007c9e07c9e07ede47c7e07c7e05b1705f1e07c1e07c1e07bc0dcf737cdf3fce7f,0x36fdbfefe7f9fbf36fbbffcfbf7cdf3efe3dffffffffff6fdbffffbf7cdf3effbdffff39f7f5fdb59ffb6dfe7dbcf7bdef7f1fdfbfefdfc642206420ec81ec68,0x1e07bc0dff7fffffffff7fdffffffffbdfffffffffffffbdfffffffffffffeffbffdffdff7fdff7ffefffdb7ff7b7ff7be7dfbe7dfef3dff7ffefdbf6ffbfef,0x2cfe108f7909ffbdfb7bf0427f1cc3f0fc7c040380e0380e0380e03880202de7f9fe03c0f0601807c000781f2781f2781fdf9ff7f81f7f81fc5c17c781f0781f,0x7b1d91f18ed645bb6ed91318e7f40d1646d1b4591340d1647d0f18fb6f3ff6dbfc898c737f5fd47de8d8ec8d8ec8f791b1d91b1d916edd17ed91b4591b4591b,0x3de07fde07f1705f1e07c1e07c1e07bc0fffffb7edfb7edffffffffffffdadfffbfeffbfeffadeffbfeddb76dfedfddad6b5b76ddbffdec7646c7640c631d91b,0x9f193ef23c8323c8f2648f27c84ffc84fff7ddf778213f8ee378fe3e0201c0701c0701c0701de2781ff13dd07ba0f03c0c030000000ff89fb7bbe07f7eef81f,0x1ef03de26c7626c9618c841fc7f27c9f18c841fc63f8c7ffdfff25c9fffffff909ff8fff1fc63fffffcfc9f27fffcff24f9323cff3fc8f3fcff3ff93e4f13fe,0x632107f18f631e084f8fb81e063f8080701c0701c0701c077fc4f13c0f0c1ee83c018300c0000003fe27ede1f81fdf87e07c7e07c7e07f1705f1e07c1e07c1e,0x1ff7bfff213ff7ffeffbdffffc9f27dfffbfef7ffffffffe27c9e27de4fbc8f23c8f23c8f23c9ef12c4dff64b7fe4fffe4fffe4bfee4fffe4fffe4fffff20c84,0x1b96ffedeb50dfb7ed334cd334cd334df6dcd7fb7edf9bedf9acdd9b6db1bedf9bedf9bff6dee6fbb2efa1dffbbeefbb0e6b8ce71be6f3beef1be427fe427fef,0x2f7b82d7b82d7b83f7b83f76ddb76ddb76ddb7bdda0902409024090257f82e0bb6ff6fc1f05be0ff01f07c1f05c170781703400f801f0751947f39ffd1dff51f,0xcd334cd334d7fb6edb9beecbac877f8efbbeebb9ae37dcef9bf9b9bf9b9ac8b9ac8b9bf7b9bf7b9af76fee6f3ae6fbae6e7f9ffffffb7f9fe7ee0ffef7b83ff,0x1204aff6dc1f6fc1f07ec0ffc1f07c18034000001f97c1f97c1696c1b9581f97c1f97c1ffb6f70781f07c1e0711947f39fd91cff1176e5bfbb6ed436edbb4cd,0x24691bf9f9bf9f9bf6fa366fefe8b1bff9fe5735e5f37fe6fbb2efa1dffba6efbb0e938ce71be6f3beef1bf6fdbffffff6ffff66fdbf6d9b66fdbf0481204812,0x1f6b46df8060f83e01ffe0f83e3fffe0681af00c1f183ef07c1e07c1e07de0f8c0f034000001d4651fce67f44ff344b32fa3b244bf29e4d9320c837e7f37fff,0x3e877dee7b86ec3a4e339c6fe7e6fe7e6b2366da2c6ffc7f95cd797cdff9bcef9beef186318fe0f8fe0f8ec0d8f60b0c6318fe31fc63ffc6d1b7edfb4776fc17,0xd0000007fff07fff07edf9ec1fdfe7607ff3fb6e0bb7e0ffc1ff7c1f07fff0780346503ce47f40fe344b32fa3b244872fe4d9320c837ffff8fe691a467bb2e,0x25735e5636ec67bb2eb21df7ba6e1bb0e938ce71ac6f3beef1bf3fcff3fcff39fe736fdbf6fdb36fdb307c1f07c13fffff07e60681bf07c1f983ff07e60ffc1f,0x100401a06fc1f06c1e06c1e06d00df01f07c1f034000000346503ce47640fe344b32b23b2448729e4d93591635be89986691a46fe6c6fe6c6b591f1d8df1d8d6,0x366ded1fdecdfdecdf95cd796cd6b1bced9b6ef1b60fa360fa39f46f88ded1ffffff46c1b07d1f4737c437edfddbb05c1f6b78d437edf810045ac0b0368b7d00,0x2c0f8ec0b36e0bb6c0dd81ff581607ff60781c4651fce7ff4737c44b32fa39244bf2fe4d935be8da2c6f9be691a46fbb2eda1dbe3beefbb0e938ce71bf9d9bf9,0x3eec3a4e37dcef9be6f3beef187647c6818c63b207f1a1a36d9bd6a1a36cc08022df4581640100401a06bc0305900fbc1300c0f034000001f1d81f1d816b23e3,0x1f034000001f4651fce7ff477fd44bf997fe8ec912fcbffcfcdffe50641be6f9a4691bffcfedf46cdfdfd1637fff37fff37e5735e5f37fe6fbb2efa1dffbbee,0x3ff26c7606c1618c841fc7f07c1f18c841fc63f8c7ffddbf05c1fffdad213edfb46d1b7fff83e0f93ffc8320c8320c81a06fc1e07c1e07c80f901f183ff07c03,0x841fd03f8d12f909ffa3b244872ffff9f93e641906f986691a4621084fa09ff93e419304910c471bff2591b36d1637c7f37c7f37e5735e5f37fe6f13e6f93c6,0x3ff6e5bf6fdbf6fdbffff3f07f20c8320c8320681bff83f907fe0ffc1f07c1f03400f801f07ff9b6760de6c0fe7e0fe7e0fb6e0bb7e0ffc1e07c1f0780321103,0x2d79deffffef7ffff3ffff3fdbf3dcffbfced3bdefffffffffe7ffce7ffcff7bfff3ffffffcfffffff3ffff39fff3fdefffcfdffffd3ffffffe73ffe73ffffff,0x63b0c7f18eff1b46dbb6ed1deedbb6e3fdeed9364d9365f6ddb76fdad9364d6b5af18f161e3ef1fef76ddbebbc63c5dadbc9ad97e7f9fe7f9fe73fce77fdff7,0x2e3fffe31fc7ff8fe31fff7bfde31ffe37fde378c6f7deff7fdfff8ffff8fffb0f7fd8edfbdc7ffffffffffffffcffffeff7c6318eedf8eedf8eedb0eedb0c63,0x24d9364d9364d6b5bfc7f169e3fcc4f1fc5dadbc9ad97ef76fef76fed7bddbfb5ef76fef7bddbf6ddbf6ddbebddbfbdda318c6318c7f18fe31dc63f8ed71ffff,0x2c8bdd1f1d91f1d916b73e81a108422681a2c8ba2c8fa3e8b21e31eec87fde898c737deffb23cffbfc847de8e4f93fcff3b4e7f9cdb76ddb76dffffddb7bb64d,0x2edbb6f7b5eedbb6ed9365f6ddb76fdad9364d9364d6b5bfc7f1bbddb76faf6ee37cc7f1fc5dadbc9ad90d0340c631d903f8d1718ed745b96bdee31cfe3b23e3,0x2fdff7fdb779be77fdff7f7bf7bdef6dfdf2dfdf2f7bdbfbe5bfbe5adcb777cb777cf777cb77dcbb7f7bb7f7e5bfbe7ef6bffffffef76ddbfbdbfcdf3edbb6f7,0x63c5918fbd1318f176b6e86b51f1ddbf1ddb6ba3e3bb7e3bb6f76fdb76fdb76faf76fef76f3fcffffffdbfcdf3f7b5ed6bdef7b72f6bdbfdff7bce77fdff6d7,0x3f6fffffffef7fffffffffffffffffffffdbfffdbfffffffbdffffffdffffdffffff1d91f1a06318ec81fc6868db7b5ef76dd0d1b6ed4350d4350d4350d6b5af,0x24d9364d6b5bf25c972788421096193fc27c8325c8d2488d27edffffffffedfffed7bffffbdef6bdaffbfef7bfedfb6fffdfff6ffffffffffffffffffffffedf,0x961ec9b1d89f1fc9f1fc9fffff9f93f9f93c4f93e4f12ff2587725c9618c841fc7725c9f18c841d863f8c77bb6edb93f7bb6ed1b46dbfdb725c9f6b4849364d,0x2edfdeedfdeedbddbf6ddbf6ddbebddbfbdda3210632107f18fe31fef7b93ff1dae3b8c7fcfc84fe479fe7f91e7f9be7e427c84f8c9ff93e4193e4b9324f92f7,0x1e898c73b23cffbfc87fdff47de8fff9ffffffb7f9fe7ff7bddb7bb6edbb6edbb64d9364d9364d936ed6fdbfc7f16fe3fcc7f1fc5eed6fef26b65fbded7bb6d7,0x363dbf6fd8e631cdfc7f5fd7f4681a06318ec8b0edf1fc7647c7647ed646ec3f8c7647fe898c73ba2dfbfec8fa068421089a068b23e8fa2c8b23e878c7bb21ff,0x37fdec7f1ec7f1ec7f1ec7f1ef6318c63b587fb7c7b1dbe3e0c7fbcf63b8ff3f8f7cdf3e398c73f8c7dfcf63d8ff3f8f7cdf3e398c73ff39d78c7ddcfc3d8fd3,0x3afebfbf1ec7f1ec7fdec76b0fe3bcee3dcfe3dcfe3dcfc3dcf63f4f7fdfffffffffffffffff7bfffffffffffff7bfffffffffffff7fdff7bfef7fdff7fdff7f,0x11f7a3e3b23e3b22d646ec3b7ee8bfec8fa2c8fa2c8f3ec8fbfc818c6318c63b7c7b1d87c18fe3e707318e7f18fa3e707318e7fe73af18fbb1bf6f1cc639bf8f,0x3ffffff6fdbfffdad6b7edfb7ff6ffedf1d91f1d90318c76f8ff6f8ec8f8c76b22dfb7ec898c73fa068b23e8fa2c89a068b23e878c7bb23effbec898c737fdff,0x2631cefff8ee3fffe31fc7ff8e631cffff8fe3ffffffffe31ffe3fffe398c73fffc3f8fdffffffffffffffffb7edfb7edffffffffffffdadffffffffffffdadf,0x7f18fffcfc9f27f3921323cff3fc8f3fcff3f2789f278842109f193ef23c8323c8f2648f20c631fc7f1ffe3f8c7f18fff1fedf1ec7fdfc761ffe3f8c7f1ffe3,0x3e499064f93e4c93e4ffc9fb7c7b27f7f1d89ff8fffb92fff93f9f93f9f93c4f93e4f13ff26c7626c9618c841ffe3f8fe4ffc7f18fe31dfff25c9fffc84f8fff,0x637bfeffbfeffffe3b0f63d8ec3ffc7ffdc77ffc7fffc7fffc7e7fc7f7f8632107ff8fe4f8fe31fc63f909f1ffe398c73c90991e7f99e479fe7f921084f8c9f,0x2c8fa3e8b22681a2c8fa3e31fec87fde8b23cffbfc898c737fdff47de818c63ffc7f1fc7f18fe31fc63f8fff1fc63ffc63f8fff1fc63fffffffc63ffc6ffbc6f,0x79df33fc8f3fcf33b2789b278842109b1937c26c8326c9c2649d2587647ec3dd876b206318ec81fc68b23e3f8ec8f8c7f47fe8ba2dfbfec898c73fa06842108,0x96b23e3b13e3b12dfb92ffb13e8b13e8b13c4b13e4f12d626f63d8ec4fd87f1ec9b27c632107f18f631df9b25c9fe7084ffc7cdf07c18fffcec9b27f392133f,0x7f1ec7f1dff71efff1efff1effe1effb1fbffb0ec4b206420ec81fc68f9096b23f6fa2631cf24222c847d089a068b23e821084b209f79264191e47910479376,0xfd87b1d86318c7f18f631fc63f8f9c1f063ffc63f8f9c1fc63eff9cefc63fec7cdf07b18fbbe73bdef7b6b0f7b1fc7b]) (hintWords 1024 51 [0x723f4171d0723f0fb0581e058fa0581f05818058f905c1705817058163e0f73d8f53d0f33c8f13c0ef3b82b0aced0ac163b0eb3a81e3a4e839c183981f39417,0x174341705d0c05c160590b05c1e05c1805c1f0610a05c160582b4250841c2b0ad060ad054101640d020582b0ac2b0ac164041e4002b3fc2b0602b07c2b3f816,0x2709d264952448c1e489210601f480161c91f1d01e4781f060164741705c274711b4682709d194611709d1645514079134481807c1744416440171d10f43817,0x180601805c2b3b42b0613706136079354d0184cd32058724c4171d0724c0274bd2e1c82b4b41705d2c05c1e05c1805c1f0612b4a817059290581705c274a127,0x18431450794450c175094105817078175013f05d3e05c171d0274f42709c2705d3c09c270613b0ac2b0ac160ac170593a0ad390601f0ad380ac270ac1705c18,0x18060271c82753c2709d4e0ac720ac2b0ac185354c0ac270ac1705c180602b0ad4b1c818078720614a061490614809c27061470ac160582b060170601f51818,0x15037c1705c1705d0d05c173b81e0781705c720781f0601705c720795105c170e41e0ac720ac160ac4a0ac1705c4a0ac4a0ad5005c2b0ac741d0df060741d016,0x1500ac1e05c1e0e41705c173781805c1705c160781e0e41e0795d570394f83956c1e0795a5655855c390e5561281e079551284a1283912954129531295205c17,0x1705c260982609972099715c01e05d6f5b81807d6d5b01607d6b07d6a5a56807d6759965591635881f07d615815f05c1705c1705c1705d3f578de5402712827,0x1e6081e05d816001807d7f5f81607c1805c1805c745f41709c175f0175ec2709c1e5e81e09c2709d795e017058170597705d765d41e0ad745cc2705c1705c1e,0x2609826098171d0266318b0982709c2762989099880982b0ad870ad860ac270ac1e05c1705c260981805c2607c1809985098170998405826058170981705d83,0x19c66c27128276681e6659807c180581609c2709c4a09c2705c163bd976599565193649916418f058166381e0798d0601f07c18058160ad5f5482b0ac2b05c17,0x1aa6a44a1284a6a1a7699a505816619735804a1294c4e1a40581e058180581f058e00581605da3689a1680160ad530ac2b408f067c1e0601f3801709c276799d,0x160581605816058180581607c4a05c165341f06018061b20601606018058166c418078186c0186bc18058166b81807c180ad615502b0ac1805c4a129ad6b1ab,0x166f016060166ec16058166e816059b905c1607c1f6e01806016058160601f0e5b70781e07c16059b607c180601705c16078166d41f1281607db4128166cc18,0x1c107c390582b0ac2b0ac2b128161281e0604a05c171284a0601806018701bf128180581605818058160581661d745884a128184e4184b5be0581607816059bd,0x1e099635542b0ac2b40cf105c171284a058177141e0601f711c305c1e078390781f0e416058160ac2b0ac1e0781807dc20781e0781e0781e0781f060390781e,0x167501e079d305816058160781605c166201e5901e1c8721c82609826749d1741cf099ce734160781e0581605816059cc72dca724187201f07dc7061c66341e,0xe1058180581f059dc058160581605ddb0781e7681e7643a05816078165941e0ac2b058160601e07c187601e3841e05c170581e07c160581875c1e75816059d5,0x18a609795c1670e5560e4180612f45418060170610e410fb3cc2609826099df1281e1281e128260784a779dd0e81605816624265d5661284a0794e4ed2e058f2,0x1704c1e79c1f07c18059e60e4170e4390601806018795e406018061e30601807818061e2061e10601f06018775d974dcd0e439060186958f059e00601606018,0x1ee079ed7b0187ac1605c1f07dea04c1304c18061de7381f07c18061a66417107c39459053d1e9078130781f04c1304c18060187a01f058130581f07c1305c13,0x4a1282709c2709c2709c2709c270781e09c270781e0781e07c1809c270584a09c2709c2707df00781807c4a7bc1605c2705c2b060180601304c1309c2755c27,0x1f66342662c260797a078265a01e5681e53d464f5374c1264611705c267d4177d02643d063f0f57cc1f05df20781807df10581709c270781e0781e09c270781e,0x1e078268001e7fc1e0781e079ea791fe7f4267f1fb07826061fa07c2607df9060260781e078267681e079cf0981e079bf6e1b46c9a76819264416099f87dc16,0x1807e040581780c1e3741e079e5079d0079c06a18c07969078721c8721c8180781f060e20781e808160581e05c170781f0601e0781680417078270981e09826,0x20707c1807a0607c1f078161284a1284a06039078e409c2709c2709c4a0e41609c1705c2709c2b09827098260781e0982781427375930982709d5b09c27464e2,0xe307c4a0581e0781f0601e062073901f8141e079ff82a090601f07c181281e079d11284a0601f12818129a1129941d0748213e060741d0741d0740781e0781e,0x1807c17060174681741c173da11840e381c1f83e0e05d3f834170e4390620707c2709c27128390e42705c1709c270ae0c0782709e0b058170601e0784a0781e,0x1e0582684816060266a9a266d96098265a81e5741e0602605c264c52747d1b441083f4f707c1807c1880e0007c1877ddb75dd20601f07c186a59505d8305d72,0x1e0601f0781e07a170781e0781e0781806016078168581e061ab6701705c1f078180601e060180601f062150621406018060260981e0782684c18098260981e,0x21c07c160581f07c1705c1e06018060180601e0781e0781e6b19d5ac1e1c8721c8720781886c1886818060188641806018860160581806017060180781f07818,0x2709c260781609c260981705c2709c2b078180781807c1f098260781e06018098260781e060186b5a3679970982607c394a11c424f8060180781e8741f07c1f,0x4a128260981807e20098261282605826098260781e09c2709c1e09c170601f09c2787c1605c1e07c180e61e079f30e4161284a1284a0781e0601e0982609c27,0x1e0e4260983909826])) n52_cfg n52_l8 n52_len8 rfl (by decide +kernel)
def n52_x9 := toC16 n52_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len9 : 64 = n52_d9.length := by decide +kernel
def n52_d10 := [[DU,FF,GZ,IK,JH,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l10 : LevelN true n52_T 10 n52_d10 :=
  levelStep_fast (nl := 64) (nx := n52_x9) (hintWords 512 56 [0x8ac52271288c421f0e86c32170a84c220f0682c12070280c01fefe7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede,0x8ec72371a8cc622f16]) n52_cfg n52_l9 n52_len9 rfl (by decide +kernel)
def n52_x10 := toC16 n52_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len10 : 1 = n52_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 11 :=
  lowSearch n52_B n52_l10 (by decide +kernel)

def raw : Nat := 9507243888641898453
def wit : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [15, 10]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n52_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 11)
    (by decide +kernel) (by decide +kernel) n52_B n52_L h hlt
end PEqualNP.Outside.V_meta_127857__k13
theorem PEqualNP.Outside.V_meta_127857__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9507243888641898453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9507243888641898453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127857__k13.upper, PEqualNP.Outside.V_meta_127857__k13.lower⟩
