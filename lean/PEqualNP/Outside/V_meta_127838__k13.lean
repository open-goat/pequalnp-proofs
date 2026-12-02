import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127838__k13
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

def A : Nat := 0xaaa0aaa
def B : Nat := 0x44444444
def C : Nat := 0x88888888
def D : Nat := 0xaaaa00aa
def E : Nat := 0xaaaaaaaa
def F : Nat := 0xc0c0c0c0
def G : Nat := 0xcccc0000
def H : Nat := 0xcccccccc
def I : Nat := 0xf0f00000
def J : Nat := 0xf0f0f0f0
def K : Nat := 0xff00ff00
def L : Nat := 0xffff0000
def M : Nat := 0xffffff00
def N : Nat := 0xaaaa0000aaaa
def O : Nat := 0xaaaaaaaaaaaa
def P : Nat := 0xc0c00000c0c0
def Q : Nat := 0xc0c08888c8c8
def R : Nat := 0xcc008888cc88
def S : Nat := 0xcccc00004444
def T : Nat := 0xcccc0000cccc
def U : Nat := 0xcccc8888cccc
def V : Nat := 0xccccaaaaeeee
def X : Nat := 0xcccccccccccc
def Y : Nat := 0xf0f00000f0f0
def Z : Nat := 0xf0f0aaaafafa
def AA : Nat := 0xf0f0c0c0f0f0
def AB : Nat := 0xff000000ff00
def AC : Nat := 0xff00aaaaffaa
def AD : Nat := 0xff00bb00ff00
def AE : Nat := 0xff00ccccff00
def AF : Nat := 0xff00ff00ff00
def AG : Nat := 0xffc00000ffc0
def AH : Nat := 0xffff00000000
def AI : Nat := 0xaa00aa00aa00aa
def AJ : Nat := 0xaa00aaaaaaaaaa
def AK : Nat := 0xc000c000c000c0
def AL : Nat := 0xcc000000cc0000
def AM : Nat := 0xcc00cc00cc00cc
def AN : Nat := 0xcc00cccccccccc
def AO : Nat := 0xcccccc00cccccc
def AP : Nat := 0xf0000000f00000
def AQ : Nat := 0xf000f000f000f0
def AR : Nat := 0xf0f0f000f0f0f0
def AS : Nat := 0xfc00fc00fc00fc
def AT : Nat := 0xff000000ff0000
def AU : Nat := 0xff0000ffff0000
def AV : Nat := 0xff00ff00000000
def AW : Nat := 0xffff0000ffff00
def AX : Nat := 0x300030003000300
def AY : Nat := 0xa000a000a000a00
def AZ : Nat := 0xa0a0a0a0a0a0a0a
def BA : Nat := 0xa0a0a0aaaaaaaaa
def BB : Nat := 0xaaa0aaa0aaa0aaa
def BC : Nat := 0xc0c0c0c0c0c0c0c
def BD : Nat := 0xc0c0c0ccccccccc
def BE : Nat := 0xc0ccccc0c0ccccc
def BF : Nat := 0xc0cccccff0cffcc
def BG : Nat := 0xccc00000ccc0000
def BH : Nat := 0xccc0c0c0ccc0c0c
def BI : Nat := 0xccc0ccc04440444
def BJ : Nat := 0xccc0ccc0ccc0ccc
def BK : Nat := 0xccccccc0ccccccc
def BL : Nat := 0xf000f000f000f00
def BM : Nat := 0xf00ff000f00ff00
def BN : Nat := 0xf0f0000ffff0000
def BO : Nat := 0xfcf00000fcf0000
def BP : Nat := 0xfff000005550000
def BQ : Nat := 0xfff00000fff0000
def BR : Nat := 0xfff0fff00000000
def BS : Nat := 0x2222222222222222
def BT : Nat := 0x22222222aaaaaaaa
def BU : Nat := 0x2222aaaa2222aaaa
def BV : Nat := 0x2222aaaaaaaaaaaa
def BW : Nat := 0x2222ff222222ff22
def BX : Nat := 0x3030303030303030
def BY : Nat := 0x3030f0f03030f0f0
def BZ : Nat := 0x3030f0f0babafafa
def CA : Nat := 0x30f030f030f030f0
def CB : Nat := 0x3232323232323232
def CC : Nat := 0x3300330033003300
def CD : Nat := 0x3300ff003300ff00
def CE : Nat := 0x3300ff00bb00ff00
def CF : Nat := 0x3300ff00bbaaffaa
def CG : Nat := 0x3300ff00ff00ff00
def CH : Nat := 0x3300ff00ffccff00
def CI : Nat := 0x33330000ffff0000
def CJ : Nat := 0x3333ffff00000000
def CK : Nat := 0x3333ffff3300ff00
def CL : Nat := 0x3333ffffcccc0000
def CM : Nat := 0x33ff000033ff0000
def CN : Nat := 0x33ff0000bbff0000
def CO : Nat := 0x33ffffff00cc0000
def CP : Nat := 0x3f003f003f003f00
def CQ : Nat := 0x3f003f00bf00bf00
def CR : Nat := 0x3f00ff003f00ff00
def CS : Nat := 0x3f3f00003f3f0000
def CT : Nat := 0x3f3f0000bfbf0000
def CU : Nat := 0x3f3f0000ff3fff00
def CV : Nat := 0x3f3f3f003f3f3f00
def CW : Nat := 0x3f3f3f3f3f003f00
def CX : Nat := 0x3f3f3f3f3f3f0000
def CY : Nat := 0x3f3fc0c03f3fc0c0
def CZ : Nat := 0x3f3fffff3f00ff00
def DA : Nat := 0x3fff00003fff0000
def DB : Nat := 0x4444444444444444
def DC : Nat := 0x44444444cccccccc
def DD : Nat := 0x44cc000044cc0000
def DE : Nat := 0x44cc44cc44444444
def DF : Nat := 0x44cc44cc44cc44cc
def DG : Nat := 0x44ff44ff44444444
def DH : Nat := 0x4c4c4c4c4c4c4c4c
def DI : Nat := 0x5050505050505050
def DJ : Nat := 0x50f050f050f050f0
def DK : Nat := 0x55550000ffff0000
def DL : Nat := 0x55ff000055ff0000
def DM : Nat := 0x5f005f005f005f00
def DN : Nat := 0x8888000088880000
def DO : Nat := 0x88880000aaaaaaaa
def DP : Nat := 0x8888080888880808
def DQ : Nat := 0x8888888888888888
def DR : Nat := 0x88aa00aa88aa00aa
def DS : Nat := 0x8a8a0a0a8a8a0a0a
def DT : Nat := 0xa000a000a000a000
def DU : Nat := 0xa0a0a0a0a0a0a0a0
def DV : Nat := 0xa0aaa0aaa0aaa0aa
def DW : Nat := 0xa2a2a2a2a2a2a2a2
def DX : Nat := 0xa8a8a8a8a8a8a8a8
def DY : Nat := 0xaa00aa00aa00aa00
def DZ : Nat := 0xaa00aa00aaaaaaaa
def EA : Nat := 0xaaaa0000aaaa0000
def EB : Nat := 0xaaaa0000aaaaaaaa
def EC : Nat := 0xaaaa00aaaaaa00aa
def ED : Nat := 0xaaaa0a0aaaaa0a0a
def EE : Nat := 0xaaaaaaaa00000000
def EF : Nat := 0xaaaaaaaaaaaaaaaa
def EG : Nat := 0xaaaafafaaaaafafa
def EH : Nat := 0xb0b0b0b0b0b0b0b0
def EI : Nat := 0xc000c000c000c000
def EJ : Nat := 0xc000c000c888c888
def EK : Nat := 0xc000ff00c000ff00
def EL : Nat := 0xc0c00000c0c00000
def EM : Nat := 0xc0c00000c0f000f0
def EN : Nat := 0xc0c00000f0c0f000
def EO : Nat := 0xc0c00000ffc0ff00
def EP : Nat := 0xc0c000c0c0c000c0
def EQ : Nat := 0xc0c0c000c0c0c000
def ER : Nat := 0xc0c0c0c000c000c0
def ES : Nat := 0xc0c0c0c040404040
def ET : Nat := 0xc0c0c0c0c000c000
def EU : Nat := 0xc0c0c0c0c0c00000
def EV : Nat := 0xc0c0c0c0c0c0c0c0
def EW : Nat := 0xc0c0c0c0ffc0ffc0
def EX : Nat := 0xc0c0c0c0ffffc0c0
def EY : Nat := 0xc0c0ff00c0c0ff00
def EZ : Nat := 0xc0c0ffc0c0c0ffc0
def FA : Nat := 0xc0c0ffffc000ff00
def FB : Nat := 0xc0ccc0ccc0ccc0cc
def FC : Nat := 0xc0f000f0c0f000f0
def FD : Nat := 0xc0ff0000c0ff0000
def FE : Nat := 0xc0ffc0c0c0ffc0c0
def FF : Nat := 0xc444c444c444c444
def FG : Nat := 0xc4c4c4c444444444
def FH : Nat := 0xcc000000cc000000
def FI : Nat := 0xcc000000cccc0000
def FJ : Nat := 0xcc00cc0044004400
def FK : Nat := 0xcc00cc00cc00cc00
def FL : Nat := 0xcc00cc00cccccccc
def FM : Nat := 0xcc00cccccc00cccc
def FN : Nat := 0xcc0ccc0ccc0ccc0c
def FO : Nat := 0xcc0ccccccc0ccccc
def FP : Nat := 0xcc44cc4444444444
def FQ : Nat := 0xcc44cc44cc44cc44
def FR : Nat := 0xcccc000000000000
def FS : Nat := 0xcccc000000cc0000
def FT : Nat := 0xcccc000044440000
def FU : Nat := 0xcccc0000cc000000
def FV : Nat := 0xcccc0000cccc0000
def FW : Nat := 0xcccc0000cccc8888
def FX : Nat := 0xcccc0000cccccccc
def FY : Nat := 0xcccc0000eeeeaaaa
def FZ : Nat := 0xcccc0000ffccff00
def GA : Nat := 0xcccc00cc44440044
def GB : Nat := 0xcccc00cccccc00cc
def GC : Nat := 0xcccc0c0c44440404
def GD : Nat := 0xcccc0c0ccccc0c0c
def GE : Nat := 0xcccc444444444444
def GF : Nat := 0xcccc4444cccc4444
def GG : Nat := 0xcccccc00cccccc00
def GH : Nat := 0xcccccccc00000000
def GI : Nat := 0xcccccccc0000cccc
def GJ : Nat := 0xcccccccc00cc00cc
def GK : Nat := 0xcccccccc0c0ccccc
def GM : Nat := 0xcccccccc44444444
def GN : Nat := 0xcccccccc88888888
def GO : Nat := 0xcccccccccc00cc00
def GP : Nat := 0xcccccccccccc0000
def GQ : Nat := 0xcccccccccccccccc
def GR : Nat := 0xccccfcfceeeefefe
def GS : Nat := 0xccff00ff88aa00aa
def GT : Nat := 0xccff00ffcccc0000
def GU : Nat := 0xcf00cf00cf00cf00
def GV : Nat := 0xcfcccfcccfcccfcc
def GW : Nat := 0xdcdcdcdcdcdcdcdc
def GX : Nat := 0xe0e0e0e0e0e0e0e0
def GY : Nat := 0xeaeaeaeaeaeaeaea
def GZ : Nat := 0xecececececececec
def HA : Nat := 0xee02ee02ee02ee02
def HB : Nat := 0xeeccaa00eeccaa00
def HC : Nat := 0xeecceecceecceecc
def HD : Nat := 0xeeeeeeeeeeeeeeee
def HE : Nat := 0xf0000000f0000000
def HF : Nat := 0xf0000000faaaaaaa
def HG : Nat := 0xf000f000f000f000
def HH : Nat := 0xf000f000faaafaaa
def HI : Nat := 0xf000f0f0f000f0f0
def HJ : Nat := 0xf030f030f030f030
def HK : Nat := 0xf0c00000f0c00000
def HL : Nat := 0xf0c0f000f0c0f000
def HM : Nat := 0xf0f0000000f00000
def HN : Nat := 0xf0f00000f0000000
def HO : Nat := 0xf0f00000f0f00000
def HP : Nat := 0xf0f000f050500050
def HQ : Nat := 0xf0f000f0f0f000f0
def HR : Nat := 0xf0f03030f0f03030
def HS : Nat := 0xf0f0f000f0f0f000
def HT : Nat := 0xf0f0f0f000000000
def HU : Nat := 0xf0f0f0f00000f0f0
def HV : Nat := 0xf0f0f0f000f000f0
def HW : Nat := 0xf0f0f0f030303030
def HX : Nat := 0xf0f0f0f0c0c00000
def HY : Nat := 0xf0f0f0f0f000f000
def HZ : Nat := 0xf0f0f0f0f0f00000
def IA : Nat := 0xf0f0f0f0f0f0f0f0
def IB : Nat := 0xf0fff0f0f0fff0f0
def IC : Nat := 0xf2f2f2f2f2f2f2f2
def ID : Nat := 0xf3f0f3f0f3f0f3f0
def IE : Nat := 0xf3f33333f3003300
def IF : Nat := 0xf500f500f500f500
def IG : Nat := 0xfaaafaaafaaafaaa
def IH : Nat := 0xfaf0faf0faf0faf0
def II : Nat := 0xfafafafafafafafa
def IJ : Nat := 0xfc00fc00fc00fc00
def IK : Nat := 0xfcccf000fcccf000
def IL : Nat := 0xfcccfcccfcccfccc
def IM : Nat := 0xfcfcfcfcfcfcfcfc
def IN : Nat := 0xff000000ff000000
def IO : Nat := 0xff000000ffff0000
def IP : Nat := 0xff000f00ff000f00
def IQ : Nat := 0xff003f00ff003f00
def IR : Nat := 0xff00ff0000000000
def IS : Nat := 0xff00ff00ff00ff00
def IT : Nat := 0xff00ffc0ff00ffc0
def IU : Nat := 0xff00fff0ff00fff0
def IV : Nat := 0xff0f0000ff0f0000
def IW : Nat := 0xff330000ff330000
def IX : Nat := 0xff3f0000ff3f0000
def IY : Nat := 0xff3fff00ff3fff00
def IZ : Nat := 0xff44ff4444444444
def JA : Nat := 0xff550000ff550000
def JB : Nat := 0xffc00000ffc00000
def JC : Nat := 0xffc0c0c0ffc0c0c0
def JD : Nat := 0xffc0ff00ffc0ff00
def JE : Nat := 0xffc0ffc0ffc0ffc0
def JF : Nat := 0xffccff00ff00ff00
def JG : Nat := 0xffccff00ffccff00
def JH : Nat := 0xffccffccffccffcc
def JI : Nat := 0xfff0ff00fff0ff00
def JJ : Nat := 0xfff0fff0fff0fff0
def JK : Nat := 0xffff000000000000
def JL : Nat := 0xffff000000cc0000
def JM : Nat := 0xffff000000f00000
def JN : Nat := 0xffff000000ff0000
def JO : Nat := 0xffff000033330000
def JP : Nat := 0xffff00003f3f0000
def JQ : Nat := 0xffff000044440000
def JR : Nat := 0xffff000055550000
def JS : Nat := 0xffff0000c0c00000
def JT : Nat := 0xffff0000cc000000
def JU : Nat := 0xffff0000f0000000
def JV : Nat := 0xffff0000ff000000
def JW : Nat := 0xffff0000ffff0000
def JX : Nat := 0xffff0000ffffaaaa
def JY : Nat := 0xffff00f0ffff00f0
def JZ : Nat := 0xffff00ff00000000
def KA : Nat := 0xffff444444444444
def KB : Nat := 0xffffc0c0ffffc0c0
def KC : Nat := 0xfffff000f333f000
def KD : Nat := 0xfffff000fffff000
def KE : Nat := 0xffffff00ff00ff00
def KF : Nat := 0xffffff00ffffff00
def KG : Nat := 0xffffffff00000000
def KH : Nat := 0xffffffff0000aaaa
def KI : Nat := 0xffffffff0000c0c0
def KJ : Nat := 0xffffffff0000cccc
def KK : Nat := 0xffffffff0000f0f0
def KL : Nat := 0xffffffff0000ff00
def KM : Nat := 0xffffffff00aa00aa
def KN : Nat := 0xffffffff00cc00cc
def KO : Nat := 0xffffffff00f000f0
def KP : Nat := 0xffffffff00ff0000
def KQ : Nat := 0xffffffff0aaa0aaa
def KR : Nat := 0xffffffff3f3f0000
def KS : Nat := 0xffffffff44444444
def KT : Nat := 0xffffffff88880808
def KU : Nat := 0xffffffff88888888
def KV : Nat := 0xffffffff8a8a0a0a
def KW : Nat := 0xffffffffaa00aa00
def KX : Nat := 0xffffffffaaaaaaaa
def KY : Nat := 0xffffffffc000c000
def KZ : Nat := 0xffffffffc000ff00
def LA : Nat := 0xffffffffc0c00000
def LB : Nat := 0xffffffffc0c0c0c0
def LC : Nat := 0xffffffffcc00cc00
def LD : Nat := 0xffffffffcccc0000
def LE : Nat := 0xfffffffff0000000
def LF : Nat := 0xfffffffff000f000
def LG : Nat := 0xfffffffff0f00000
def LH : Nat := 0xffffffffff000000
def LI : Nat := 0xffffffffff00ff00
def LJ : Nat := 0xffffffffffff0000
def n0_T : Nat := 0x2c2c2c2c2c2c2c2c
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [4,8,32]
def n0_QM : List Nat := [1,2,16,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 31 3 5 32 0x421 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[GQ,GX],[GW,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 2 = n0_d1.length := by decide +kernel
def n0_d2 := [[GQ,HD,IA],[BS,GQ,IA],[DU,GQ,IA],[DI,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 2) (nx := n0_x1) (hintWords 2 512 [2]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 4 = n0_d2.length := by decide +kernel
def n0_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 4) (nx := n0_x2) (hintWords 4 256 [0xe4]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x2828282828282828
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,32]
def n1_QM : List Nat := [1,2,4,16,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 63 2 6 64 65 0xfff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[DQ,DU],[AZ,BS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 2 = n1_d1.length := by decide +kernel
def n1_d2 := [[DQ,EF,IA],[AZ,EF,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 2) (nx := n1_x1) (hintWords 2 512 [2]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 2) (nx := n1_x2) (hintWords 4 256 [0x6c]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x8a008a008a008a0
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [32,0x80,0x800]
def n2_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0,1,2,3,4]
def n2_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0x9898989898989898
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,16,0x80]
def n3_QM : List Nat := [1,2,4,32,64]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d1 := [[CB,EF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1 : LevelN true n3_T 1 n3_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 1 = n3_d1.length := by decide +kernel
def n3_d2 := [[EF,GQ,II],[BX,EF,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 1) (nx := n3_x1) (hintWords 2 512 [0]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 256 [0x6c]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)
def n4_T : Nat := 0x6a6a6a6a6a6a6a6a
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,8,32,64]
def n4_QM : List Nat := [1,4,16,0x80]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[EF,EV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2 := [[EF,EV,GQ],[EF,EV],[BC,EF,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 512 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 3 = n4_d2.length := by decide +kernel
def n4_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 3) (nx := n4_x2) (hintWords 8 170 [0x5458]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x8780878087808780
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n5_B n3_B n3_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n5_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2]
def n5_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0x2e2e2e2e2e2e2e2e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,32]
def n6_QM : List Nat := [1,16,64,0x80]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d2 := [[EF,GQ,IA]]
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
def n7_T : Nat := 0x2aea2aea2aea2aea
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n7_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0]
def n7_d3 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x2ce02ce02ce02ce0
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n8_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n8_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s2 : SliceProp true n8_R n8_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n8_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s3 : SliceProp true n8_R n8_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n8_B n0_B n0_L (by decide +kernel)
def n8_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n8_s0
  · exact n8_s1
  · exact n8_s2
  · exact n8_s3
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n8_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [1,2,5,0,3,7,6,4]
def n8_d3 := [[EF,EV,FK,IA],[EF,GQ,GU,IA],[BX,EF,FK,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x175]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 3 = n8_d3.length := by decide +kernel
def n8_d4 := [[EF,EV,GQ,IA,IS],[BX,EF,GQ,IA,IS],[EF,FK,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 3) (nx := n8_x3) (hintWords 16 128 [0xa811575755575a91238432]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 3 = n8_d4.length := by decide +kernel
def n8_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l5 : LevelN true n8_T 5 n8_d5 :=
  levelStep_fast (nl := 3) (nx := n8_x4) (hintWords 16 128 [0x1011111a190081111220032232222]) n8_cfg n8_l4 n8_len4 rfl (by decide +kernel)
def n8_x5 := toC16 n8_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len5 : 1 = n8_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 6 :=
  lowSearch n8_B n8_l5 (by decide +kernel)
def n9_T : Nat := 0xacacacacacacacac
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,32,0x80]
def n9_QM : List Nat := [1,2,16,64]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d2 := [[EF,GQ,IA]]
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
def n10_T : Nat := 0xef20ef20ef20ef2
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n10_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n10_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s2 : SliceProp true n10_R n10_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n10_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s3 : SliceProp true n10_R n10_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n10_B n9_B n9_L (by decide +kernel)
def n10_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n10_s0
  · exact n10_s1
  · exact n10_s2
  · exact n10_s3
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(0,[(3,0,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800]
def n10_QM : List Nat := [1,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,2,1,3,6,7,4,5,8,9]
def n10_d3 := [[EF,GQ,IA,IJ],[AS,EF,GQ,IA],[EF,IA,IJ,IM],[AS,EF,IA,IM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 4 = n10_d3.length := by decide +kernel
def n10_d4 := [[EF,GQ,IA,IM,IS],[EF,IA,IM,IS],[BC,EF,IA,IS],[EF,GQ,IA,IS,JH],[CC,EF,GQ,IA,IS],[EF,GQ,IA,IS,JJ],[BL,EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 4) (nx := n10_x3) (hintWords 16 128 [0x98111000dc005411ba03254]) n10_cfg n10_l3 n10_len3 rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 7 = n10_d4.length := by decide +kernel
def n10_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5 : LevelN true n10_T 5 n10_d5 :=
  levelStep_fast (nl := 7) (nx := n10_x4) (hintWords 32 102 [0x201785c06802c02d401084208c421040310840]) n10_cfg n10_l4 n10_len4 rfl (by decide +kernel)
def n10_x5 := toC16 n10_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len5 : 1 = n10_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 6 :=
  lowSearch n10_B n10_l5 (by decide +kernel)
def n11_T : Nat := 0xa8cca8cca8cca8cc
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n11_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d3 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0xaf20af20af20af2
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n12_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n12_s0
  · exact n12_s1
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(1,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,4,5,6,7,9,11],[0,2,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,16,32,64,0x80,0x200,0x800]
def n12_QM : List Nat := [1,4,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,1,2,3]
def n12_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3254]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)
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
def n13_d3 := [[EF,GQ,IA,IS]]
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
def n14_T : Nat := 0x8282828282828282
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,0x80]
def n14_QM : List Nat := [1,4,8,16,32,64]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 63 2 6 64 65 0xfff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[AZ,DQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 1 = n14_d1.length := by decide +kernel
def n14_d2 := [[DQ,EF,IA],[AZ,EF,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 1) (nx := n14_x1) (hintWords 2 512 [0]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 2 = n14_d2.length := by decide +kernel
def n14_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 2) (nx := n14_x2) (hintWords 4 256 [0x6c]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x6e6e6e6e6e6e6e6e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,32,64]
def n15_QM : List Nat := [1,16,0x80]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 7 5 3 8 0x1249 0x7fff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := []
def n15_d1 := [[DW,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1 : LevelN true n15_T 1 n15_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2 := [[DU,EF,GQ],[AZ,EF,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 512 [1]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 256 [0xe4]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)
def n16_T : Nat := 0x6eee6eee6eee6eee
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n16_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3,4]
def n16_d4 := [[EF,GQ,IA,IS]]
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
def n17_T : Nat := 0x3e3e3e3e3e3e3e3e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16,32]
def n17_QM : List Nat := [1,64,0x80]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 7 5 3 8 0x1249 0x7fff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d1 := [[GQ,IC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1 : LevelN true n17_T 1 n17_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 1 = n17_d1.length := by decide +kernel
def n17_d2 := [[GQ,HD,IA],[AZ,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 512 [1]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 2 = n17_d2.length := by decide +kernel
def n17_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 2) (nx := n17_x2) (hintWords 4 256 [0x6c]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
def n18_T : Nat := 0x9890989098909890
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n18_B n3_B n3_L (by decide +kernel)
def n18_Z : List SliceD := [(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n18_s0
  · exact n18_s1
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,1,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[0]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [16,0x80,0x800,0x1000,0x8000]
def n18_QM : List Nat := [1,2,4,8,32,64,0x100,0x200,0x400,0x2000,0x4000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 7 7 2047 5 11 2048 0x100200400801 0x7fffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,1,3,2,4,5,6]
def n18_d3 := [[DQ,HD,IA,IS],[EF,GQ,IC,IS],[EF,EH,GQ,IS],[DX,GQ,IA,IS],[CB,EF,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [3]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 5 = n18_d3.length := by decide +kernel
def n18_d4 := [[DQ,EF,GQ,IA,IS],[EF,GQ,HD,IA,IS],[BS,EF,GQ,IA,IS],[DU,EF,GQ,IA,IS],[EF,GQ,IA,II,IS],[AZ,EF,GQ,IA,IS],[BX,EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 5) (nx := n18_x3) (hintWords 16 128 [0x651001014bf21010e8017701]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 7 = n18_d4.length := by decide +kernel
def n18_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5 : LevelN true n18_T 5 n18_d5 :=
  levelStep_fast (nl := 7) (nx := n18_x4) (hintWords 32 102 [0x200000000000081b39440000020a316a82507]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)
def n19_T : Nat := 0x88fa88fa88fa88fa
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n19_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := []
def n19_d3 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)
def n20_T : Nat := 0x1e1e1e1e1e1e1e1e
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,16]
def n20_QM : List Nat := [1,32,64,0x80]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 15 4 4 16 0x1111 0xffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d1 := [[HD,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1 : LevelN true n20_T 1 n20_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2 := [[EF,HD,IA],[HD,IA],[BS,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2 : LevelN true n20_T 2 n20_d2 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 512 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 3 = n20_d2.length := by decide +kernel
def n20_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 3) (nx := n20_x2) (hintWords 8 170 [0x5458]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x1efa1efa1efa1efa
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n21_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n21_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n21_B n20_B n20_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n21_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,3,2,1]
def n21_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5 : LevelN true n21_T 5 n21_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff40000ffaa010]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)
def n22_T : Nat := 0x1ef21ef21ef21ef2
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n22_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n22_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n22_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s4 : SliceProp true n22_R n22_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n22_B n20_B n20_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,4,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
  · exact n22_s4
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(4,[]),(1,[(1,0,2)]),(2,[(2,1,2)]),(4,[(1,0,1)]),(2,[(0,1,2)]),(0,[]),(4,[(2,0,1)]),(0,[(3,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[1,4,5,6,7,9,10,11,12],[0,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n22_QM : List Nat := [1,4,8,0x100,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,8,3,7,4,6,9,5,10]
def n22_d2 := [[HA,IA,IM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2 : LevelN true n22_T 2 n22_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n22_cfg (LevelN_nil true n22_T 1) rfl rfl (by decide +kernel)
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 1 = n22_d2.length := by decide +kernel
def n22_d3 := [[HD,IA,IJ,IM],[AS,HD,IA,IM],[HD,IA,IL,IS],[GV,HD,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 1) (nx := n22_x2) (hintWords 16 128 [0xb5]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 4 = n22_d3.length := by decide +kernel
def n22_d4 := [[HD,IA,IM,IS],[GQ,HD,HG,IA,IS],[BL,GQ,HD,IA,IS],[BS,CC,IA,IS],[BS,GQ,HG,IA,IS],[BL,BS,GQ,IA,IS],[CC,EF,IA,IM,IS],[EF,GQ,IA,IJ,IM],[EF,GQ,IA,IJ,IS],[EF,GQ,IA,IJ],[AS,EF,GQ,IA,IM],[AX,EF,GQ,IA,IS],[EF,GQ,GU,IA,IS],[EF,GQ,IA,ID,IS],[EF,GQ,IA,IL,IS],[EF,GQ,GV,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 4) (nx := n22_x3) (hintWords 16 128 [0xe7d7c7775b1700a9220e70d66c6b00444444]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 16 = n22_d4.length := by decide +kernel
def n22_d5 := [[GQ,HD,IA,IS],[BS,GQ,IA,IS],[EF,GQ,IA,IM,IS],[BX,EF,GQ,IA,IS],[CC,EF,GQ,IA,IS],[EF,GQ,HG,IA,IS],[BL,EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5 : LevelN true n22_T 5 n22_d5 :=
  levelStep_fast (nl := 16) (nx := n22_x4) (hintWords 32 102 [0x42404010801708c21080280883618ea3a4e400440108401009024000b012094bdc0000000000042528421080080d31982108421084210000300000016000800,0x611860d0846305b4040848084611842139c20c8428105ec00060045c050000006d808068]) n22_cfg n22_l4 n22_len4 rfl (by decide +kernel)
def n22_x5 := toC16 n22_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len5 : 7 = n22_d5.length := by decide +kernel
def n22_d6 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l6 : LevelN true n22_T 6 n22_d6 :=
  levelStep_fast (nl := 7) (nx := n22_x5) (hintWords 32 102 [0x2231c1e0181c068043120481200c42c40]) n22_cfg n22_l5 n22_len5 rfl (by decide +kernel)
def n22_x6 := toC16 n22_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len6 : 1 = n22_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 7 :=
  lowSearch n22_B n22_l6 (by decide +kernel)
def n23_T : Nat := 0x2ace2ace2ace2ace
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n23_B n0_B n0_L (by decide +kernel)
def n23_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,3,6,7,9,11,13],[0,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,64,0x80,0x200,0x800,0x2000]
def n23_QM : List Nat := [1,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0]
def n23_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0x2efe2efe2efe2efe
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n24_B n6_B n6_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n24_s0
  · exact n24_s1
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n24_QM : List Nat := [1,0x100,0x1000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1]
def n24_d3 := [[GQ,HD,IA,IS],[EF,GQ,HG,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 2 = n24_d3.length := by decide +kernel
def n24_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 2) (nx := n24_x3) (hintWords 4 256 [0x72]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0xef00ef00ef00ef0
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n25_B n0_B n0_L (by decide +kernel)
def n25_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n25_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,1,2,3,4]
def n25_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)
def n26_T : Nat := 0x2ee02ee02ee02ee
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n26_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := []
def n26_d3 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)
def n27_T : Nat := 0x2eeff0e02eeff0e
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n27_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaaaaaa,6,[3,4,2,1],true) :=
  mkSlice (w := 1) n27_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n27_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0x44444444,4,[3,4,2],true) :=
  mkSlice (w := 2) n27_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s5 : SliceProp true n27_R n27_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n27_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s6 : SliceProp true n27_R n27_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n27_B n26_B n26_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[3,4,2,1],true),(0x33333333,5,[0,3,2,4],false),(0x44444444,4,[3,4,2],true),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
  · exact n27_s4
  · exact n27_s5
  · exact n27_s6
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(6,[]),(4,[]),(1,[(0,0,1)]),(1,[(3,0,1)]),(3,[]),(1,[]),(4,[(2,0,1)]),(5,[(2,0,1)]),(5,[]),(4,[(0,2,3)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(4,[(2,2,3)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,2,3,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,4,5,6,7,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000]
def n27_QM : List Nat := [1,16,32,64,0x80,0x10000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 15 15 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [2,0,1,6,3,10,7,8,9,11,4,5,14,12,13]
def n27_d4 := [[BW,GQ,IA,IS,JW],[AW,EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 2 = n27_d4.length := by decide +kernel
def n27_d5 := [[BS,GQ,IA,IN,IS,JW],[BS,GQ,IA,IS,JW,KF],[AB,BS,GQ,IA,IS,JW],[AT,BS,GQ,IA,IS,JW],[AT,EF,GQ,IA,IN,IS],[EF,GQ,IA,IN,IS,KF],[AB,AT,EF,GQ,IA,IS],[AT,EF,GQ,IB,IS,JW],[AT,EF,GQ,HI,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5 : LevelN true n27_T 5 n27_d5 :=
  levelStep_fast (nl := 2) (nx := n27_x4) (hintWords 32 102 [0x16a1ba1012d094242603c26]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 9 = n27_d5.length := by decide +kernel
def n27_d6 := [[BS,GQ,IA,IS,JW],[EF,GQ,IA,IN,IS,JW],[EF,GQ,IA,IS,JW,KF],[AB,EF,GQ,IA,IS,JW],[AT,EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6 : LevelN true n27_T 6 n27_d6 :=
  levelStep_fast (nl := 9) (nx := n27_x5) (hintWords 32 102 [0x22118c21000211ce21084228842a28421984209c420419310a859884b5a86a1982609c0703c928c1e9425094250108421084c10a02140000000000000000400,0xaa29c8a4988431dd4a558613182039c02a8842745a2110431884a50841]) n27_cfg n27_l5 n27_len5 rfl (by decide +kernel)
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 5 = n27_d6.length := by decide +kernel
def n27_d7 := [[EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7 : LevelN true n27_T 7 n27_d7 :=
  levelStep_fast (nl := 5) (nx := n27_x6) (hintWords 32 102 [0x2728c14350d4350cc1304c13046130ce0380e0380605002f01cc0]) n27_cfg n27_l6 n27_len6 rfl (by decide +kernel)
def n27_x7 := toC16 n27_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len7 : 1 = n27_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 8 :=
  lowSearch n27_B n27_l7 (by decide +kernel)
def n28_T : Nat := 0x2cf02cf02cf02cf0
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n28_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n28_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n28_B n0_B n0_L (by decide +kernel)
def n28_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(2,0,1)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000]
def n28_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,2,1,4,3,5]
def n28_d3 := [[EF,GQ,IA,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3 : LevelN true n28_T 3 n28_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
def n28_d4 := [[EF,EV,GQ,IA,IS],[EF,GQ,IA,IM,IS],[BC,EF,GQ,IA,IS],[BX,EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 1) (nx := n28_x3) (hintWords 8 170 [0x2282b10c1]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 4 = n28_d4.length := by decide +kernel
def n28_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 4) (nx := n28_x4) (hintWords 16 128 [0x22222222229876200000100000000100]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x2cfc2cfc2cfc2cfc
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n29_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n15_B n15_L (by decide +kernel)
def n29_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,4,[1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n29_s0
  · exact n29_s1
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000]
def n29_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,3]
def n29_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x2fc02fc02fc02fc
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n20_B n20_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n30_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [1,0,2,3]
def n30_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)
def n31_T : Nat := 0x2cec2cec2cec2cec
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n31_B n6_B n6_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n31_s0
  · exact n31_s1
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n31_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [1,0,2,3]
def n31_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x5e50]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)
def n32_T : Nat := 0x2cecfcec2cecfcec
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n32_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n32_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n32_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n32_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n32_B n31_B n31_L (by decide +kernel)
def n32_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[(2,0,1)]),(3,[(2,0,1)]),(4,[(2,0,1)]),(2,[]),(3,[]),(4,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,18,19,21,22,23,26,27,29],[0,1,4,8,9,16,17,20,24,25,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000]
def n32_QM : List Nat := [1,2,16,0x100,0x200,0x10000,0x20000,0x100000,0x1000000,0x2000000,0x10000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 8 8 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [6,1,0,7,5,2,3,4]
def n32_d5 := [[BS,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1b89a249441]) n32_cfg (LevelN_nil true n32_T 4) rfl rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
def n32_d6 := [[EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6 : LevelN true n32_T 6 n32_d6 :=
  levelStep_fast (nl := 1) (nx := n32_x5) (hintWords 16 128 [0x66666677775766665677776666555501010101001051081001]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_x6 := toC16 n32_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len6 : 1 = n32_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 :=
  lowSearch n32_B n32_l6 (by decide +kernel)
def n33_T : Nat := 0xefa0efa0efa0efa
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n17_B n17_L (by decide +kernel)
def n33_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n33_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,1,2,3]
def n33_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0x8888faf88888faf8
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,4,5,6,7,9,11,12,13,14,15,19,23,27,31],[0,1,2,8,10,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n34_QM : List Nat := [1,2,4,0x100,0x400,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d4 := [[EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x2ac02ac02ac02ac0
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n35_B n0_B n0_L (by decide +kernel)
def n35_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n35_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,1,2]
def n35_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)
def n36_T : Nat := 0x1a1a1a1a1a1a1a1a
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,16]
def n36_QM : List Nat := [1,4,32,64,0x80]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 31 3 5 32 0x421 0x7fff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := []
def n36_d1 := [[EF,EH],[GY,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l1 : LevelN true n36_T 1 n36_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n36_cfg (LevelN_nil true n36_T 0) rfl rfl (by decide +kernel)
def n36_x1 := toC16 n36_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len1 : 2 = n36_d1.length := by decide +kernel
def n36_d2 := [[EF,HD,IA],[DB,EF,IA],[EF,EV,IA],[BX,EF,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2 : LevelN true n36_T 2 n36_d2 :=
  levelStep_fast (nl := 2) (nx := n36_x1) (hintWords 2 512 [2]) n36_cfg n36_l1 n36_len1 rfl (by decide +kernel)
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 4 = n36_d2.length := by decide +kernel
def n36_d3 := [[EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 4) (nx := n36_x2) (hintWords 4 256 [0xe4]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)
def n37_T : Nat := 0x1af21af21af21af2
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n37_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n37_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n37_B n36_B n36_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[]),(2,[(2,0,1)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(3,[(3,1,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,4,5,6,7,9,11,12],[0,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,16,32,64,0x80,0x200,0x800,0x1000]
def n37_QM : List Nat := [1,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 11 11 255 8 8 256 0x101010101010101 0xffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [1,0,2,3,9,4,8,5,6,10,7]
def n37_d3 := [[AZ,DJ,GQ,IS],[EF,GQ,HG,IH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 2 = n37_d3.length := by decide +kernel
def n37_d4 := [[AZ,DU,GQ,IA,IS],[DU,EF,GZ,IA,IS],[DH,DU,EF,IA,IS],[DT,EF,GQ,IA,IS],[DM,EF,GQ,IA,IS],[AY,EF,GQ,IA,IS],[EF,GQ,IA,IF,IS],[AZ,DY,GQ,IA,IS],[DY,EF,HC,IA,IS],[DF,DY,EF,IA,IS],[EF,GQ,IA,IH,IS],[DJ,EF,GQ,IA,IS],[DY,EF,GQ,HG,IA],[BB,EF,GQ,IA,IS],[BL,EF,GQ,HG,IA],[DV,EF,GQ,IA,IS],[BL,EF,GV,IA,IS],[BL,EF,FB,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 2) (nx := n37_x3) (hintWords 16 128 [0x9a009c19b21c60b42030350440]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 18 = n37_d4.length := by decide +kernel
def n37_d5 := [[DU,EF,GQ,IA,IS],[AZ,EF,GQ,IA,IS],[DY,EF,GQ,IA,IS],[EF,GQ,HG,IA,IS],[BL,EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5 : LevelN true n37_T 5 n37_d5 :=
  levelStep_fast (nl := 18) (nx := n37_x4) (hintWords 32 102 [0x420038318f60d0430c8842164424a460180570e02e15d0808821904e1086d0ab800a0c63980220c8210ac8188850084031802b0ac217884e0840068c636002b,0x4216459]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 5 = n37_d5.length := by decide +kernel
def n37_d6 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 5) (nx := n37_x5) (hintWords 16 128 [0xf22e30203030121d1c1b0310]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)
def n38_T : Nat := 0x2cc02cc02cc02cc
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n38_B n36_B n36_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,64,0x80,0x200]
def n38_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0,1,2,3,4]
def n38_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)
def n39_T : Nat := 0x2ccff0c02ccff0c
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,2,6),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n39_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n39_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0x44444444,4,[3,4,2],true) :=
  mkSlice (w := 2) n39_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n39_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0x50505050,4,[1,3,4],false) :=
  mkSlice (w := 4) n39_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s5 : SliceProp true n39_R n39_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n39_B n38_B n38_L (by decide +kernel)
def n39_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x44444444,4,[3,4,2],true),(0xf0f0f0f,5,[0,1,3,4],false),(0x50505050,4,[1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
  · exact n39_s5
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[]),(5,[]),(4,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(0,0,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[2,3,8,9,10,11,12,13,14,15,18,19,22,23,25],[0,1,4,5,6,7,16,17,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000]
def n39_QM : List Nat := [1,2,16,32,64,0x80,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 11 11 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [3,0,1,2,4,5,6,7,8,9,10]
def n39_d7 := [[EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7 : LevelN true n39_T 7 n39_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xa44950405050244827260520331431331331031350231321]) n39_cfg (LevelN_nil true n39_T 6) rfl rfl (by decide +kernel)
def n39_x7 := toC16 n39_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len7 : 1 = n39_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 8 :=
  lowSearch n39_B n39_l7 (by decide +kernel)
def n40_T : Nat := 0x2aca2aca2aca2aca
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[2,1,3],true) :=
  mkSlice (w := 1) n40_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n40_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n40_B n9_B n9_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[2,1,3],true),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,3,[1,0,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[1,3,6,7,9,11,13],[0,2,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000]
def n40_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3]
def n40_d4 := [[AM,EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
def n40_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 1) (nx := n40_x4) (hintWords 8 170 [0x40008c2810404da00064b]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)
def n41_T : Nat := 0x2ee22ee22ee22ee2
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n41_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n41_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n41_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n41_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n41_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s5 : SliceProp true n41_R n41_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n41_B n6_B n6_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],true),(0xf0f,3,[3,0,1],false),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
  · exact n41_s5
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,0,2)]),(1,[(2,0,2),(0,0,1)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,0,1)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[2]],[1,5,6,7,9,10,11,13],[0,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000]
def n41_QM : List Nat := [1,4,8,16,0x100,0x1000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 13 13 255 8 8 256 0x101010101010101 0xffffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [1,2,4,3,0,8,9,12,6,7,10,11,5]
def n41_d3 := [[EF,EV,FK,GQ],[AM,EF,EV,GQ],[AM,BC,EF,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xc98]) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 3 = n41_d3.length := by decide +kernel
def n41_d4 := [[EF,EV,GQ,IS],[AM,EF,GQ,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 3) (nx := n41_x3) (hintWords 16 128 [0xfeba3344ed217611]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 2 = n41_d4.length := by decide +kernel
def n41_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5 : LevelN true n41_T 5 n41_d5 :=
  levelStep_fast (nl := 2) (nx := n41_x4) (hintWords 32 102 [0x411046e211e30c0426846420c221040500000]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)
def n42_T : Nat := 0xaeafa0a0aeafa0a
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,1,5),(3,4,12),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n42_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x22222222,4,[2,3,4],true) :=
  mkSlice (w := 1) n42_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n42_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n42_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xff00ff,4,[4,0,1,2],false) :=
  mkSlice (w := 0) n42_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s6 : SliceProp true n42_R n42_T (0x33003300,3,[0,2,4],false) :=
  mkSlice (w := 8) n42_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s7 : SliceProp true n42_R n42_T (0x3333,3,[3,0,2],false) :=
  mkSlice (w := 0) n42_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s8 : SliceProp true n42_R n42_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n42_B n13_B n13_L (by decide +kernel)
def n42_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0x22222222,4,[2,3,4],true),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[4,0,1,2],false),(0x33003300,3,[0,2,4],false),(0x3333,3,[3,0,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
  · exact n42_s6
  · exact n42_s7
  · exact n42_s8
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(6,[]),(7,[]),(0,[(0,0,2)]),(0,[(2,0,3)]),(4,[]),(3,[]),(1,[]),(5,[]),(8,[]),(2,[]),(3,[(0,1,2)]),(2,[(0,1,2)]),(1,[(0,0,1)]),(3,[(2,1,2),(0,1,2)]),(4,[(1,0,2)]),(3,[(0,1,2),(1,0,4)]),(4,[(2,0,2)]),(2,[(0,1,2),(2,0,4)]),(3,[(0,1,2),(2,0,4)]),(0,[(2,0,2)]),(3,[(2,1,2)]),(1,[(2,0,1)]),(2,[(3,1,2)]),(3,[(0,1,3)]),(1,[(0,0,2)]),(0,[(0,0,3)]),(2,[(0,2,3)]),(3,[(2,1,3),(0,1,3)]),(3,[(2,1,3)]),(2,[(2,2,3)]),(1,[(2,0,2)]),(4,[(3,0,3)]),(3,[(2,1,3),(1,0,4)]),(4,[(0,0,3)]),(3,[(2,1,3),(2,0,4)]),(2,[(2,2,3),(2,0,4)]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(2,[(2,1,3)]),(3,[(2,2,3),(3,2,3)]),(3,[(3,2,3)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[1,3,9,11,12,13,14,15,17,19,21,22,23,25,27],[0,2,4,5,6,7,8,10,16,18,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n42_QM : List Nat := [1,4,16,32,64,0x80,0x100,0x400,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 43 43 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [1,5,2,9,8,7,6,0,3,4,13,31,11,29,21,24,20,26,12,30,15,32,22,25,17,34,23,27,10,14,28]
def n42_d3 := [[EF,GQ,HI,HQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
def n42_d4 := [[AT,EF,GQ,HQ,IA],[AB,EF,GQ,HI,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 1) (nx := n42_x3) (hintWords 64 85 [0x1aeb]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 2 = n42_d4.length := by decide +kernel
def n42_d5 := [[AQ,EF,GQ,HG,JW],[EF,GQ,HG,IA,JW,KF],[AT,EF,GQ,HG,IA,JW],[GQ,HG,IA,IG,JW],[BB,GQ,HG,IA,JW],[EF,GQ,HG,IA,JW,KD],[BQ,EF,GQ,HG,IA,JW],[AQ,EF,GQ,IA,IN,JW],[AB,AQ,EF,GQ,IA,JW],[AQ,EF,GQ,IA,JW,JY],[AQ,EF,GQ,IA,IV,JW],[Y,EF,GQ,HO,IS],[EF,GQ,HO,IA,IS,KF],[AB,EF,GQ,HO,IA,IS],[EF,GQ,HO,IA,IS,JI],[BM,EF,GQ,HO,IA,IS],[Y,EF,GQ,IA,IN,IS],[Y,AT,EF,GQ,IA,IS],[Y,EG,GQ,IA,IS],[Y,ED,GQ,IA,IS],[Y,EF,GQ,IA,IS,IU],[Y,EF,GQ,IA,IP,IS],[AR,EF,GQ,IA,IS,JW],[EF,GQ,HS,IA,IS,JW],[EF,GQ,HQ,IA,IS,JW],[AB,AT,EF,GQ,IA],[EF,GQ,HI,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 2) (nx := n42_x4) (hintWords 64 85 [0x97dd08261808109860209c08209c08408924905554104105505520b34b3514542134914482080c30cf3c30cf21034d34f3c82092cd2cd38104820804e0c1041,0xb020440c1046007a41069b01041ac9049049ac92020460490420c604220404605f75f7498a29238a21046892491098207e18207df80924910475f]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 27 = n42_d5.length := by decide +kernel
def n42_d6 := [[EF,GQ,HG,IA,IS,JW],[EF,GQ,HG,IA,JW],[AQ,EF,GQ,IA,IS,JW],[AQ,EF,GQ,IA,JW],[EF,GQ,HO,IA,IS,JW],[EF,GQ,HO,IA,IS],[Y,EF,GQ,IA,IS,JW],[Y,EF,GQ,IA,IS],[EF,GQ,IA,IN,IS,JW],[EF,GQ,IA,IS,JW,KF],[AB,EF,GQ,IA,IS,JW],[AT,EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6 : LevelN true n42_T 6 n42_d6 :=
  levelStep_fast (nl := 27) (nx := n42_x5) (hintZip n42_h 554 (hintWords 32 102 [0x210fc9f207e16314c92821084212494c61148520280a09f47d489290c523e4f902127c010044318884001922488a6118408485200c4300885208721ca429e4c,0x21084217380ed002100420b42d00c030d020eb03e0f803f081c00681005800f83e108020f802e003400380000416002007080300004000c0000a001c0500421,0xa3384210843f17c41f85fb13de208441089e210b62bc6f10c431146e2d8a2fb885ff885f104410844220002189e21085b1084f088c21004510051b88472884f,0x21084216cd6d6ac21084215a5690a4299ad2d5a7e3f8c3f0cd636b47f48feb4fc63f8823f88210b46d18e635cda10ad234cda3190001884500c6630c0738c65,0x3e418c84fffff00042f8c23280633186038ca700c00000400801f1fc1f300000140018000f80a001c1f0084000062f8be417c22108441144030840f88472885f,0xf880007c40f880007c00f880007c01000c0000a001c0507c400087f]) (hintWords 128 73 [0x88f16aa5516238669d4284f0e137589933b65052a580fdb3e7af1db674e5b386ed9ab456cd92b62c15af5cb562b])) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 12 = n42_d6.length := by decide +kernel
def n42_d7 := [[EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7 : LevelN true n42_T 7 n42_d7 :=
  levelStep_fast (nl := 12) (nx := n42_x6) (hintWords 64 85 [0xdb5d33172c45c2f16eb45b2b1861c628718a1c61871861452871c01c01c01c01c01402870061c0]) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_x7 := toC16 n42_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len7 : 1 = n42_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 8 :=
  lowSearch n42_B n42_l7 (by decide +kernel)
def n43_T : Nat := 0xefe0efe0efe0efe
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n43_B n6_B n6_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n43_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0]
def n43_d3 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 4 :=
  lowSearch n43_B n43_l3 (by decide +kernel)
def n44_T : Nat := 0x2eea2eea2eea2eea
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n44_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n44_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n44_B n6_B n6_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n44_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,1,2,3]
def n44_d4 := [[EF,GQ,HG,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
def n44_d5 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5 : LevelN true n44_T 5 n44_d5 :=
  levelStep_fast (nl := 1) (nx := n44_x4) (hintWords 8 170 [0x28c01200024069364b000]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)
def n45_T : Nat := 0x3eee3eee3eee3eee
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n45_B n17_B n17_L (by decide +kernel)
def n45_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n45_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,2]
def n45_d4 := [[EF,GQ,IA,IS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)
def n46_T : Nat := 0xefafeaa0efafeaa
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n46_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xcccccccc,5,[0,3,2,4],false) :=
  mkSlice (w := 2) n46_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n46_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n46_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n46_B n33_B n33_L (by decide +kernel)
def n46_Z : List SliceD := [(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[0,3,2,4],false),(0x30303030,4,[0,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(4,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,3,5,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,2,4,6,8,16,18,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,32,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n46_QM : List Nat := [1,4,16,64,0x100,0x10000,0x40000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 6 6 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [0,5,2,1,3,4]
def n46_d6 := [[EF,GQ,IA,IS,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6 : LevelN true n46_T 6 n46_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x34db6d55128000025008002db612d2490000]) n46_cfg (LevelN_nil true n46_T 5) rfl rfl (by decide +kernel)
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 1 = n46_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 :=
  lowSearch n46_B n46_l6 (by decide +kernel)
def n47_T : Nat := 0x3f3fc0ff3888c0c8
def n47_R : List Nat := [0,1,2,3,4,5]
def n47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,3,11),(4,6,22),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xcccccccccccccccc,8,[0,5,3,2,4],false) :=
  mkSlice (w := 2) n47_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xff00ff00ff00ff,7,[0,5,1,2,4],false) :=
  mkSlice (w := 0) n47_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xffff0000ffff,5,[1,2,5,0,3],false) :=
  mkSlice (w := 0) n47_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0x5555555500000000,5,[1,2,4,3],true) :=
  mkSlice (w := 32) n47_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0x2222222222222222,4,[4,5,2,3],false) :=
  mkSlice (w := 1) n47_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s5 : SliceProp true n47_R n47_T (0x4444444444444444,5,[5,3,2,4],false) :=
  mkSlice (w := 2) n47_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s6 : SliceProp true n47_R n47_T (0x8888888888888888,6,[2,4,3,5],true) :=
  mkSlice (w := 3) n47_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s7 : SliceProp true n47_R n47_T (0x5050505050505050,6,[5,3,1,4],false) :=
  mkSlice (w := 4) n47_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s8 : SliceProp true n47_R n47_T (0xa0a0a0a0a0a0a0a0,7,[5,3,1,4],false) :=
  mkSlice (w := 5) n47_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s9 : SliceProp true n47_R n47_T (0x55005500550055,4,[5,1,2,4],false) :=
  mkSlice (w := 0) n47_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s10 : SliceProp true n47_R n47_T (0xaa00aa00aa00aa,5,[1,5,2,4],false) :=
  mkSlice (w := 1) n47_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s11 : SliceProp true n47_R n47_T (0x5500550055005500,6,[5,2,4,1],false) :=
  mkSlice (w := 8) n47_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s12 : SliceProp true n47_R n47_T (0xaaaa0000aaaa,4,[1,2,5,3],false) :=
  mkSlice (w := 1) n47_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s13 : SliceProp true n47_R n47_T (0x5555000055550000,4,[5,3,2,1],false) :=
  mkSlice (w := 16) n47_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s14 : SliceProp true n47_R n47_T (0xaaaa0000aaaa0000,6,[5,3,1,2],false) :=
  mkSlice (w := 17) n47_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s15 : SliceProp true n47_R n47_T (0x55555555,5,[2,3,1,4],false) :=
  mkSlice (w := 0) n47_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s16 : SliceProp true n47_R n47_T (0xaaaaaaaa00000000,5,[1,2,4,3],true) :=
  mkSlice (w := 33) n47_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s17 : SliceProp true n47_R n47_T (0xc3c3c3c3c3c3c3c3,8,[0,5,3,1,4],false) :=
  mkEqSlice (src := 1) (dst := 2) n47_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s18 : SliceProp true n47_R n47_T (0x1010101010101010,3,[4,5,3],false) :=
  mkSlice (w := 4) n47_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s19 : SliceProp true n47_R n47_T (0xcc33cc33cc33cc33,8,[5,0,1,2,4],false) :=
  mkEqSlice (src := 1) (dst := 3) n47_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s20 : SliceProp true n47_R n47_T (0xcc00cc00cc00cc,5,[0,5,2,4],false) :=
  mkSlice (w := 2) n47_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s21 : SliceProp true n47_R n47_T (0xcc00cc00cc00cc00,5,[0,5,2,4],false) :=
  mkSlice (w := 10) n47_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s22 : SliceProp true n47_R n47_T (0xcccc0000cccc0000,4,[0,5,3,2],false) :=
  mkSlice (w := 18) n47_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s23 : SliceProp true n47_R n47_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n47_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s24 : SliceProp true n47_R n47_T (0x4444444400000000,4,[2,4,3],true) :=
  mkSlice (w := 34) n47_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s25 : SliceProp true n47_R n47_T (0xf000f000f000f0,5,[0,5,1,4],false) :=
  mkSlice (w := 4) n47_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s26 : SliceProp true n47_R n47_T (0xf0f00000f0f00000,5,[0,3,5,1],false) :=
  mkSlice (w := 20) n47_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s27 : SliceProp true n47_R n47_T (0xf0f0f0f0,6,[0,3,1,4],false) :=
  mkSlice (w := 4) n47_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s28 : SliceProp true n47_R n47_T (0x5050505000000000,4,[1,4,3],true) :=
  mkSlice (w := 36) n47_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s29 : SliceProp true n47_R n47_T (0xff0000ffff0000ff,7,[5,0,2,1,3],false) :=
  mkEqSlice (src := 3) (dst := 4) n47_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s30 : SliceProp true n47_R n47_T (0xff000000ff0000,5,[0,5,1,2],false) :=
  mkSlice (w := 16) n47_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s31 : SliceProp true n47_R n47_T (0xff000000ff000000,5,[5,0,2,1],false) :=
  mkSlice (w := 24) n47_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s32 : SliceProp true n47_R n47_T (0x5500550000000000,4,[4,1,2],false) :=
  mkSlice (w := 40) n47_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s33 : SliceProp true n47_R n47_T (0xffff0000,5,[0,2,3,1],false) :=
  mkSlice (w := 16) n47_B n35_B n35_L (by decide +kernel)
def n47_Z : List SliceD := [(0xcccccccccccccccc,8,[0,5,3,2,4],false),(0xff00ff00ff00ff,7,[0,5,1,2,4],false),(0xffff0000ffff,5,[1,2,5,0,3],false),(0x5555555500000000,5,[1,2,4,3],true),(0x2222222222222222,4,[4,5,2,3],false),(0x4444444444444444,5,[5,3,2,4],false),(0x8888888888888888,6,[2,4,3,5],true),(0x5050505050505050,6,[5,3,1,4],false),(0xa0a0a0a0a0a0a0a0,7,[5,3,1,4],false),(0x55005500550055,4,[5,1,2,4],false),(0xaa00aa00aa00aa,5,[1,5,2,4],false),(0x5500550055005500,6,[5,2,4,1],false),(0xaaaa0000aaaa,4,[1,2,5,3],false),(0x5555000055550000,4,[5,3,2,1],false),(0xaaaa0000aaaa0000,6,[5,3,1,2],false),(0x55555555,5,[2,3,1,4],false),(0xaaaaaaaa00000000,5,[1,2,4,3],true),(0xc3c3c3c3c3c3c3c3,8,[0,5,3,1,4],false),(0x1010101010101010,3,[4,5,3],false),(0xcc33cc33cc33cc33,8,[5,0,1,2,4],false),(0xcc00cc00cc00cc,5,[0,5,2,4],false),(0xcc00cc00cc00cc00,5,[0,5,2,4],false),(0xcccc0000cccc0000,4,[0,5,3,2],false),(0xcccccccc,5,[0,2,3,4],false),(0x4444444400000000,4,[2,4,3],true),(0xf000f000f000f0,5,[0,5,1,4],false),(0xf0f00000f0f00000,5,[0,3,5,1],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0x5050505000000000,4,[1,4,3],true),(0xff0000ffff0000ff,7,[5,0,2,1,3],false),(0xff000000ff0000,5,[0,5,1,2],false),(0xff000000ff000000,5,[5,0,2,1],false),(0x5500550000000000,4,[4,1,2],false),(0xffff0000,5,[0,2,3,1],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
  · exact n47_s5
  · exact n47_s6
  · exact n47_s7
  · exact n47_s8
  · exact n47_s9
  · exact n47_s10
  · exact n47_s11
  · exact n47_s12
  · exact n47_s13
  · exact n47_s14
  · exact n47_s15
  · exact n47_s16
  · exact n47_s17
  · exact n47_s18
  · exact n47_s19
  · exact n47_s20
  · exact n47_s21
  · exact n47_s22
  · exact n47_s23
  · exact n47_s24
  · exact n47_s25
  · exact n47_s26
  · exact n47_s27
  · exact n47_s28
  · exact n47_s29
  · exact n47_s30
  · exact n47_s31
  · exact n47_s32
  · exact n47_s33
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(12,[]),(15,[]),(10,[]),(2,[]),(18,[]),(22,[]),(6,[]),(14,[]),(7,[]),(25,[]),(5,[]),(31,[]),(26,[]),(3,[]),(30,[]),(33,[]),(0,[]),(8,[]),(0,[(2,0,1)]),(28,[]),(32,[]),(11,[]),(19,[]),(27,[]),(1,[]),(16,[]),(24,[]),(23,[]),(21,[(1,0,1)]),(3,[(0,0,1)]),(15,[(0,0,2)]),(32,[(0,1,2)]),(20,[(1,0,1)]),(28,[(3,0,2)]),(6,[(2,0,1)]),(27,[(0,0,2)]),(6,[(0,0,1)]),(15,[(0,0,2),(0,0,1)]),(9,[(0,1,2)]),(15,[(0,0,2),(0,0,3)]),(28,[(3,1,2)]),(33,[(0,0,3)]),(15,[(0,0,1)]),(15,[(0,0,3)]),(33,[(3,0,3)]),(31,[(0,1,3),(1,0,4)]),(15,[(2,0,3)]),(13,[]),(15,[(0,1,3)]),(21,[]),(25,[(0,0,2)]),(26,[(0,0,3)]),(14,[(0,2,3)]),(11,[(0,1,3)]),(20,[]),(6,[(3,0,2)]),(7,[(2,1,2)]),(0,[(2,3,4)]),(7,[(3,2,3)]),(21,[(1,1,2)]),(20,[(0,2,3)]),(0,[(0,3,4)]),(20,[(2,2,3)]),(6,[(1,0,1)]),(7,[(1,2,3)]),(30,[(0,0,2),(0,2,3)]),(16,[(0,0,1)]),(6,[(3,0,1)]),(6,[(0,0,2)]),(10,[(0,0,2)]),(30,[(0,2,3),(0,0,2)]),(7,[(3,1,3)]),(11,[(3,1,2),(0,1,3)]),(11,[(0,1,2),(0,1,3)]),(11,[(0,1,3),(0,1,2)]),(7,[(0,1,3)]),(7,[(2,1,3)]),(6,[(0,1,2)]),(6,[(3,1,2)]),(30,[(0,0,2)]),(31,[(0,1,3)]),(7,[(2,0,1)]),(11,[(0,1,2)]),(10,[(0,2,3)]),(10,[(2,2,3)]),(11,[(0,0,2)]),(20,[(2,0,1)]),(8,[(0,1,3)]),(25,[(3,0,2),(1,1,4)]),(21,[(2,0,1)]),(3,[(1,2,3)]),(5,[(2,1,3)]),(3,[(3,2,3)]),(25,[(3,0,2)]),(30,[(3,0,2)]),(8,[(3,1,3)]),(31,[(3,1,3)]),(27,[(3,0,2)]),(8,[(1,0,1)]),(14,[(1,0,1)]),(8,[(3,0,1)]),(14,[(3,0,1)]),(14,[(2,0,1)]),(16,[(1,2,3)]),(16,[(3,2,3)]),(8,[(3,0,3)]),(10,[(0,0,3)]),(14,[(1,1,2)]),(11,[(0,2,3)]),(8,[(0,1,2)]),(26,[(1,0,2)]),(30,[(1,0,1)]),(25,[(1,0,1)]),(30,[(2,0,1)]),(4,[]),(8,[(3,1,2)]),(31,[(1,0,1)]),(31,[(3,0,1)]),(27,[(3,1,2)]),(14,[(3,1,2)]),(8,[(0,2,3)]),(27,[(0,2,3)]),(10,[(2,0,3)]),(8,[(0,1,3),(0,2,3)]),(30,[(1,0,1),(0,2,4)]),(27,[(3,1,3)]),(14,[(0,0,2)]),(11,[(3,2,3)]),(14,[(2,0,2)]),(26,[(2,0,2)]),(1,[(2,0,1)]),(5,[(2,1,2)]),(0,[(2,0,1),(0,3,4)]),(27,[(2,1,2)]),(5,[(1,0,2)]),(27,[(3,2,3)]),(0,[(3,3,4),(2,0,1)]),(25,[(2,0,1)]),(0,[(0,3,4),(2,0,1)]),(14,[(3,2,3)]),(27,[(1,0,1)]),(25,[(2,0,1),(2,3,4)]),(19,[(2,2,3)]),(24,[(1,0,2)]),(27,[(0,1,2)]),(6,[(1,0,2)]),(8,[(1,1,2)]),(25,[(2,2,3)]),(27,[(1,1,2)]),(3,[(0,0,1),(1,3,4)]),(26,[(1,1,2)]),(24,[(1,0,2),(3,1,3)]),(14,[(0,2,3),(0,1,3)]),(30,[(0,2,3)]),(28,[(1,0,2)]),(28,[(1,0,2),(3,1,3)]),(8,[(1,1,2),(0,3,4)]),(25,[(0,2,3)]),(27,[(1,1,2),(0,3,4)]),(8,[(2,1,2)]),(24,[(3,0,2)]),(0,[(3,3,4)]),(0,[(0,3,4),(1,3,4)]),(0,[(1,3,4)]),(0,[(0,3,4),(3,3,4)]),(8,[(3,2,3)]),(0,[(3,3,4),(0,3,4)]),(3,[(0,0,1),(1,2,3)]),(24,[(1,1,2)]),(33,[(0,1,2)]),(28,[(1,1,2)]),(26,[(2,1,2)]),(10,[(0,1,2)]),(30,[(0,1,3)]),(11,[(2,2,3)]),(8,[(3,1,2),(2,3,4)]),(8,[(0,2,3),(1,1,4)]),(17,[(2,3,4)]),(8,[(0,2,3),(0,1,3)]),(19,[(2,2,4)]),(26,[(2,0,1)]),(8,[(1,0,1),(0,2,3)]),(26,[(3,1,2)]),(14,[(3,1,3)]),(8,[(0,2,3),(1,0,1)]),(14,[(3,0,3)]),(27,[(0,1,3)]),(14,[(3,0,2)]),(14,[(0,1,3),(1,0,4)]),(31,[(1,0,2)]),(8,[(2,0,1)]),(14,[(0,1,3)]),(33,[(2,1,2)]),(8,[(2,2,3)]),(8,[(2,2,3),(0,1,3)]),(27,[(2,2,3)]),(17,[(0,3,4)]),(27,[(2,1,3)]),(14,[(3,0,1),(2,3,4)]),(29,[]),(14,[(1,0,1),(0,3,4)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[3,6,7,14,15,19,23,27,28,29,32,33,34,35,36,37,38,39,46,47,48,49,50,51,52,53,56,57,58,59,60,61],[0,1,2,4,5,8,9,10,11,12,13,16,17,18,20,21,22,24,25,26,30,31,40,41,42,43,44,45,54,55,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [8,64,0x80,0x4000,0x8000,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n47_QM : List Nat := [1,2,4,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x40000000,0x80000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x40000000000000,0x80000000000000,0x4000000000000000,0x8000000000000000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 202 202 4294967295 32 32 4294967296 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [5,2,3,4,14,16,10,13,1,6,15,0,55,20,12,8,28,11,9,27,21,24,30,26,7,0x82,51,22,45,50,0x72]
def n47_d4 := [[J,EV,IQ,JW,KU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
def n47_d5 := [[J,EL,EV,IS,JW,KU],[EV,HO,IS,KB,KG,KU],[J,EV,IS,JW,KB,KU],[EV,IA,IQ,JW,KG,KU],[J,P,EV,IS,JW,KU],[CS,EV,HO,IS,KG,KU],[J,CS,EV,IS,JW,KU],[BQ,EV,IS,JW,KG,KU],[EV,HO,IN,IS,KG,KU],[AB,EV,HO,IS,KG,KU],[EV,HQ,IS,JW,KG,KU],[DA,DQ,EV,HO,IS,KG],[DQ,EL,EV,IS,JW,LF],[DQ,EL,IA,IS,JC,KG],[J,DQ,EV,IQ,JW,KG],[CS,DQ,EV,IS,JW,LF],[DQ,EV,HO,IS,JC,KG],[DQ,EV,EZ,HO,IS,KG],[GC,GQ,IA,IN,IS,KG],[E,GQ,HO,IS,KB,LB],[BZ,GQ,IA,IN,IS,KG],[AB,BZ,GQ,IA,IS,KG],[Q,GQ,IA,IN,IS,KG],[AG,EF,EV,GQ,LF],[CV,EF,EV,GQ,JW,LF],[AB,BY,EF,GQ,HY,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5 : LevelN true n47_T 5 n47_d5 :=
  levelStep_fast (nl := 1) (nx := n47_x4) (hintWords 256 64 [0x20983f949498983f3f203f98979797979797273cca3d273c1e29281e211f1eca201e1fca241e]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 26 = n47_d5.length := by decide +kernel
def n47_d6_0 := [[EI,EV,IA,IS,JW,KG,KU],[CP,EV,IA,IS,JW,KG,KU],[EL,EV,IA,IS,JW,KG,KU],[EV,IA,IS,JW,KB,KG,KU],[P,EV,IA,IS,JW,KG,KU],[CS,EV,IA,IS,JW,KG,KU],[EV,HG,IS,JW,KG,KU],[EV,HO,IS,JW,KG,KU],[J,EV,IS,JW,KU],[EV,IA,IN,IS,JW,KG,KU],[AB,EV,IA,IS,JW,KG,KU],[BQ,GQ,IA,IS,JW,KG,KU],[GQ,HO,IA,IN,IS,KG,KU],[AB,GQ,HO,IA,IS,KG,KU],[Y,GQ,IA,IN,IS,KG,KU],[GQ,HT,IA,IN,IS,JW,KU],[AR,GQ,IA,IS,JW,KG,KU],[GQ,IA,IN,IS,JK,JW,KU],[GQ,HQ,IA,IS,JW,KG,KU],[DA,DQ,EV,IA,IS,JW,KG],[DQ,EI,EV,HO,IS,JW,KG],[DQ,EV,FD,IA,IS,JW,KG],[CP,DQ,EV,HO,IS,JW,KG],[DQ,EL,EV,HG,IS,JW,KG],[J,DQ,EL,EV,IS,JW,KG],[DQ,EL,EV,IA,IN,IS,KG],[AB,DQ,EL,EV,IA,IS,KG],[DQ,EV,HO,IS,KB,KG],[J,DQ,EV,IS,JW,KB,KG],[DQ,EV,IA,IQ,JW,KG],[J,P,DQ,EV,IS,JW,KG],[P,DQ,EV,IA,IN,IS,KG],[CS,DQ,EV,HG,IS,JW,KG],[CS,DQ,EV,HO,IS,JW,KG],[CS,DQ,EV,HO,IS,KG],[J,CS,DQ,EV,IS,JW,KG],[BQ,DQ,EV,IS,JW,KG],[DQ,EV,IS,JW,LF],[DQ,EV,HE,HO,IS,JW,KG],[DQ,EV,HO,IN,IS,JW,KG],[DQ,EV,HO,IN,IS,KG],[AB,DQ,EV,HO,IS,KG],[DQ,EV,IA,IS,JC,JW,KG],[DQ,EV,EZ,IA,IS,JW,KG],[DQ,EV,HQ,IS,JW,KG],[AD,GQ,IA,JQ,JW,KG,KS],[AD,GQ,IA,JW,KG,KS],[FV,GQ,GS,IA,IS,JW,KG],[FM,GN,IA,IS,JW,KG],[FW,GM,IA,IS,JW,KG],[U,GM,IA,IS,JW,KG],[CQ,GM,GQ,IA,JW,KG],[CT,GM,GQ,IA,IS,JW,KG],[ES,GM,GQ,HG,IS,JW,KG],[CN,GM,GQ,IA,IS,JW,KG],[CE,GM,GQ,IA,JW,KG],[FT,GM,GQ,IA,IN,IS,KG],[AB,FT,GM,GQ,IA,IS,KG],[S,GM,GQ,IA,IN,IS,KG],[BI,GQ,IA,IS,JW,KG],[BQ,GM,GQ,IA,IS,JW,KG],[GM,GQ,HO,IA,IN,IS,KG],[AB,GM,GQ,HO,IA,IS,KG],[GC,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_0 : LevelN true n47_T 6 n47_d6_0 :=
  levelStep_fast (nl := 26) (nx := n47_x5) (hintWords 256 64 [0x24262621212120211e1e1e21211e1e1e21d1212121142421200b1cd0cf1f1e140bce1f1e1f1ecd20251e1fcc141ccbca0505232220211f1e210b201f1e1f1e1d,0x202020201f1e1e1fd0ceccca202020201f1e1e1f241e1e1e1e1e1e1e1e1e1f1e1e1e1414282814242414d3d21e1e1e1e141e24141421211424cfcb0b1c272714,0x322533273333272706052414d53432341435d505320e02d42e020e0e02022e29d32c14d2d10e02212920d3211f1e1f1ed4141f1e20d221211f1e1e1f1f1e1e1f,0x3434340506d94427324427323dce1f1ed8201f431e1fd80505342727060605cd05050505cc241e33330505343b41cb08343d06d7323f1f1eca061f3dd6273227,0x1e1ed94242d63727372037271e1e271e1e271e2747272727272746271e2734273427424948d11e422727372742342744060747d0440634343bcf333305343434,0x6053432da270bd7332934334dd333333333343333db3333333333340534334a33da4cd2332727273327342414481425421e421e1e271e274237272042271e1e,0x270b1405840503000030800505050e00052d6d0505052d00057b7b05050e05050501050101015959005c5d5c030303035b1e330534272706334dd40733db3734,0x2ddc010305050505010300006d5a300b0b80055c01030000055c1b]) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
def n47_d6_1 := [[Y,GM,GQ,IA,IN,IS,KG],[AR,GM,GQ,IA,IS,JW,KG],[GA,GQ,IA,IS,JW,KG],[GM,GQ,HQ,IA,IS,JW,KG],[FY,GQ,IA,IS,JR,JW,KG],[E,CE,GQ,IA,JR,JW,KG],[E,CP,GQ,IA,IS,JW,LB],[E,EL,GQ,IA,IN,IS,KG],[E,AB,EL,GQ,IA,IS,KG],[E,GQ,IA,IS,JW,KB,LB],[E,EV,GQ,HO,IS,KB,KG],[E,CS,GQ,IA,IS,JW,LB],[E,CS,EV,GQ,HO,IS,KG],[E,EV,GQ,HG,IS,JW,LB],[E,EV,GQ,HO,IS,JW,LB],[E,BQ,EV,GQ,IS,JW,KG],[E,EV,GQ,HO,IN,IS,KG],[E,AB,EV,GQ,HO,IS,KG],[AC,EV,GQ,IA,IS,JW,KG],[E,EZ,GQ,IA,IS,JW,KG],[E,EV,GQ,HQ,IS,JW,KG],[BZ,GQ,IA,IS,JW,KG],[E,BY,GQ,HO,IS,JW,KG],[E,BY,GQ,IA,IN,IS,KG],[E,AB,BY,GQ,IA,IS,KG],[CF,FV,GQ,IA,IS,JW,KG],[FV,GQ,HH,IA,IS,JW,KG],[E,GQ,IA,IK,IS,JW,KG],[E,GQ,HR,IA,IN,IS,KG],[EJ,GQ,IA,IS,JW,KG],[BI,GQ,HH,IA,IS,JW,KG],[BP,GQ,HH,IA,IS,JW,KG],[E,BE,GQ,IA,IN,IS,KG],[GQ,HF,HO,IA,IS,JW,KG],[Q,GQ,IA,IS,JW,KG],[Z,GQ,GR,IA,IS,JW,KG],[Z,GC,GQ,IA,IS,JW,KG],[Z,GQ,IA,IN,IS,KG],[E,GD,GQ,IA,IN,IS,KG],[R,GQ,IA,IS,JW,KG],[AC,GA,GQ,IA,IS,JW,KG],[AC,GQ,HP,IA,IS,JW,KG],[DA,EF,GQ,IA,JE,JW,KG],[DA,EF,EV,GQ,HO,IS,KG],[CS,EF,GQ,IA,IS,JW,KY],[EF,EV,GQ,HO,IS,JW,KY],[EF,EL,GQ,IA,IN,JE,KG],[BQ,EF,EV,GQ,JE,JW,KG],[EF,EV,GQ,JE,JW,LF],[AG,EF,EV,GQ,HG,KG],[EF,EV,GQ,HO,IN,JE,KG],[EF,EV,GQ,HO,IS,JB,KG],[K,AG,EF,EV,GQ,IA,KG],[EF,EV,GQ,HK,IS,JB,KG],[EF,EV,GQ,HO,IS,IX,KG],[CP,EF,EV,GQ,HY,JW,KG],[CY,EF,GQ,IA,IS,KG],[J,EF,EL,GQ,IS,KB,KG],[EF,EL,EV,GQ,IS,JW,LF],[EF,EL,GQ,IA,IS,JC,KG],[EF,EL,EZ,GQ,IA,IS,KG],[EF,EL,EY,GQ,IA,IS,KG],[AB,EF,EL,GQ,IA,KG,LI],[CZ,EF,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_1 : LevelN true n47_T 6 n47_d6_1 :=
  levelStep_fast (nl := 26) (nx := n47_x5) (hintWords 256 64 [0x505052a050505001557000000050500000e000500dfde00dfde030105050505004d020e821015054d4c0548dd87141e87143bdd4187dd7600010305050000dc,0x999a9a3f3f363f990d0d0d0d0d0d0d0de1973c973c969646460a0a909037962037964905940f14d5005c2d00050500002a000500dc8e8edce005052ae02a0505,0x60d06940694d73d463c97d60573050546224b0c4b9c9a0c4b0d4b9a9ae1989a203f9a9a9a9a949436]) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
def n47_d6_2 := [[EF,EO,GQ,IA,IS,JW,KG],[EF,GQ,HO,IS,KB,KG,LB],[EF,GQ,IA,IS,JS,KB,KG],[F,EF,GQ,HO,IS,KB,KG],[H,EF,EV,HO,IS,KB,KG],[EF,GQ,IA,IQ,JW,KG,LB],[J,EF,EV,GQ,IQ,JW,KG],[CS,CY,EF,GQ,IA,IS,KG],[H,CS,EF,EV,HO,IS,KG],[CS,EF,EV,GQ,IS,JW,LF],[CS,EF,GQ,IA,IS,JW,KZ],[EF,FA,GQ,IA,IS,JW,KG],[CU,EF,GQ,IA,IS,JW,KG],[EF,EV,GQ,HO,IS,JP,KG],[H,BQ,EF,EV,IS,JW,KG],[H,EF,EV,HO,IN,IS,KG],[H,AB,EF,EV,HO,IS,KG],[H,EF,EV,HQ,IS,JW,KG],[EF,EV,GQ,JW,KF,LF],[CV,EF,EV,GQ,HG,JW,KG],[BK,EF,EV,HO,IS,JW,KG],[EF,EV,GQ,HO,IS,JW,LE],[EF,EV,FO,HO,IS,JW,KG],[EF,EV,GK,HO,IS,JW,KG],[EF,EV,GQ,HO,IS,JC,KG],[EF,EV,EZ,GQ,HO,IS,KG],[AB,EF,EV,GQ,HO,KG,LI],[EF,EV,GQ,HN,IS,JW,KG],[EF,EV,GQ,HO,IS,JV,KG],[J,EF,EV,GB,IS,JW,KG],[K,CV,EF,GQ,IA,JW,KG],[EF,EZ,GQ,IA,JW,KG,LI],[AB,EF,EV,GQ,HY,JW,KG],[EF,EY,FV,GQ,IA,IS,KG],[BY,GQ,IA,IS,JW,KG,KV],[BY,DS,GQ,IA,IN,IS,KG],[AB,BY,EF,GQ,IA,KG,LI],[BY,EF,GQ,HY,IS,JW,KG],[BY,EF,GQ,IA,IS,JV,KG],[CO,EF,GQ,IA,IS,JW,KG],[CH,EF,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,JG,JW,LF],[CL,EF,GQ,IA,IS,JW],[AE,EF,FV,GQ,IA,IS,KG],[AB,EF,FV,GQ,HY,IA,KG],[EF,EM,GQ,IA,IS,JW,KG],[EF,EN,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KC,KG],[EF,GQ,IA,IE,IS,JW,KG],[BE,EF,GQ,IA,IS,JV,KG],[BF,EF,GQ,IA,IS,JW,KG],[GD,GQ,IA,IS,JW,KG,KT],[DP,GD,GQ,IA,IN,IS,KG],[BD,EF,GQ,HI,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_2 : LevelN true n47_T 6 n47_d6_2 :=
  levelStep_fast (nl := 26) (nx := n47_x5) (hintWords 256 64 [0xe304ade3050105050646972902971f1446061429dbda0a469797971414e2364646a8a8e2970a0aa9a937a82037a84d4d4c054814000001d9463c3bd8060541dd,0x5f0105050506000100016be301066b000401]) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
def n47_d6 : List (List Nat) := (n47_d6_0 ++ (n47_d6_1 ++ n47_d6_2))
theorem n47_l6 : LevelN true n47_T 6 n47_d6 := (LevelN_append n47_l6_0 (LevelN_append n47_l6_1 n47_l6_2))
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 182 = n47_d6.length := by decide +kernel
def n47_d7_0 := [[EV,IA,IS,JW,KG,KU],[GQ,HG,IA,IS,JW,KG,KU],[GQ,HO,IA,IS,JW,KG,KU],[Y,GQ,IA,IS,JW,KG,KU],[GQ,HT,IA,IS,JW,KU],[J,GQ,IA,IS,JW,KU],[GQ,IA,IN,IS,JW,KG,KU],[AB,GQ,IA,IS,JW,KG,KU],[GQ,IA,IS,JK,JW,KU],[L,GQ,IA,IS,JW,KU],[DQ,EI,EV,IA,IS,JW,KG],[CP,DQ,EV,IA,IS,JW,KG],[DQ,EL,EV,IA,IS,JW,KG],[DQ,EV,IA,IS,JW,KB,KG],[P,DQ,EV,IA,IS,JW,KG],[CS,DQ,EV,IA,IS,JW,KG],[DQ,EV,HG,IS,JW,KG],[DQ,EV,HO,IS,JW,KG],[J,DQ,EV,IS,JW,KG],[DQ,EV,IA,IN,IS,JW,KG],[AB,DQ,EV,IA,IS,JW,KG],[BQ,DQ,GQ,IA,IS,JW,KG],[DQ,GQ,IA,IS,JW,LF],[BR,DQ,GQ,IA,IS,JW],[DQ,GQ,HE,HO,IA,IS,JW,KG],[DQ,GQ,HO,IA,IN,IS,JW,KG],[DQ,GQ,HO,IA,IN,IS,KG],[AB,DQ,GQ,HO,IA,IS,KG],[Y,DQ,GQ,IA,IN,IS,KG],[DQ,GQ,HT,IA,IN,IS,JW,KG],[AR,DQ,GQ,IA,IS,JW,KG],[DQ,GQ,IA,IN,IS,JK,JW,KG],[DQ,GQ,HQ,IA,IS,JW,KG],[DQ,GQ,IA,IS,JW,KL],[DQ,GQ,IA,IS,JW,JZ],[DQ,GQ,IA,IS,JN,JW,KG],[AF,DQ,GQ,IA,JW,KG],[GQ,IA,IN,IS,JW,KG,KS],[GQ,IA,IS,JQ,JW,KG,KS],[GQ,IA,IS,IZ,JW,KG],[AU,DB,GQ,IA,IS,JW,KG],[DB,GQ,IA,IS,JK,JW,LI],[DB,GQ,IA,IS,JV,JW,KG],[DB,GQ,IA,IS,JN,JW,KG],[DG,GQ,IA,IS,JW,KG],[DB,GQ,IA,IO,IS,JW,KG],[L,AV,DB,GQ,IA,IS,JW],[GQ,IA,IS,JW,KA,KG],[DB,GQ,IA,JW,KE,KG],[AF,DB,GQ,IA,JW,KG],[DD,EF,GQ,IA,IS,JW,KG],[EF,GQ,HB,IA,IS,JW,KG],[EF,FV,GQ,IA,IS,JA,KG],[CM,GQ,IA,IS,JW,KG,KX],[GQ,IA,IS,JW,KX,LC],[GQ,IA,IS,IW,JW,KG,KX],[FV,GQ,IA,IS,JG,JW,KG,KX],[CD,FV,GQ,IA,IS,JW,KG,KX],[FV,GQ,IA,IN,IS,KG,KX],[H,GN,IA,IS,JW,KG],[GN,GQ,IA,IN,IS,JW,KG],[AT,GN,GQ,IA,IS,JW,KG],[AO,GQ,IA,IS,JW,KG,KX],[FM,GQ,IA,IS,JW,KG,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7_0 : LevelN true n47_T 7 n47_d7_0 :=
  levelStep_fast (nl := 182) (nx := n47_x6) (hintZip n47_h 2856 (hintWords 32 102 [0x3e4213e1fffffffdbf10bfffffedfc7f1fb5bffdadffb6d6ffff6b7fffb36dfffffffdad6b7fffb36d6b37ed6b5bf6b5ad6fdbfb5bff6dadffffffffffffc210,0x3ff909f0843ff93ff0fffffffedffff1fb5bffb7ff6ffed6b7ff684840848469021fb5bfffffffa1edfb5bf6fe3f8fd6b6ffffffff46b7fffb421f9084f8421,0x9f210210cc84210810842108434fffe10842dffdad6b5a1085a1084210842d08481084210c3ff842108421083601804210ffffffffffffedffdbfff3edfb5a1,0x3fffffe1210210fc8427c3fffff4ffffffb7e817ffffc7f1fffe12102121034a5281090810b5ad6b5ad684840c2709c2709ce139c3ed9cc2121021f908421084,0x216ffff0fc21085b46fc210861ffc030084218421084210fc16bfffffdffffffff4ffff4f885fffffff843ff909f0843ff93ff0fffffffedffff1fad74fffff,0x849f084242069ffd024205bffb5ad6b4242061ffce1384e709c1b30849f084210fc84ffc8df93e424fe4f90810842108481084210d3fff84210ec3f08421,0x400000035ffebfad7ffa67f5a0681a67fe007f4217f56fff5fd001a603e08ebfdd035807c00fffe00680007fe0036c007c1f0681d0000007c000000d00300,0x2c007c1fd001fe801f0000068000c0000fdbff003bafebff6fc1f063ffffffffffffffc1f0253ffe01f07feffffff003e0f801f0001f0581f0681d07c000001f,0x3ecc33ed97fedfffffffffffb3ecfe198ffffffffffffffffffff07c1fffffffa3ffb5be006bbdd61a0f8231fffe0c7c1fffc00f83ff00009483e00001ff800d,0x3ff6b7ecfffecffdadffffffffffffff1fff1ffb64dfb5bfffdbf6fdb8fff1f6ffff6fdbffb3ecffd9ffffec65bffb319ffffff67d8cffdadffffffb3ecfb3f1,0x3ffd0300fe902fdadffdadffffffffed6b7ffffffffffedfb7ff6b7ff6fdbf6fdbf6fdbf6b5bf6b5ad665ad6b5bf6b62d6fdad6b7fedfffed6ffffffffffd9b6,0x31f5ebffd6b5fd6b5ffebfa67f5ffa53ffff4217ffad36dafff5ad7f5a0341ad035f0341ad631a06b5fd7f56ff75ad7f5ad7ffaffd9f0680cfebffd7f40f834c,0x845917f62e9f5e89a26bfa6af5a59084233ff62d8c5b18cd6bed630845908b22feb5ad6b22f4b1085f5fd7ffb19ffb3ff42024f856b62fff4fd7f027e04a40b,0x3fafeb5fd7fffffd08d7fff5fd7ffaffa5ffedfffff6ffebfaf5fd7d7ad2d9ffb16c62d8cd6bec0ac2b5ad6b0ac2b108410842b085610842108421584215fc9f,0x16bd6bff10824d07494fd7a02d6b025205ff4b587ebfafe94801ad7ffffeb5afebffffffafeb5afeb494eb5fd7ffffffffd6b5a003fad6b5a06b40d6b5f069ba,0x17a26bfa4a7ebd6969227e94a52bfa56c4e92d67c8b2117f5a56b5ad645e962109295ac24d04094fd7a02d6bd6bfa6240907ff85e96212fe1205645fd7fd7f5f,0x17f0fd7f4ac1f035204818d2108bfad0848521085610afeb4ac21087494fd7ad2d21485294a57f4ad89d27ec085610ac2b4ad6b5ac2b0ac42127e9ffd645fd69,0x8278842ffdff17da25ffffffc5f88821084210875fd7c210859ffb18cd6bec085610ac2b0ac2b0ac421042b6057f5fd7a5e96c5b16b5ad64fa49f0ad7fffd7f,0x42108420dfe1fffff10842108420dee18fff1104421084210a3ffc508e109c2139c08881212847d3fff8a94f89a4691ad6b491244318c5087d042e0a8220822,0x1084fd1f47d08f811f420094208842108411094ffe42043ce0a02f8bffbc0210a0421211c0a0284a10812128fa00802128421080f3e110844108421084210842,0x379dc3fe73e2ffc41bdc31e72228c4518c622108970c79c88a3714631884218c628fa51f4210212048420481212847c084012841108423e841128121084211f,0x2f70a2314239c47ffff86f70a0218c508e71118c6318c637b84294939ce042217ffff8508e0909421094711c423804710802508e210840501e702115c5f17050,0x481084210842408480ffe10a388e23880ffe1efffd473880ffe187ff047388842100fd10fa3e8fa108423e8fa0210844825d014710842101bdc288c508e7101,0x12358d2b481205a52907c6b42d29f8c080210008c8318c4b18d23180601806b1a06147d01ffc28ffd01ffc28ffd0cffd82122024210840902404421084210902,0x821085fffda210844210821085317ffff884217ffffa3c2423ff421084051f421024091f47d1f47d0918c63484631846318fe300c0302008401634fd204806b,0x47d08fa11f42111423e84220847d1f42108fa3e8ffd0812108fa1084050442108fa05f47d08ffd08ffd0817d021084217c9f2084210842108421084217c9f,0x2730085f1044413c4213fe0f8054fffe20441ffafe204c0840421084210d3ffa0020083e0681a0684200840100401004000000120480f8080202000008000801,0xfffe0ffc0847fe1420210ffe427c28ffd02ffc5ffffe8400000210210908104840a3ff4084217ffffa11f17c54ffffffa1012102217fff003ff07e308fc00]) (hintWords 256 64 [0x25242b2b21212121212121212121d52a2a2121212121212121d02121211f1f1f1f241f1f1f241f1f20d420d31f1f1fd21fd1d01f1f1f241fcfcecdcccb2020ca,0x21d3d2241d2a2ad92a2a2a2a302a2f2f2a2a2a2e2ad82a2a2a2a2a2a2a2a2a2a2a2a2a2a2a212a1d2a2a232a2a2c2c2424d7d62a2a24211d1d212a2a25d12525,0x2a2a2a2a2a2e2a212a2a2a2ad721212a2a2121d42a2a2a2a2a2a2a2a2a212adc2a2a212a2adb31312e2e212a2a212e2e1d212a2ad9d8d621da21212121212121,0x403434e4e3e23ee1341f3b3acc223620e0272739cb381f1fdf34272720de2727241fdd34ca2a2a2a2a2a2a2a2a2a1d2a2a2a2a2a2a2adb1d2a2a2424242a2a24,0x4527ed3b3b3beceb3b3bea343444443bcf4444441f1f3b4434343534e9e8344234ce241f34e7363e1f341f34e634343434343434e534343442343b343441cd34,0xde2534343ed125343425252534343534254242242727422736422727ef27ee42274227272424ea4242e1273627272727d0274527472727272727272727274627,0x1f1f1f1f20202020241f1fede8e6e2202020201f1fd21f1f1f1f1f1f1f1f241f1f1f34342424244bf33434f2f134342434344b34f02424eceb34e5343ee04a4a,0x505250505250505050505050ef5034345048ee4848d550505034505150293420f334272734e44dd44f241f1f34f6f5341f1f20f2f127272727e9e336f44cd34e,0x2a3034f64ddc51db4e34514cda515151d94e4cd8555550503f5050502934f33d343d4dd7545434343450f23d3d3d4cd6505134345134f13424485151f0255050,0x616161615f5f615e5e5f5f5e5e5f5e625f5f5e5e5af8f75a59595858575757575757502450502450505050505050505050505050503451242a2a2a502a342a51,0x707073217171731d70707071706f6b6b6c6b5f695e5f5e69695f5f5e5e68686868616168686161646864616464626262625e5e5f5f61626261615f5f5f506164,0x1d7171706f6f217171732a2a1d1d605a1d2a2a601dfa7d7d2a58582121212158212a2a2a2a576b216b7c7bf96b756b76757575757121736f7070717171707121,0x7b7b73fa7370707070706f6f6f70])) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_d7_1 := [[GQ,IA,IS,JV,JW,KG,KX],[GQ,IA,IS,JN,JW,KG,KX],[EF,FT,GQ,IA,IS,JW,KG],[U,EF,GQ,IA,IS,JW,KG],[EF,FY,GQ,IA,IS,JW,KG],[GM,GQ,IA,IS,JW,JX,KG],[GM,GQ,IA,IS,JR,JW,KG],[E,FT,GQ,IA,IS,JW,KG],[ES,GM,GQ,IA,IS,JW,KG],[FJ,GM,GQ,IA,IS,JW,KG],[FT,GM,GQ,IA,IS,JW,KG],[S,GM,GQ,IA,IS,JW,KG],[H,GM,IA,IS,JW,KG],[GM,GQ,HG,IA,IS,JW,KG],[GM,GQ,HO,IA,IS,JW,KG],[Y,GM,GQ,IA,IS,JW,KG],[GM,GQ,IA,IN,IS,JW,KG],[AB,GM,GQ,IA,IS,JW,KG],[E,FW,GQ,IA,IS,JW,KG],[E,FT,GQ,IA,IS,JR,JW,KG],[E,U,GQ,IA,IS,JW,KG],[E,FV,GQ,IA,IS,JR,JW,KG],[E,CP,EV,GQ,IA,IS,JW,KG],[E,EL,GQ,IA,IS,JW,KG],[E,EV,GQ,IA,IS,JW,KB,KG],[E,CS,EV,GQ,IA,IS,JW,KG],[E,CS,GQ,IA,IS,JW,KG],[E,EV,GQ,IA,IS,JW,LB],[E,GQ,IA,IS,JW,LB],[E,EV,GQ,HG,IS,JW,KG],[E,EV,GQ,HO,IS,JW,KG],[E,EV,GQ,IA,IN,IS,JW,KG],[E,AB,EV,GQ,IA,IS,JW,KG],[E,CA,GQ,IA,IS,JW,KG],[E,CM,GQ,IA,IS,JW,KG],[E,FK,GQ,HO,IA,IS,JW,KG],[E,FY,GQ,IA,IS,JW,KG],[E,BY,GQ,IA,IS,JW,KG],[E,CD,FV,GQ,IA,IS,JW,KG],[E,FV,GQ,HG,IA,IS,JW,KG],[E,FV,GQ,HO,IA,IS,JW,KG],[E,FV,GQ,IA,IN,IS,JW,KG],[E,FV,GQ,IA,IN,IS,KG],[E,AB,FV,GQ,IA,IS,KG],[E,V,GQ,IA,IS,JW,KG],[E,GQ,HR,IA,IS,JW,KG],[E,T,GQ,IA,IN,IS,KG],[GQ,HH,IA,IS,JW,KG],[E,BJ,GQ,IA,IS,JW,KG],[E,BQ,GQ,IA,IS,JW,KG],[E,GQ,IA,IS,JW,LF],[E,EL,GQ,HO,IA,IS,JW,KG],[E,BE,GQ,IA,IS,JW,KG],[E,GQ,HE,HO,IA,IS,JW,KG],[E,GQ,HO,IA,IN,IS,JW,KG],[E,GQ,HO,IA,IN,IS,KG],[E,AB,GQ,HO,IA,IS,KG],[Z,GQ,IA,IS,JW,KG],[E,GD,GQ,IA,IS,JW,KG],[E,Y,GQ,IA,IN,IS,KG],[E,AO,GQ,IA,IS,JW,KG],[E,AR,GQ,IA,IS,JW,KG],[AC,GQ,IA,IS,JW,KG],[E,GB,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7_1 : LevelN true n47_T 7 n47_d7_1 :=
  levelStep_fast (nl := 182) (nx := n47_x6) (hintZip n47_h 2039 (hintWords 32 102 [0x6040c604010800c2358d034791f421080a3e842108109024210240902423ff42268ffd082a1082a1084050242108421082a1020a0282a11ffa113290a847e28,0x23ce0429fa40818d691ac095a40902569483e94a5291ad014afff18c0007c1f07c00000202246948d6072c00000635a0080ac1f1a46218c6258c6e70c6018060,0x1600000002100e03e000000010812102006f7ffffe090244247ff07e2041239cc639014b107e39c8421e703ce001fe73fcd83809739c8839fe039c8f220e701c,0x3e006fe00000007c0000011008008816b08080f8380880000028000013003e0882200000d0020100264003e0e03ff0037f000006800007fe10101107d60053e0,0x20e01a0681b1080840441c044110000001084203802008000000004110039f0701ce000000020e0380f83e000000f800007fe08a2200700088000004040441f,0x1f073918f01ff839c004840801fffffce35b2fc411021f10440d6ff60ffc100fc9327c3fe73e007fedffff10440214bf1ffc11fc40b5879c084840d39ca0080,0x39cf885cfffeb5c03ce4f9c0f39fe7c00e039107c1ce463c07f9cf84840fffce7fe0f83f4ffff10440817ff10440b5f3fc0039ce739ff879c0801fe7f92e0391,0x3ff00001010010656b07d600000007c00f83e007c000000058020583f18fe9cf97e0c8001014055840b07d60000000140507c0000000580205f39cff39cfeffc,0xd00000003ff00024204005ffeb8801101720423fffafebfffe000239f823f2ffe007fff0840021000f8160fac00001080000b02ffff81608ffe0fc561007ff,0x3fffcbff948842108421294a50040100d0340d03480203e0f83e0f8000000840088020080200800000098000202c007c1f058000003007c1f07c140000000000,0xbffcb4cfe13f801102febf83ff07cb4f7d7f583ebffff6b001ffb5b1ce635fff39fc725cc739fffed949bfffed3b7fff001bf8fff1affffffe3f8fe3ffffff,0x40bf800bffc201022b08160fac000000b003e0f8000003ebcad6b00024f056b5fb2bf001f01720423fffafcb5ac00010010641f5fc0b5ac00000400000b,0x3e52c7e5fffffffca52963ffc7ffffe3f8fe3fffbc847ffff97c08afeb04560cff310641f2cd74583eb07fe05963f07fff07c0001001064115fc0b00000003e0,0x3ffffd79cfa3ef7bdff7fdfffffefe7f9000a008320cafe0580000000007c0058160017e1008010656b07d60000005800f2801907c0000000297fffffffce4a5,0x11fffd7e5ad600040407c1902c115800002d620001f001600817e6fbf45b57e5f97f6fdbff7e4bffd7ff91621097f5f96b5ad745fd7f6fffff7bebffd7fffe4b,0x3c4f108b22fdf5d3cbf93e4ffbed5ffeb21084ffbd35ffebfcfff9cc8422c4212c8bf2d6b5ac84593eb9916422f2bcafdfffc24f056b6afdece57e003e08f808,0x3ffffc00cfffffe7fffffff07fe0ffff907dbfcffdffffe847ffffffdfcaf2bfe57f5e4adfffedfe7f900001010190640b07d600000007c0000160583256fff1,0x160fac000000028000f800b0040bc97252f8bef1739ffb25c9739ce73fcf8a5294b9c97dfffa59cc8a5288b92e725f7ffe9673fffffffffe5ffff9ffff9fff3f,0x3ff5ff3ffad6127c3fc83ebf816b5823f0085fffd7f5fc0b5840407c1902c115800002d62000005817ff801ffffdff7fdfffffef7fdf2fc0506400080a028320,0xcad60004050141902c115800002d620001f00160081792e4a52aca55f9795fcbf2ff3fcafff594a5297392afff5fffff94a558842595795ad6b5fd7f5ffeb]) (hintWords 512 56 [0x2b95caeff8295caf042b969f70381404ae5a7e401fefe7e95cb46d36a0cec6d2d15cb4577e0c060762d15df66d408c10073151ccfe70381c0e270381d4e273,0x3b1cc54807e0c21f0e369d9f6578415caf032e170af0d8615cae5a2bc2a0f0b2b95cae578240a142a1815cb5098441cae5a2d15d0a572b95cae578315cb457,0x8b95cec761b1d8ae8a451188c572b95c4e5713a1d0e8743c622f1589c40763b3b1d9123b1d8ee2c888a8ee29131d90625111d9d8ae86881d87230870c10030,0x2bc9648573b48e4521901d9191f369b4ec8187168b45a2d168b48a8d95e251e8e936391a2bc44ec762646e34572bc622d141a8d516571b15caf192b95cae57,0x2ba34af242b95cae8a45416505793c98ae7b3d95cae80931d8de803b1d8da573b1da45122b968d66b2b95cda6d3b1d8ae763b1b4ec7690c44ae57369b4ed20,0x4546a5511261320e4c451d8ec8a241d8ed2b951d8de3b9020d148a45229148a2b95cae5745229144824464ed0624120af0546a29148a45229148d46ca51457,0x454c0aa55851325e4c981da132f3b1d8ec303b0c2132e184b6583045229148a45229148a8dc49148a4522914542a136104d45229148a45229148a45229148a,0x2188a45229148a451d8ec574522a393345432645798a29147645228ec8a4542c9876451d8ec8a45229148a])) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_d7_2 := [[E,GQ,HQ,IA,IS,JW,KG],[E,GQ,IA,IS,JW,KL],[E,GQ,IA,IS,JN,JW,KG],[DA,EF,EV,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KY],[EF,EI,GQ,IA,JE,JW,KG],[CS,EF,EI,GQ,IA,IS,JW,KG],[EF,EI,GQ,IA,IS,JW,KG,LB],[EF,EI,EV,GQ,HO,IS,JW,KG],[J,EF,EI,EV,GQ,IS,JW,KG],[EF,EL,GQ,IA,IS,JE,JW,KG],[CS,EF,GQ,IA,IS,JE,JW,KG],[EF,EV,GQ,HG,JE,JW,KG],[EF,EV,GQ,HO,IS,JE,JW,KG],[EF,EV,GQ,IA,IN,JE,JW,KG],[K,EF,EV,GQ,IA,JE,JW,KG],[EF,EV,GQ,IA,IS,JB,JW,KG],[EF,EV,GQ,IA,IS,JB,KG],[AG,EF,EV,GQ,IA,IS,KG],[EF,EV,GQ,IA,IS,IX,JW,KG],[AK,CS,EF,GQ,IA,IS,JW,KG],[AK,EF,EV,GQ,HO,IS,JW,KG],[EF,EV,FD,GQ,IA,IS,JW,KG],[CP,EF,EL,GQ,IA,IS,JW,KG],[CP,CS,EF,GQ,IA,IS,JW,KG],[CP,EF,GQ,IA,IS,JW,KG,LB],[F,CP,EF,GQ,IA,IS,JW,KG],[H,CP,EF,EV,IA,IS,JW,KG],[CP,EF,EV,GQ,HO,IS,JW,KG],[J,CP,EF,EV,GQ,IS,JW,KG],[AT,CP,EF,EV,GQ,IA,JW,KG],[CP,EF,EV,GQ,IA,JW,KG,LI],[EF,EL,GQ,IA,IS,KB,KG],[CS,EF,EL,GQ,IA,IS,KG],[EF,EL,GQ,IA,IS,JW,KG,LB],[EF,EL,EV,GQ,HG,IS,JW,KG],[J,EF,EL,EV,GQ,IS,JW,KG],[EF,EL,EV,GQ,IA,IN,IS,KG],[AB,EF,EL,EV,GQ,IA,IS,KG],[BY,EF,EL,GQ,IS,JW,KG],[EF,EL,GQ,IA,IS,JD,JW,KG],[CR,EF,EL,GQ,IA,IS,JW,KG],[EF,EL,GQ,IA,IS,JW,KG,LA],[EF,EL,GQ,IA,IN,IS,KG],[AB,EF,EL,GQ,IA,IS,KG],[EF,EL,GQ,IA,IS,JW,KG,LI],[K,EF,EL,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KB,KG,LB],[F,EF,GQ,IA,IS,JW,KB,KG],[H,EF,EV,IA,IS,JW,KB,KG],[EF,EV,GQ,HO,IS,KB,KG],[J,EF,EV,GQ,IS,JW,KB,KG],[EF,EV,GQ,IA,IT,JW,KG],[EF,EV,GQ,IA,IQ,JW,KG],[EF,EV,GQ,IA,IS,JW,KI],[P,CS,EF,GQ,IA,IS,KG],[P,EF,GQ,IA,IS,JW,KG,LB],[J,P,EF,EV,GQ,IS,JW,KG],[P,EF,EV,GQ,IA,IN,IS,KG],[CS,EF,GQ,IA,IS,JW,KG,LB],[F,CS,EF,GQ,IA,IS,JW,KG],[H,CS,EF,EV,IA,IS,JW,KG],[CS,EF,EV,GQ,HG,IS,JW,KG],[CS,EF,EV,GQ,HO,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7_2 : LevelN true n47_T 7 n47_d7_2 :=
  levelStep_fast (nl := 182) (nx := n47_x6) (hintZip n47_h 917 (hintWords 32 102 [0x264c97252acabf2f2bf97e5fe7f95ffeb294a52e7255ffebffff3294ab1084b21565cad6b5ac8bfae645908bcfd6b097e1067f95fc0b5afff883e010bebfafff,0x3e005000002c007c1f0580000260203e05004b0028602c000001f001a0001605fc0317fe0e8069197c12f82b5fbde5f97e0f97ecac1e03620f010822fcb,0x3ff3fd8effcfd3f58cffd9f6001f6319ffb9c637fec6319f67ce3f9869199c71ffea00216ffedf65a0aaffe7e9fff97ff020097fffe8777a060014f83e0ff400,0xbf73be94fffffffffefdff7fce739ce739ce93a4e7fffffffffdffffffd29f1b9c3fb9dfffffffffbdff7e8a229ff83e3738634987ffafec000ff63beb003e7,0x1fffddf77c00ffd9f49beaf98df4b01137c0bff57ffc1645c08be8ce359c7f02fe37240350d2a1fddff9d8732be0600630247f77ffdf9ce7ffcffea7ff49694,0x6300c63f8ddf18d631a4631a460421221a528fa7e9ffffff8ffdffffffc2c7ffd30fffffea7a7f9400000601810807c6218ffff800707fe702520003e007cc0,0x1ff9cfff9fe939cfffffffffdef043e03fe1ffa46981209fc3fffadc35fc671ffe320c2413bfffffff4a7e7fffffffc63ffffff8c63f8c6370c7f1fc7f423e1,0x120003e00340000000f800707c0c48009283e03a520580cb4a40007c00f800058167efc00383e0ea4004941401d290280e02520003e007c0000000ffeb6498c0,0x739fe04a7fffffbf4fc113fca71fce348e04fbbeeff7ff1fe16ffff6fa6d007e04fd09707c00ffc000000000000ffc16000e0f82c900125010074a40a03809]) (hintWords 512 56 [0x101188c36498d840449c094ee2021cde6a746f0d4ee889b0ed2134479ce6e469b1ce6b346ea29148a4522914763b15d148a45229148a4522a3c8a26a2a1a4d,0x4d08128944a25128941b0d46a351b0d46030100807b3f1e8f4403d4f2787a9f4fa793c3d1ea793c364e8d8409d9e8946d3e4dcf270369ecf04a4b9dce92139,0x4f2787a947227a8c9e9c5147e944a38e86e2128f68825233853c9e4f50d474239d050ca1110d93420231188ce0230e52aa1882793cdf25d02808f1b4f8413b,0x2353ce6e710268e636a1b9a9ca3a6d2d4b141a8d46ae5518d69c41a6a22994b89a7a9548a4a7a909e4f2793c94890d47a3d4f27a8e9e4f2793c9e4f252223d,0xeba9911d4462254877154a251d23d4f3a2a0203d10cf54f39a512942a8a68e750])) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_d7_3 := [[CS,EF,EV,GQ,HO,IS,KG],[J,CS,EF,EV,GQ,IS,JW,KG],[CS,EF,GQ,IA,IS,IY,JW,KG],[CS,EF,EK,GQ,IA,IS,JW,KG],[CS,EF,GQ,IA,IS,JW,KG,KR],[CS,EF,GQ,IA,IS,JW,KG,LI],[K,CS,EF,GQ,IA,IS,JW,KG],[EF,EV,GQ,HG,IS,JW,KG,LB],[EF,EV,GQ,HO,IS,JW,KG,LB],[EF,EV,GQ,IA,IS,JS,JW,KG],[EF,GQ,IA,IS,JS,JW,KG],[EF,EV,GQ,IA,IS,JP,JW,KG],[F,EF,EV,GQ,HG,IS,JW,KG],[F,EF,EV,GQ,HO,IS,JW,KG],[EF,GQ,IA,IS,JP,JW,KG],[H,EF,EV,HG,IS,JW,KG],[H,EF,EV,HO,IS,JW,KG],[H,EF,EV,IA,IN,IS,JW,KG],[H,AB,EF,EV,IA,IS,JW,KG],[BQ,EF,EV,GQ,IS,JW,KG],[EF,EV,GQ,IS,JW,LF],[EF,EV,GQ,HG,JW,KF,KG],[L,EF,EV,GQ,HG,IS,JW,KG],[EF,EV,GQ,HE,HO,IS,JW,KG],[AP,EF,EV,GQ,HO,IS,JW,KG],[I,EF,EV,GQ,HO,IS,JW,KG],[EF,EV,GQ,HO,IN,IS,JW,KG],[EF,EV,GQ,HO,IN,IS,KG],[AB,EF,EV,GQ,HO,IS,KG],[AT,EF,EV,GQ,HO,IS,JW,KG],[EF,EV,GQ,HO,IS,JW,KG,LI],[K,EF,EV,GQ,HO,IS,JW,KG],[L,EF,EV,GQ,HO,IS,JW,KG],[J,EF,EV,GQ,IN,IS,JW,KG],[J,AB,EF,EV,GQ,IS,JW,KG],[EF,EV,GQ,IA,IS,JC,JW,KG],[EF,EQ,GQ,IA,IS,JW,KG],[CV,EF,EV,GQ,IA,IS,JW,KG],[CV,EF,GQ,IA,IS,JW,KG],[EF,EV,GQ,HS,IS,JW,KG],[K,EF,EV,GQ,IA,JW,KF,KG],[EF,EV,EZ,GQ,IA,IS,JW,KG],[EF,EZ,GQ,IA,IS,JW,KG],[EF,EP,GQ,IA,IS,JW,KG],[EF,EV,GB,IA,IS,JW,KG],[EF,EV,GQ,HQ,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KL],[AB,EF,EV,GQ,IA,JW,KG,LI],[EF,EV,FE,GQ,IA,IS,JW,KG],[EF,EV,GQ,HI,IS,JW,KG],[EF,ET,GQ,IA,IS,JW,KG],[CW,EF,EV,GQ,IA,IS,JW,KG],[CW,EF,GQ,IA,IS,JW,KG],[EF,EV,GQ,HY,IS,JW,KG],[EF,EV,GQ,IA,IS,JV,JW,KG],[EF,EV,EW,GQ,IA,IS,JW,KG],[EF,EW,GQ,IA,IS,JW,KG],[EF,ER,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JN,JW,KG],[EF,EU,GQ,IA,IS,JW,KG],[CX,EF,EV,GQ,IA,IS,JW,KG],[CX,EF,GQ,IA,IS,JW,KG],[EF,EV,GQ,HZ,IS,JW,KG],[EF,EV,EX,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7_3 : LevelN true n47_T 7 n47_d7_3 :=
  levelStep_fast (nl := 182) (nx := n47_x6) (hintZip n47_h 1222 (hintWords 32 102 [0x16e18d2018c09191035a0682240088fe34c06d49ec66b7f0fb536b198d87dab70d7f1fc641902270463fffe8f8c6e58c7fffd3ff9ce739cfffffffffcc601ce7,0x2ccfb000ab59f8c1ad6318c6319031bed97da32246418c635b86d18e09180630246440d681a09f837e781eb6837fdfc2bf043e400c6048da32246418c7425063,0x3fffdbffffd9fb5bff65adfb7ec7f9fff67fe637fec67d9fb7fff67fe70253f4fd90b7c00f9be087c0c37fffb5800632adffe306b5ad81cf031dad935acfb2d6,0x2bff9fff3b9d2ffece6ffb6ffffffffffffcff39fecfffe7ffcc6fffff633ecffedf9b3f6ffd9ffffecb5ad6633ff67d8cfced69fffffb3ecfb3e631bf3b4ff6,0x2cc534e73fcdf3a946f9cdff9ce9398dffffffffcc6318e6318df318c631c07ffce737cc637ce731bffffffff9be0f9dce3fce739db5ffca539fe6fffea51be7,0x242046b48d6372ce04a4094816842fff0253fffc00e840400d691ac6e5a520003e0021685f7e08bbe3ffe16fc2dffa6d5fffff29ce7682c529bea6ffe7ffcff,0x3e6f98ec0908119d2748fe301969580c05a41ffb1885a17f61d20018ff5ffffffcc6b1c0707ffd49ce9a51297392939ce637ffffffbfffffd39fe739ffdffffd,0x3ecb359612c4bb1807fffec498c94a56b4ac42318dffb19f67fe001c1f05920025295ad2902c49003e00340007c202006948d6030d290001f0010b42cdf398c6,0xb0000007c004040b1010b398e6fdbff07ffd4ffe9ffc63ffffd48e3f898dfffffdeffbf4807ff9be5fffff80bf6318fffdac931925210a74a4eb31969498d3,0x3a6fb2d36fc1fb592d9a6a424ffffb9dd49084898d39cdb3b3676ffe7fb5ad69ce7302c411a5235842b88009025205a10b68124b001608162100034a46b00021,0xdf00c0a189cdb001f058202006948c4b000c058000003e002168598d637ff6b048400d291ac065a57f044cc02d209cd8c42d0b0456d87c1f29143181c3539bf,0x446db1c07ffed649ce9211294a4e739cf3ffecd9d8e7b1ed69fff300c811a5235b9cb38129025205a10b68129b001608c801a523581cb4a40007c0042d0b]) (hintWords 512 56 [0xac26a7319303b8909a231188c9a2256ab64326d64995aacd4a9c20ac0804e27a6d5c8c46aba22994b8c45ead5544550769e76910895253c594ca71dbb14e3b,0x23119349aae2a5349a10269355d4d2686c994d2686c994d2688c464d11ab89a2326934462354d349aa211a7446231188c9a231188c46231188cef231188c46,0x219184046231188c462359ac9652591ac95a1ec6c6a3d1ebcc7a35b1d647b3cb1468b03d1ebc87a4c23119e3611292c8d601291abe60af0946af02311954aa,0xb49188c352311ab71e1abd86b67231cc8c73b49188d468e8d6c7467ada158ab4d11840361a8d46a361a950a968100806c351ad746c9e4f080e762a2bd04167,0x231186a351a8d4e69a231cc8c462359acb6a235948cae575055aad431cd349a23118409a4d2a9549a4d2693436302693436100dad5642ea5e9029])) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_d7_4 := [[L,CA,EF,GQ,IA,IS,JW,KG],[CM,EF,GQ,HT,IA,IS,JW,KG],[J,CM,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JK,JW,LC],[EF,GQ,IA,IS,JT,JW,KG],[BN,EF,FK,GQ,IA,IS,JW,KG],[EF,FK,GQ,HU,IA,IS,JW,KG],[BO,EF,GQ,IA,IS,JW,KG],[EF,GQ,HO,IA,IS,IW,KG],[EF,GQ,HT,IA,IS,IW,JW,KG],[EF,GQ,IA,IS,JL,JW,KG],[AM,BN,EF,GQ,IA,IS,JW,KG],[EF,EL,GQ,IA,IS,JG,JW,KG],[CD,EF,EL,GQ,IA,IS,JW,KG],[EF,EL,GQ,IA,IS,JW,KG,LD],[AB,EF,EL,FV,GQ,IA,IS,KG],[DS,FV,GQ,IA,IS,JW,KG],[BY,EF,FV,GQ,IA,IN,IS,KG],[BY,DS,GQ,IA,IS,JW,KG],[BY,EF,GQ,HO,IS,JW,KG],[BY,EF,GQ,IA,IN,IS,JW,KG],[BY,EF,GQ,IA,IN,IS,KG],[AB,BY,EF,GQ,IA,IS,KG],[AT,BY,EF,GQ,IA,IS,JW,KG],[BY,EF,GQ,IA,IS,JW,KG,LI],[K,BY,EF,GQ,IA,IS,JW,KG],[L,BY,EF,GQ,IA,IS,JW,KG],[EF,FH,GQ,IA,JG,JW,KG],[EF,FH,GQ,IA,IS,JW,KG,LD],[CJ,EF,FH,GQ,IA,IS,JW,KG],[EF,FR,GQ,IA,IS,JG,JW,KG],[EF,FV,GQ,HG,IA,JG,JW,KG],[EF,FV,GQ,HL,IA,IS,JW,KG],[EF,FV,GQ,IA,IN,JG,KG],[K,EF,FV,GQ,IA,JG,JW,KG],[AL,CJ,EF,GQ,IA,IS,JW,KG],[DR,FV,GQ,IA,IS,JW,KG],[EF,FC,FV,GQ,IA,IS,JW,KG],[CD,EF,FR,GQ,IA,IS,JW,KG],[G,CD,EF,GQ,IA,IS,JW,KG],[AQ,CD,EF,FV,GQ,IA,JW,KG],[CD,EF,FV,GQ,IA,JW,KG,LI],[BV,FV,GQ,IA,IS,JW,KG],[X,EF,FV,IA,IS,JW,KG],[EF,FV,GQ,IA,JF,JW,KG],[CG,EF,FV,GQ,IA,JW,KG],[EF,FR,GQ,IA,IS,JW,LD],[EF,FV,GQ,HX,IA,IS,JW,KG],[EF,FV,GQ,IA,IN,IS,KG,LD],[EF,GQ,IA,IS,JK,JW,LD],[G,CJ,EF,GQ,IA,IS,JW],[G,AB,EF,FV,GQ,IA,IS,KG],[DO,FV,GQ,IA,IS,JW,KG],[CJ,EF,FV,GQ,IA,IN,IS,KG],[BB,FV,GQ,IA,IS,JW,KG],[EF,GQ,IA,IK,IS,JW,KG],[BG,EF,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,IS,JW,LF],[BR,EF,FV,GQ,IA,IS,JW],[EF,FV,GQ,IA,IS,IV,KG],[AB,AQ,EF,FV,GQ,IA,KG],[BA,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,HT,IA,IN,IS,KG],[J,EF,FV,GQ,IA,IN,IS,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7_4 : LevelN true n47_T 7 n47_d7_4 :=
  levelStep_fast (nl := 182) (nx := n47_x6) (hintZip n47_h 950 (hintWords 32 102 [0x6312c6348c601a4601a46b1a0655b56b12c6518d491886318c6b08c2350c6d00c6048c881ad0341129529440844a5c1600000220ae2b906a50fe808d4328c03,0xb4ad27fd4631ffe047c6618c6028c6448c8318dc470c621ac6918da018c09191035a06820c2e1d11f18c6300c6618c6e50fff00fe847fe300c000210008c83,0x7ffffe918fe34806b4246318d231fd0848c6348c621a5294a13f4a52907d29024094a5295a40b025294a4404a523fa13f4a529481204a5604ad204812904d29,0x3ea753f45a3e918fe31fd2300d230210940c2848c03fac4958169ffc1f0240909022a23e91807ffffe94ffe94a7ff4a5294a53f4a5294a5294ffffffffffffe3,0x1001ad0318c6577dc318c0818feb72c54021291a46948d3f4a529481204a5604ad204812904c094a40b4ac08ffd631a4631a4631a47f421294ac691ffeb18c03,0x6518c60180601810800d681fc635a86518c630046518c6e1b860180601810800d081946118c631806040c6300c621810028c631802328c6358e8300c0300c08,0x1600000000260001605a7e84fd294a520481295812b481204a4084a40b4acbf4252818d23fa4631a4631b9231a4631a1294a52348fe918c631a46848c6318c01,0x4b52a8afafe637fff9cd8c12c4bf8c084002320c6312c6348c601a4601ac681a7e9224235a46b1a5634a5cb4a5294ffe85a1694ffe007c010100a0096005140,0xb02ffff9fff631dfffffffffbffffff1a46318c6918e2318c7f1fc7f1fd08effecffd4a62d4a5fcc6fffec60962594a5094252aa6cfffff67fea6326424d4c,0x87dd0fa0bf00320080a028160a2c000000002000]) (hintWords 512 56 [0x35dc4d66d35dcee46cb8aa5689eb85bade9e4f5b93c9e912313c9e4f2787f21598fc7e9e4f2793c9e4a5b4f855905b6d86d36dad3cb14f1507a3d298f53caf,0x36a793c9436ae13c6b35a793c9e4f2793c9e4f2793c9e4a1b4d66b5badcf47a5badd2e6b4b9ad2e97b9ad96c974b9acd725589acd6b5369b6eb74ba1ad3d72,0xd66d])) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_d7_5 := [[J,AB,EF,FV,GQ,IA,IS,KG],[AB,EF,FV,GQ,IA,KG,LI],[AJ,FV,GQ,IA,IS,JW,KG],[EF,FU,GQ,IA,IS,JW,KG],[CK,EF,GQ,IA,IS,JW,KG],[EF,FV,GQ,HY,IA,IS,JW,KG],[EF,FV,GQ,IA,IS,JV,KG],[EF,FZ,GQ,IA,IS,JW,KG],[EF,FS,GQ,IA,IS,JW,KG],[EF,FV,GQ,HV,IA,IS,JW,KG],[DZ,FV,GQ,IA,IS,JW,KG],[EF,GQ,GT,IA,IS,JW,KG],[EF,FI,GQ,IA,IS,JW,KG],[EF,FL,FV,IA,IS,JW,KG],[EF,FV,GQ,IA,IO,IS,KG],[O,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,JW,KE,KG],[AF,EF,FV,GQ,IA,JW,KG],[EF,GQ,HR,IA,IN,IS,KG],[J,T,EF,GQ,IA,IN,IS,KG],[EF,GQ,HW,IA,IN,IS,JW,KG],[AB,EF,GQ,HW,IA,IS,JW,KG],[EF,GQ,HG,IA,IS,JO,JW,KG],[AA,EF,GQ,IA,IS,JW,KG],[H,BQ,EF,GQ,IA,IS,JW,KG],[H,EF,GQ,HO,IA,IN,IS,KG],[H,AB,EF,GQ,HO,IA,IS,KG],[H,Y,EF,GQ,IA,IN,IS,KG],[H,AR,EF,GQ,IA,IS,JW,KG],[H,EF,GQ,HQ,IA,IS,JW,KG],[FF,GQ,IA,IS,JW,KG],[GQ,IA,IS,JW,KG,KQ],[L,BJ,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JU,JW,KG],[A,GQ,IA,IS,JW,LF],[EF,GQ,IA,JW,KF,LF],[EF,GQ,IA,IS,JU,JW,LF],[EF,GI,GQ,HG,IA,IS,JW,KG],[EF,GQ,HG,HU,IS,JW,KG],[EF,GQ,IA,IS,JM,JW,KG],[BE,EF,GQ,IA,IN,IS,KG],[BE,EF,GQ,IA,IS,JW,KG,LI],[K,BE,EF,GQ,IA,IS,JW,KG],[BK,EF,GQ,HO,IA,IS,JW,KG],[EF,GQ,HO,IA,IS,JW,LE],[EF,FO,GQ,HO,IA,IS,JW,KG],[EF,GK,GQ,HO,IA,IS,JW,KG],[AB,EF,GQ,HO,IA,KG,LI],[EF,GO,GQ,HO,IA,IS,JW,KG],[EF,GQ,HN,IA,IS,JW,KG],[EF,GQ,HO,IA,IS,JV,KG],[EF,GJ,GQ,HO,IA,IS,JW,KG],[EF,GQ,HM,IA,IS,JW,KG],[DP,GD,GQ,IA,IS,JW,KG],[EF,GD,GQ,IA,IN,IS,KG],[FG,GQ,IA,IS,JW,KG],[BD,EF,GQ,IA,IN,IS,JW,KG],[AT,BD,EF,GQ,IA,IS,JW,KG],[AO,EF,GQ,HT,IA,IS,JW,KG],[EF,FM,GQ,HT,IA,IS,JW,KG],[EF,GQ,HI,HT,IS,JW,KG],[J,AO,EF,GQ,IA,IS,JW,KG],[J,EF,GB,GQ,IA,IS,JW,KG],[X,EF,GQ,IA,IN,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7_5 : LevelN true n47_T 7 n47_d7_5 :=
  levelStep_fast (nl := 182) (nx := n47_x6) (hintZip n47_h 1411 (hintWords 32 102 [0x634857f481294a5215a50242569188631ac630846300c0300c084006b40fff00140080a05016052c00000000200002c0bffddffffffffca5631c5297e5295df,0x6918c0300c03021001ad034fd2448c6b48d634ad204fd2b4a6734a50b42c6918c631a46418c8318c6e1fc6a1cd0898d1f519df32469181094ce6948d6248d29,0x12318d6320c0300c03021001ad034a4a558d221a523591234813f4a5292950b42d292b800f0020280a0581cb00000000080000b02fe2a24691fc691906318963,0x2328dc370c63f8fe3f8ca84406840ca318c6008ca318d63f8c0300c03021001ad0348c631a4231b86308c7f1a8654220570405001c000129001214800500043,0x1cb18c094816842d6e2906bf8d62221628120b02c171b8035a3eefffffffffff9ffff8fefffc6a50c631a82328c63f8cc3f8ca84306b40d4af8c6b50ca318c65,0x421084210080083e090040104040441f00802000000084020802008020080000001103f001802f8bee0181ffffff07d1ff811f1814318e10840242246948d6e,0x6b08c231b80350c6048e73220611ac4340d044040328c41108421042108842108421084210842104210ffff68842108421044108431ffe6210851ffe6127c22,0x3e2f8be2f88c2ffc5f153fe278845917efae9e5fc9f27fdf6afff5908427fde9afff5fe7ffce621088bf2d6b5ac84593eb9916422c6350d231884318c6a50c63,0xa437d609ac17f915fffd4452bff50beba514b37ccd54d9364e732104422c5712ee4ffffffffff10846f9be6f9be6f9becffffffffffffffff98dff8a9ff8be2,0xce18123437e05fd67fffe0203fffffffffffffffff18c6448c8318cc6198631886b19863300630246440d681a0873ffffffffff8c673fc64ffdbfffffffffed,0x611ac4340d0d180e3ffcc631863ffcdf37fff297ff718c6f98c6f8c6628c091fc633286048cc3f8c6318cdf1fc63189631fcc319866f8fff1b5035a0686fc63,0x24807f18c2320c6312c6330c6618c091b5035a06868c0718fe318c6300c6418c6618c6370d436ffe36a0684346318c231884318c6b18c2118dc36fc6048da8,0x36020020e0240a0241200840441c0441100000004402101107011044000000108129fffffffffff8fe7fbfff7fd3f4a52948120481294a5604ad204812907de9,0x3f8c0e1a17fb840948004600e6398c618ffffffff1fc9fffffffffffffe8103400f804103008a7c001a863038685879c084840d39c]) (hintWords 512 56 [0x2a932b45426d649958245e4f6944a25128944a25128944a0f529261e8f4f4ac359e92e973b1e8f49e359aef170bb5beee6b359acd7764f27add484ba5d526b,0x4ba5d2e5b2daa52e974ba5d2e974ba5d2e97ae25cb6bd2da5d2e974ba5d7a5b2da0d148a45229148a2b95cae57452291471381c4e070389c4be5f2fd6c9a4c,0xbda5ef4944a251292a618f47a944a25128944a2b95cae552b95caa572b954ae552a954aa552b95c6a5525d2e974ba5d2e975f25d2e974ba5d2e974ba5d2e97,0x575fd54aa552a954ae57180e77f4f2793c9e4f2793c9e4f252603f1fdfafd7d2a152cd7bb2950a8974ba5ec897a41905297b0d80a8974ba5ebe974bd79297c,0xf767572b95cae552b95caa])) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_d7_6 := [[EF,GQ,HV,IA,JW,KF,KG],[D,GQ,IA,IS,JW,KL],[AB,EF,GQ,HY,IA,JW,KG],[BH,EF,GQ,IA,IS,JW,KG],[X,AT,EF,GQ,IA,IS,JW,KG],[FP,GQ,IA,IS,JW,KG],[DE,GQ,IA,IS,JW,KG],[GE,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7_6 : LevelN true n47_T 7 n47_d7_6 :=
  levelStep_fast (nl := 182) (nx := n47_x6) (hintZip n47_h 346 (hintWords 32 102 [0x3e6fffffffffff98df318c6318d92e4a55957e5e57f2fcbfcff2bffd65294a5ce4abffd7fffe62108855972b5ad6b22feb9916422c42f98dff98df18c42fffff,0x20082020220f804010000000420104010040100400000008808a0c0a1ffe050000f8001010034a46b025600246002c480202b01be637fe6318cb108c319bff,0x2241088421088a2280200808401e70212103fe73e020020e0240f83e101011070110440000001100840441c0441100000004200f3e110842108420100107c12,0xa388090814738801001470080501208080403888822000000]) (hintWords 512 56 [0xc2613095cbe5f2fa793c73552a92e5d4bddad4aa552b55a2964b24529745229148a45228ec762ba29148a60ab12eac60b058eab])) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_d7 : List (List Nat) := ((n47_d7_0 ++ (n47_d7_1 ++ n47_d7_2)) ++ ((n47_d7_3 ++ n47_d7_4) ++ (n47_d7_5 ++ n47_d7_6)))
theorem n47_l7 : LevelN true n47_T 7 n47_d7 := (LevelN_append (LevelN_append n47_l7_0 (LevelN_append n47_l7_1 n47_l7_2)) (LevelN_append (LevelN_append n47_l7_3 n47_l7_4) (LevelN_append n47_l7_5 n47_l7_6)))
def n47_x7 := toC16 n47_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len7 : 392 = n47_d7.length := by decide +kernel
def n47_d8_0 := [[E,GQ,IA,IS,JW,KG],[L,EF,GQ,IA,IS,JW,KG],[GQ,IA,IS,JW,KG,KU],[C,GQ,IA,IS,JW,KG],[DQ,EV,IA,IS,JW,KG],[DQ,GQ,HG,IA,IS,JW,KG],[DQ,GQ,HO,IA,IS,JW,KG],[Y,DQ,GQ,IA,IS,JW,KG],[DQ,GQ,HT,IA,IS,JW,KG],[J,DQ,GQ,IA,IS,JW,KG],[DQ,GQ,IA,IN,IS,JW,KG],[AB,DQ,GQ,IA,IS,JW,KG],[DQ,GQ,IA,IR,IS,JW,KG],[K,DQ,GQ,IA,IS,JW,KG],[DQ,GQ,IA,IS,JK,JW,KG],[DQ,GQ,IA,IS,JW,KG,LJ],[L,DQ,GQ,IA,IS,JW,KG],[AH,DQ,GQ,IA,IS,JW,KG],[GQ,IA,IS,JW,KG,KS],[DB,GQ,IA,IN,IS,JW,KG],[AT,DB,GQ,IA,IS,JW,KG],[DB,GQ,IA,IR,IS,JW,KG],[DB,GQ,IA,IS,JW,KG,LI],[K,DB,GQ,IA,IS,JW,KG],[AV,DB,GQ,IA,IS,JW,KG],[DB,GQ,IA,IS,JK,JW,KG],[L,DB,GQ,IA,IS,JW,KG],[DF,EF,GQ,IA,IS,JW,KG],[DL,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,KW],[DY,EF,FV,GQ,IA,IS,JW,KG],[EF,FQ,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JA,JW,KG],[EF,GQ,IA,IS,JW,KG,KM],[AI,EF,FV,GQ,IA,IS,JW,KG],[EF,GF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,KH],[DC,EF,GQ,IA,IS,JW,KG],[DK,EF,GQ,IA,IS,JW,KG],[EE,EF,FV,GQ,IA,IS,JW,KG],[FK,GQ,IA,IS,JW,KG,KX],[AM,GQ,IA,IS,JW,KG,KX],[FV,GQ,IA,IS,JW,KG,KX],[H,GQ,IA,IS,JW,KG,KX],[GN,GQ,IA,IS,JW,KG],[GQ,IA,IN,IS,JW,KG,KX],[AT,GQ,IA,IS,JW,KG,KX],[GQ,IA,IS,JW,KG,KX,LI],[K,GQ,IA,IS,JW,KG,KX],[L,GQ,IA,IS,JW,KG,KX],[EF,GM,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JR,JW,KG],[E,EF,FV,GQ,IA,IS,JW,KG],[E,GM,GQ,IA,IS,JW,KG],[GM,GQ,IA,IS,JW,KG],[E,GQ,IA,IS,JW,JX,KG],[E,GQ,IA,IS,JR,JW,KG],[E,EV,GQ,IA,IS,JW,KG],[E,FK,GQ,IA,IS,JW,KG],[E,FV,GQ,IA,IS,JW,KG],[E,T,GQ,IA,IS,JW,KG],[E,H,GQ,IA,IS,JW,KG],[E,GQ,HG,IA,IS,JW,KG],[E,GQ,HO,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l8_0 : LevelN true n47_T 8 n47_d8_0 :=
  levelStep_fast (nl := 392) (nx := n47_x7) (hintZip n47_h 6651 (hintWords 32 102 [0x10409ce70846251065288652986639065290652906140862404612942121034297612102d2964da364121031297f1a47716c64f7864128681a05a1687f10c641,0x3e16fdbf6d1bf0bc84c0438213018621885218c41b0fe02709ce11942a2142339c6129c2339c6771d412942339c6a7395039e68284a808d081a0280a0280dd01,0x1afc371868484084840d374d84840b64d9368d904840c7f1fc691dca2d8ca58c064190681a05a1687f28e241090810fc84f84242076126c81a7e9f090810fc84,0x1916316d92fed5fd7f5ad6b5b57a5b172605786616158842fb5bffb5bffffff6fdb26b64d937f29364dfcbed6ffffffffffff18c364dfb5b86e1b86e1b86b70d,0x3fffb7edfb5bffb71f0ff1f0b5ef7fdbffb16c5fd8bdfd7a6e9bafea4c5b34c6ebe16308bf918c0afff62dff62d8c5f59a6318c67fec5b18b6319ad7e4c6456c,0x2297a6417fde9c61ff0a7edfffed6ffffffffffb7ed6fdff7b7ff97e41f91a4f87ed6fd9feffbf67defffdadfffffffffffcbf2ffff2fca3fffe3fffdb26fdad,0x21084300853f4fffffffef4a7fffb7ff7b7ef4bffffffe96a7e94a529fa7f24fd3297e5ffb7ff4a7fffffedfffef7bc3f2249f0a5ef4b3ef4f7ec4c9fffa629,0x21084210d3fff8421085a16ffed6b5ad0842d0842f0842c0842d08424084210861ffc21084210841b0086018842108421f84210842108421084210843208438,0x294a05a1210216b5ad6b5ad0908184e1384e139c27387db3990240fc84084812048120481206e421084f90847908461084e90840843321091210810908420421,0x3f22c9f0afacfb18bd535fd7ffaffd7ad2d8bfe9ba62d8c6318cffd8c5ffeb8ad9f8fd8b6335afb29b5fe8bfafeb5ad6b62c2bc2c2bfaf4b108412102121034,0x12c4fd2c4a5895fd2b62749fb3fb5fe8bfad2b5ad6bfaf4b1085f0b3e45fc8cf856f6258c5ff4c5b74c5b1315c52c5c82c5b178c31615fe9fffd7f5b3ec5bd9f,0x34b0ae816842b0842167fec5b18b0ad818842b6335afb0215842b0ac2b5ad6b0ae410af010ac2b0ac2b10849fa7ff62f7f5bd9f6258bd535fd3d29ffd7bd698b,0x35a6b0245902b22feb5ad6b22f4b10844213ff22dff22c215b7445b7445b0845c4845856459161584210842158581fafeb084340856f085640ac210875fd7d7a,0x30ffe010c03108430842108421f804210fc21084210842190421c04210842108421085e10849f085812102bfb174fac24d075fd357ad2c242059ffb16c62d8c,0x294a529fa7f34fd2d993e149121084812043f4a43f090240fc37210210842f0842120421087e10d3fff843f0b03b0f421084210b7fff843f0b4210b68df8421,0x3721084f842167c84efc846fc846fc849fc848fc840848427c21213e10a42927c2f0f7e44912cf87e40fd29fb7e44912df849f0fd29ffffffc524491334a489,0x214f4214fc214b4214c1214c5214c8210853808421485e127c21a04842069ffd024205bffb5ad6b4242061ffce1384e709c1b320481f90810903f0902409024,0x3eda37f19109f8c7e427e117c7f1a47f16c7e17842908421087e94fc21087e94ffffffd21485294a53f4fe09fa7f008421084294842108421085e1084212052c,0x421091f148424318c6219ffb10210842430511090cffd82123e24210840902409024090240902430427bc8f213ef2121421290212147bfed211bf813e4835ef,0x3acebde8a3d08421024090f43d1d7be1fba2ff8204243dfffffa897fa8efe288ffa8122288a048fa3e8108421204278850109171090f1204217ffffa1ffffd02,0x42106f70b3ff608421084c14442133ff608428084210842108421084f1085f108421084210442fa3e8f8be27884ff891fa53e8ffd02ffc4ceb3a8ffd02ffc4c,0x3ff146f725c93bdc84bb3ff98bff1326c9dee215c8215c822105715c421085715c442103cf844210ae21084214042f88427884210841bfc3ffffe21084217c52,0x42108421084410ae217c4213c4210842f884290842608428884210842108421084fbdc9727ef7b909fbde17bdc42b885ff8bff14af725c9fbfee4b92edfffe2,0x53104211085fe3c2fe4037bdff080650806108862c805e280a21fc61010be4fdee21084210842f885f27efffffe210857212ecffd821084cffd821088210842,0x210842017a217421084450f7891f8450243d0f43d0f404210ff9c806e215ee217c5c14037fdc3fe73e2ffc41bdc2ce7202ffc4c8320180a1717c5c14c4298853,0x3bc123fcba25cba27cba23cba048ba2e8121e1ba2efe3de1bdd100dff70a39c4411f80a1f87602406f70a39c4411f84a1047ffff86f70a39c445108461044210,0x23110220300c0900420040f1440200620bbf97e5d1fe12e4e239c47084e239c4368dff084e239c442709c2709f088211084211745d1745d04212f7e3ee8172e8,0x15f18502189011848a084441284a1008008140900c0104040440a008408880000002882620080200a206080000011004009442008480210208c4e03abe0109c0,0x2350c225086212843090c11a8c3118c2090811a94312942898d24482f40461420234284a40901405e80a241084835282310862128675086a518663486a5446a,0x81108221044250942084813042108426084ca33446308212048108421090218a95313222898d3108210bc22104229042108821104411045710841106e208821,0x1e2100401004207fe0028010100a009600514058000000007a00a400005816504c034a468400000012907c601257f480435800210821204e1084240842108442,0x42108040040e0480200820202208804200840000000884020840888403884010840108408804030040088028804200840144021004200220100020080094440,0x4310c4210843090811b94a90c43708c210c42108242046e52be310dc288843108428b63244842408624204310c4812043409024484240848122420908110842,0x2d739a21084110842104410843174662108519c662108427884210852088421084210841108421084208842108421044108d411844219042184431084210c42,0x3dc052100000001000b0040b28260f8c097a4034200000009480430052b124011ac001044110842104410842210842108421084210842104421084110421,0x900524411214450241d0f4092e445224452641932404294440f401e84222840100401008a02944a2103e224050244428ffc00500202022012c007380b00000,0x10440421084810a0e7429d1544e7989010a1e112028448210850109508405080a0280a037405010a509405440a129400800a129401c052409020e93a50902409,0x420811b9c072dc02bdc11b88110180605c010802078ae010241b8021085054090140428385010890440821084810a0e74042441901084210a0e741dc750424,0xa510ca530cc5b8ca5b8ca5b8c2810c4808c2528424206852ec0400405048140482101020880a088220880009003705c20b80a0b82e000000b802004a2100424,0x9482e30052bba4011afe000423284612942329461294232946da36412942329471a47716c648284a808c28404680a0280a037405120842519ca218423116e3,0x3fff884210a02fffff1084210842a844210be410842f8842288421085f1084d10854108bf000a0080a028160a2c0000000400a80000b02d081a523501c000000,0x3fff8a0287c42fffff0fc421083f0fc9f27c3fffcbf2fe9f843fffb7edfd3e21085b1084217e7f8084210842108421084217e7f87ffff8842108421605ffffff,0x105295e587e1f87e1f0a048120280948824c287c102fd114f891ffb50dffd05296949fc42ffe7f8084217c5f17c5f15042a427387ffff8bff17e82163fffffff,0x21f843f06fc2178884112412048424085294a420884240822408424084204217fde8421054150f421e59cca8794bf43d08796732a0a547fffffde8463e5fc0b0,0x3f8620183df886218c4310fe0320e021985e198661986617bde420424284252842420424206852d02420424205a52b5ad6b4212109f0c02180484086052fe1f,0x48120480884820848789021084840bf4f950ffffe810842123e26884810908f88b4f950ffffe810842123e280848fffff0cde10ce61fbdff0ce61fbdfffffff,0xb4a151ffa05ff89ef423ef2d3e547fe817fe2fffff0a048120280fc8827c28109052ffff6a1bfa23ff8221fa205b1210847d1f4084840842108424084510848,0x2210442f9445289a42108469022105a121081694ad17fe28108421264090429866121081814b317fe284e137d1e84211f47d0f1210f1145f114422fc487a10f,0x4210a6209081ffff310842ffff310842108422085f1084510842109a2109a210a6210a021084208442084421108129484297e408841090a5a84210844210441,0xa1290a1414a884e1384e130a04812028294a10a045220a5120a5220a5220a5220a52204410842104bf088421084110842108421144210842093e1fffed10842,0x18bc418bc418bc418bc41804418044110442088251081f11025108222044202142142101404a1294280a101284a4285052a02840425285052a1ad6b42442261,0x1120bd014482f405e80a2410908109081a7ffb0100107c120501209004202208822088000000211008408231380f1f80517023110220300c0900210403104c31,0x6428c2110c9f08c211848408de52ec6e18beef886121023294661cbe6fc86da364121023294711fff1ffc71a47716c648905e808ca141501188729050512023,0x2210441288411881ff000a00808088160a2c00000002a1ef401e0281e07800000000002e00040bb800102d081a523501c00000002520f8c014afe90046b00024,0x8109081a6e9b01001048120501209004202208822088000000212008408231280b1f8231a0231d8220682209002104e21fc620fc620dc620dc6209022090220,0x325f7e3e8e7322bc25914a5084a10f83f0b4390fe218c8309ce109ce1bfeff09ce12fcbf2dcbf1fc3f1847f1fc771fc651fc5f3fc611fc7f1dc7f1947f294424,0x2327bc25084a5084a52d241dd02d9064d0fe218c821094a5c8421294b9084210f8a1a78b92e77ef1739df825c85b92e4b996739ce73fcf825286252e4b9f94b9,0x24090000003e0680129341200412004012148508424213e10842109081a6ca5dee94dfe9fdec24205a52c9ad97dbf949b46c824206252fe31ffe3fffe348ee2d,0x36bdac2bdac2b84e7084e70fffff04e7304240903f290240fca2d036208822088220881a06c4150d60407c9f9841ff9405ffc1ffd014ffc11881ad0631390240,0x3e0f8020f8020f4fd082e6bf2fcb04c100781f5fc0b88220883c08ae80a462000001811649857ff1565f7d718afe06ada0fae9400842dafcb5ad6b02c0bf8160,0xa0083e0080a5294b3997ff297ff04c050141f07c1f282208c4a02c4b1044000000129004984118c7ffa029ff83e0681a0f80a503deff80a0f83e000000f8000,0x8091020c97252f8bef1739ff805014190641f078a0280b1297250781100000004a5014a1014b9ff8a0a78a0f80a0680a0f9405794a0c83c0f8000003e0003e0,0x21210342968020020281a0681a188484082202822088200001a0210902140529010210102101001010010010808409005010040000007e0400080201e420020,0x1bff7e4d5d3f46fea1ad48bf93ed0affe2acbefadad5d29ffb7f5ffbdf5ffebfcbfffca2bffe3ffac421497e5ad6b5c9ab97d725ca415fff25857f92ff2584a5,0x3256e732cc83923499095adcff34fd33ff94b92b5a5fe73ffffff94b39fca3ffe639ffdef7cb396c9b26b7396ca41ccb216fe4d949be6fab45b57efaf7e5fdbf,0x192e4a56b4bffe73ffe5b92b725]) (hintWords 512 56 [0x1a0d0a05012140a05070b81be5028140a0da65914a0241209048366f0d9badc6db6848246cb61aed66a8d86cd46504c261369b49a2d067b399acc65b282613,0x1a090482429b9468347238c68341a0d068341a0d068241a0d0a634710d04a24128d0683e1294c4a3e128d068db1f0947c341a0f87ccc128d06825128d06825,0x273719e24150a9ce2a150a854ce150a8545028940a0e6280d0682a1a0d068511a1405451280d05430668a86030280c0a2501a0d0602a15140a0341d0c06034,0x76940a05028140485028090542a15144a02a728d054516f0a9a23027bb054eb153a8a05074944a25028144a25073b98a0e471ba0a05028944a2516eb409c50,0x150a9a62a150a8542a150a8542a150a8a05028140a0341a0d068341a1446850289406830181406856150a9d2ee150a84824120a8542469140a05028140a050,0x2f984c25f2f97cc05f2f97cbe5f2f978b05e2c17cbc582c17cbe5e2f3bde0ef0904824120984c26130984ca0501a0d068511a140a2501a090482a150a8542a,0x2f998bc5e2f17cbc652f97cbc5e7a995e8f330990c8613198cc26131984c26130984c25f79178bc5f2f188c45f2f978bcf12f97cc2612f980c05f2f984c25f,0x381c4dc2139884e621381c0e621389c4e7007f9b8da13359adfcfe359adf8fd7e3f1f06a353cdf6fa31188c462313e5f06131188c46130984c2677b989ec5f,0x811e4f27a3c9d4f0753a9d4ea753a9dcea753a1d4ea7339884e62139884e675399d44273109cce673109cc4273809d4e675399d4e82139884e670381c4e271,0x381c0c07038424e070381c0e271381c4b05883084e070824204271389620f061204848121204a0a12829cce673399cc27043d1e4f479399cce673399cce703,0x88c421e6d864386030180c0610d180c2187f3f9fe1870389c4e071109c0e021389c6170a3a9d4ea753a9c0e075381c0e0753ac1c3a70381d4ea1d3f074c070,0x454b1072b4184c6d2a1b4a651279349649239148507201b20c2630180c060308fc78603088c7620768e1d8ed0f8dc6a33188bc5826130984c26138ac522712,0x454f1073b41a28ae572bcc4ae572ba2915279d15cae83454e507172bc5a707641cdc26760984e6c6d9acd2673236cc5073036a0e5f218f9b4da1309c465d2d,0xa742a0d01065341cfd0b324294ca72d942167d219ec61068a45229148a])) n47_cfg n47_l7 n47_len7 rfl (by decide +kernel)
def n47_d8_1 := [[E,Y,GQ,IA,IS,JW,KG],[E,GQ,IA,IN,IS,JW,KG],[E,AB,GQ,IA,IS,JW,KG],[E,K,GQ,IA,IS,JW,KG],[E,GQ,IA,IS,JW,KG,LJ],[E,L,GQ,IA,IS,JW,KG],[EF,EI,EV,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JE,JW,KG],[AK,EF,EV,GQ,IA,IS,JW,KG],[CP,EF,EV,GQ,IA,IS,JW,KG],[EF,EL,EV,GQ,IA,IS,JW,KG],[EF,EL,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KB,KG],[P,EF,EV,GQ,IA,IS,JW,KG],[CS,EF,EV,GQ,IA,IS,JW,KG],[CS,EF,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KG,LB],[EF,GQ,IA,IS,JW,KG,LB],[F,EF,EV,GQ,IA,IS,JW,KG],[F,EF,GQ,IA,IS,JW,KG],[H,EF,EV,IA,IS,JW,KG],[EF,EV,GQ,HG,IS,JW,KG],[EF,EV,GQ,HO,IS,JW,KG],[J,EF,EV,GQ,IS,JW,KG],[EF,EV,GQ,IA,IN,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KF,KG],[AB,EF,EV,GQ,IA,IS,JW,KG],[AT,EF,EV,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KG,LI],[K,EF,EV,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KG,LJ],[L,EF,EV,GQ,IA,IS,JW,KG],[CA,EF,GQ,IA,IS,JW,KG],[CM,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,LC],[EF,FK,GQ,HO,IA,IS,JW,KG],[EF,FK,GQ,HT,IA,IS,JW,KG],[J,EF,FK,GQ,IA,IS,JW,KG],[EF,FK,GQ,IA,IS,JK,JW,KG],[L,EF,FK,GQ,IA,IS,JW,KG],[EF,GQ,HJ,IA,IS,JW,KG],[EF,GQ,IA,IS,IW,JW,KG],[EF,GQ,IA,IS,JW,KG,KN],[AM,EF,GQ,HO,IA,IS,JW,KG],[AM,EF,GQ,HT,IA,IS,JW,KG],[AM,EF,GQ,IA,IS,JK,JW,KG],[DN,EF,FV,GQ,IA,IS,JW,KG],[BU,EF,FV,GQ,IA,IS,JW,KG],[EF,EL,FV,GQ,IA,IS,JW,KG],[BY,EF,FV,GQ,IA,IS,JW,KG],[BY,EF,GQ,IA,IS,JW,KG],[EF,FH,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,IS,JG,JW,KG],[AL,EF,FV,GQ,IA,IS,JW,KG],[CD,EF,FV,GQ,IA,IS,JW,KG],[EF,FR,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,IS,JW,KG,LD],[EF,GQ,IA,IS,JW,KG,LD],[G,EF,FV,GQ,IA,IS,JW,KG],[G,EF,GQ,IA,IS,JW,KG],[CJ,EF,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,HG,IA,IS,JW,KG],[AQ,EF,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,HO,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l8_1 : LevelN true n47_T 8 n47_d8_1 :=
  levelStep_fast (nl := 392) (nx := n47_x7) (hintZip n47_h 5542 (hintWords 32 102 [0xbef1739ffb25c94adc9725ce7f9f14a5297392fbfff4b39904a5c94a1c94b9ff8b9a78b99173f2973129725794b9c97dfff9b9cfff2fca5f2e645097e591439,0xb4f04a4593e15d29e2957fa7cbfffbfffafff5b57ffb7ff5969f2fffef7febffd715fff1ffd7ffffe210b7b5efcb5ad6bdac2bdac2bfafebfed7fdaf25c94be,0x3ff594a5294b9cfcabffd7fffff5094a55fca5285652e7655ffe55b7e55fca55c4a558842d9565cad6b5afebfaffb5ff6b2ae450afe5dac2bf17c52afeba78ab,0x3de9afff5ffff99084ff8ab2f88b0856df916df917321171211621088bf2c8b5916b22feb9916422c8b0ac8b0af25c94a5594ab2d3c5c957f2fcbf2e7ffcaf7f,0x3212e439ce739fe7d129725ccca129425ce4befffd0ce66428425c84252048509721f0481207219902420425f0434090815f8ab2f96127c3ff7dabffd612103f,0x2709c26529421094a4294a4294a4294a4294a4294a42948121425284812048120664090812142129421294a108421294250d3c5c9734f07c50fb39f3725c972d,0x1f07c1f028025801f30000002b0003f3003e0380c0e801f001c0003e007c0002c0b04800c0000094252842509485094a5284a5094a52b5ad684a5094a52c270,0x109ce1df9fa7fffbfef7e007ffffb1808831dc33bf67ffd3022000186333f4a7fee77c46319ce07cc0630c6fffe0f8000ef7fdffe9fa7c00f83e060000,0x3ff0018cfb3e25897034cdf31cc001980f8226f80d103ba601be0f801f0301d00000f8280f81c0f980e7000000000f801f0000000200983e0383a06000600040,0x3e0f83e00001f07c1f1801f383e0f800000200983e0303a0f8007000e0003e007c00401000000037fe6f98dff999f37d80030c637fffffd4affcc030960330c6,0xe3fffff1fce7f8c1f07c6700c1f07fe0f806038fe0f80000003f20c9f08fff18bee1bbe21ffe039c08f83e800d081a0080200807d0047c02185024047fffc00,0xc007fa007c00f801f0024000300000f33c000e98e6f9e4701c1839ce7f9ce7ffff101c00024e7497ff2fcff39d20f9c0a7394949cffffc0707fffffdff7fce3,0x3fffffe73fffffffff47d1f84e70000dde9b1207c118fc11380e7383ff01fff000e0f83e90012507c1f380e900140701290001f003e0000000560007e6001c1f,0x3fff9cff47fff47c6840d1f47d0747fe8fa3ff0fc8327c23ffc62fb86ef8878f98663c472fc46739861408624047fffffffffffffc00f9cffffffff9c07f8c1f,0x2766b7edfc4d6036d1036c0b020d9c0308408405600ffffffd29f8426df83e0fcc1304ecd9dae4b90e338fffffc6738cff3fc7f39fe33fcfffffff1fce7f8fff,0x8d210842348d6b5ad6b5a12188424c8421093242709c2709c2709888120881213e421084210842108421084212e421084000f33fe75e9a66acc11b467603676,0x3e0f82c00001580084003e0f83e0a00000001f001a00000004c1f01c0607410002a00040000000210872108727c842109523882210822508421094a528121086,0x1a02108421084a5294010040340d0340d2008080200802000000021004200802008020000002e0000802109f21c07210022100e2081020264004020080105800,0x216b43ffffc16b5810681a0fb5a0683ed0d6006d820f83e0f83e084016681b607c1f07c1f0000000000035b68020080200800c034000080c094a000340d0024d,0x3ff9b19ffffff67d8cfb3ec6318cffd9f633f1fb18c8b3f5ffebffffecfb98efb3f1fb9986619f318dffcbff97fff97fffffd9f67fecfb19ffb24cfcbf285ad0,0x3e767fffffff5f9cfffffff8fce73c4ffafff5ffce73fcfffffff8fce779f07f9ce7ffe5ffcbe73fff2fcbe73cbff97ffffcbff97e5fffeacfb3ff67ffffb18c,0x2c187fffffffffcdb3b4ed3b5bf6fdbf6fda7fb5bff9dadfb7ed39dab3b4e7664ed365a738da33858308db189ced6b5ac7f9eb5ffebff9cfff9e7f99eb291d87,0x19f0180cf9bec630c088186318b4a146a3fcff1fc4b319c6fac43338c071be2180cc31bff303e0633ecfa1685c2d6842d687ffffc2d6b5a109c2709c261ac2d3,0x20637fa7e9cc737cf2380e0f9ce739cfff9ffd880e0498c92d285f9fe7480e93fce03a527139c24a4c6fffe0383ffff7e2f8be631cd034cdd318df318dff9bff,0x3e631be737cccf9bec3b126324b4a14e749d3f3fd6632d2931bff633ecf89625d60637e6631cc637cc60480637c063622607c061197ff98405c806363e601e67,0x3e09ce766cec20882731cdfffffffffac31985a50a339c6a17dce7744c618dfff7bfefd14452139c0c639ffff8240ff4118814053ba357d4e00c1ff80df398c6,0x3e03441f018465ffe61016037c0631e67fceb0840d037fb298260fcda6b4ec66fd8c88220b5986333f3f90802127f982a1a9084987ea57fe2fb9cee898c31be0,0x749fe70048409d293a9ce525273fc0704fffb3676b86e1818c637ec637fffb598631824207ea57c4b31a86faccc31a73659acb09625ccdf31cc631980f8186,0x26119ce3539ca840e79ce766cec80a0273c2069f4cd982c09cec08c40501493197e520060ffc0799ce73c0fd31cd2380e0f9cf639ce7fc40705ac939d3f3fce9,0x2018003001d00be0f880200802008000001d0001d0040431801318073181d30806318021084030220301c0080401002081cf0aced66fdbfb5a073c0a1a9084,0xdd47fff47c6840d024090647fa8623bd0a8835282310862128675086a518663746a5446753861408624046afabe61184611840300c0300c2018021300c0300a,0x84210932108424c8c52a626304c31a6210482104821109f20844128441084211844b88822114350d42508621284337cdf1a8c3118c26759d1a94ae8c4a50986,0x220880a66986638cc6318c6e8cc232ce73086b71bff12c4bffd0d4184211d4421d5f2288457c812084420844108821284a118c4218cd218c431886519a231841,0x3a6989665884b040c0003ea5416632cd0318d08822009881f98e6318c631821308cb6c0c20ae068405b82c5012e10306e1ffc0a302139c000598cb328c637cdf,0x14af914119ce308d4252fb05086b52be73a9ca8405b82c5012e104050130010318d034c26207e6398c6318c699a739ccc1b8400fa953598cb340118804b310c4,0x14a5414a529502854a2114119ce352be73a9ca9ce7340501529505a94bf80130462012d4450caa289635884b5414a529505294252fb052c1f042208814a54021,0x280f81c0f81c6700c1011840059f01dc703182045ce008ce7018060180700c07000c001808818030040a6c1fa03e0700c07000000040930207b0400818000180,0x711894e7087fa53e37295f1986e719cc1a9ce5318c60dca530711b9c75086a7394c63188dd3e8a0d0818861409011a1c852288a310c4318ea3bee338ce338c0,0xc4210c469084211ae7358e73024110846108421184639cc639cc6318c110241102421084210842108421084212e42108450d430b883238237386e5394e1a9ca,0x14a04273800027384a51bee37ff10441ff880207fe5734bf1b8e73b86e77cc67306e39c073b9c3018cd421c4210e4210e4f9084211c411084111c421084739ce,0x8408ce71846e7380c83823039df39dca50508082100001f52a027385381a103441104202a401880810804840fce7a421f31a810b1d00320c08406306f7098c0,0x630046418c6b1d0601806018103181004200308d6f1a0a398f031a86e180601bc0310c681aa0e5294e839ce6404e73840f82110440a8395080a900620204201,0x31fc0300ca398fe31a86e1a46700cc31810800d0818d081a508421294250842d095a5094250040c684bc684046b425091a103425094250942509121031bc63,0x131499274c83f0092f17c014a7e31a5294a529024094a40907c034fc034a41f4a409480090246948c09024634a5293253f0250f4253f18c6307c7f18c7f1fc7f,0x6840d3f4fffffffff4a7ff07c1ff8129f9c1f07d20481294a5204813f027e0ffc1ff83e9483e0f8000003e04a7e00808920029c24e932629101c970049ffc0f,0x13f77d294a5294a5294d13f4a4494a5ce1fd434fd3f4a7ff4250000129fa534f8c63183e3f8c6312c63fa86018060194731f46348c0300dc01b863021001ad03,0x6918fe9025294a5c94fc0943d094b86318c1f1d0631fd437386300c0300c084006840ca398d831a4601806a00c431a0681a66928d894a7034fdc34fc6e18c09,0x7f18060180691cc63fa863fb86300c03f806418c084006840c7f1a1e340d5f1a583ffd494a5294a7e9fa53f50d2258d264fd29ffc004a44b4aca99a46c4a531,0xa421085225242108421084b91292106348d2318dc94a93f0253f4a5294a5294a4294a4841fca34a5344fd2d4fd29425009cd29ba52428c631802118fe518c7f,0x601806500c231a068190840a4893a709490a9f95c412489110a4216894d0c4224c9690a4215a94b5ad6b4293a4897a524226654a5294cd334cd331102912424,0x104011001a1034010040100ba00820084240831108371043680c33008329401408624047f18c6307ca32106318fe3a0c0300c03021001a10348e031a86e,0x634fd294a529f9469084694a7e9fa6a9fa5252a53f4a42318d291a92e4fd204a52949129f81287a12928ca329085194a301005194030340d28080180a380200,0x12901866725c6499c370108030ff3fc0a503e552bf35286948c00729873a98c48120ab5b55304b52b6afafe637c4b4fd43fa92258ce7ffd1f501ea4018c12c4b,0xa368c6330dc3f9c633986388c6618ce31fc6338fe81a10347c6840fe7f9fea0014c39dd56b6ae6185f739ce17cc6f9cffff7a2689a574cbf1fd2f4fc6002940,0xe338c63180e338c6338ce348c6319cff19c6038d23]) (hintWords 1024 51 [0x8a46c57520761d88a2288a5148a505402288a51c8a2288315c574e1344cc761d9461d87620c572288a4a44c2291a15d451d8761d883510301d830464300c143,0x15354846245515414f5394d1d073350761d8762288a2288a2285715c5715c8a2294c2288a2288a2288a229422288a20d351d87615c8a2292a52d4a2288a5244d,0x46119652196458c865896123d20280d50e560118461cc2057c775788f1cc365755c56d5a565580802024d575589308095255555514f0d8931cc730d82024892,0xd7290350c0301e9785dc7a5d9751e87a1e47909425094251e9742896b5cd720e971484790f83e5c16f5b83e5b43e1e96c5ad6a585542883a1ccd65a56859d66,0x886056b5895e555501104448ca62883b364a20ec3b0eca2110731cd8460c9a0e98260473361805fd7e0f8790f97d5f09a5eca45e979288a25a9220d4730d435,0xa6298a62984428844220a2288442884428844289240eca60ec3b0ec3b28844288442218e0f96b6358c288a262ca6288a662989298a662187288441108861985,0x461184611846118da118460819c0819b6699961d7b5942010c4310c4366197659865e9641cd956512664d9264585609795b163544731cd252219063c8822088,0x250d435269a0268461189a1199f268461199e1199d2684626846119992689a1184611846659916209a2696d11956118461184649c1211846268461184611846,0x436a9a96a1a7699a5691a3689a10959a0f83e094250f8250f8250f8250f9976498a6257c0f96657d57548250f8354a0120d4350d4350d4350f8350943536c3e,0x206c1af6b8360d4730d4350d8350c0306ada569046118461199b611755bd586b529160733744c081ac081ab62d835f56e59c200815310c4310c4310c4337043,0x1bd6f18f5dc195a4731cc200806069c9a268205a03618036081bb1809a269ba1cc736e5ac698461199c5d9704a835378356e1b76d9b56d1b31cdb2081b167c9a,0x3e4b46e0f83e739cd401cc72d2c2bcff2bcaf728914ac6e6a9a0724731cdc8269c7719c51cc350d5b26a446119905e15971046119c3709c11cdc06e5bf6a1be,0x7976cb25c479769d91e9d875dd65c479288771ddd574c770943e0f8531d03e14dd21d1d42c1d3749011dc771d1d11d045729d0245cd245cc245cf72c5415025,0x13040def7b9ed2d1ec7adea7a5e8794b17586d4086c1ade7799e57907a1e9e37887a785e077dde1e87a1e5dd1e4792c83a2312f1e48c2308c2303a0e83e5c5dc,0x1f21e4791b4798149e2786b1ae0480de91e47980a014c479801ff7f1ed79c7a2047a7f9fd7f1f17edfa7e5f8799d87e1f07a1f77d9f57d1f31adf27c5f02d1d7,0xf9dd0f9320fa062789e])) n47_cfg n47_l7 n47_len7 rfl (by decide +kernel)
def n47_d8_2 := [[EF,FV,GQ,HT,IA,IS,JW,KG],[J,EF,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,IN,IS,JW,KG],[EF,FV,GQ,IA,IN,IS,KG],[AB,EF,FV,GQ,IA,IS,KG],[AT,EF,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,IR,IS,JW,KG],[EF,FV,GQ,IA,IS,JW,KG,LI],[K,EF,FV,GQ,IA,IS,JW,KG],[AV,EF,FV,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,IS,JK,JW,KG],[L,EF,FV,GQ,IA,IS,JW,KG],[EF,GQ,HR,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,KJ],[J,T,EF,GQ,IA,IS,JW,KG],[T,EF,GQ,IA,IN,IS,KG],[BT,GQ,IA,IS,JW,KG],[CI,EF,GQ,IA,IS,JW,KG],[EF,GH,GQ,IA,IN,IS,JW,KG],[AT,EF,GH,GQ,IA,IS,JW,KG],[C,H,GQ,IA,IS,JW,KG],[B,H,GQ,IA,IS,JW,KG],[EF,GQ,HW,IA,IS,JW,KG],[EF,GQ,IA,IS,JO,JW,KG],[H,EF,GQ,HG,IA,IS,JW,KG],[H,EF,GQ,HO,IA,IS,JW,KG],[H,Y,EF,GQ,IA,IS,JW,KG],[H,EF,GQ,IA,IN,IS,JW,KG],[H,AB,EF,GQ,IA,IS,JW,KG],[BB,GQ,IA,IS,JW,KG],[BJ,EF,GQ,IA,IS,JW,KG],[BQ,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,LF],[EF,GQ,IA,IS,JW,LF],[BR,EF,GQ,IA,IS,JW],[EF,GQ,HG,IA,JW,KF,KG],[L,EF,GQ,HG,IA,IS,JW,KG],[EF,FN,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,IV,JW,KG],[EF,GQ,IA,IS,JW,KG,KO],[AB,AQ,EF,GQ,IA,JW,KG],[EF,EL,GQ,HO,IA,IS,JW,KG],[BE,EF,GQ,IA,IS,JW,KG],[EF,GQ,HE,HO,IA,IS,JW,KG],[AP,EF,GQ,HO,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,LG],[I,EF,GQ,HO,IA,IS,JW,KG],[I,EF,GQ,IA,IS,JW,KG],[EF,GQ,HO,IA,IN,IS,JW,KG],[EF,GQ,HO,IA,IN,IS,KG],[AB,EF,GQ,HO,IA,IS,KG],[AT,EF,GQ,HO,IA,IS,JW,KG],[EF,GQ,HO,IA,IS,JW,KG,LI],[K,EF,GQ,HO,IA,IS,JW,KG],[L,EF,GQ,HO,IA,IS,JW,KG],[ED,GQ,IA,IS,JW,KG],[EF,GD,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,KK],[Y,EF,GQ,IA,IN,IS,KG],[BA,GQ,IA,IS,JW,KG],[BD,EF,GQ,IA,IS,JW,KG],[BN,EF,GQ,IA,IS,JW,KG],[EF,GQ,HT,IA,IN,IS,JW,KG],[AT,EF,GQ,HT,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l8_2 : LevelN true n47_T 8 n47_d8_2 :=
  levelStep_fast (nl := 392) (nx := n47_x7) (hintZip n47_h 5707 (hintWords 32 102 [0x1a523539ca29409482a399124aa66419008400bf014a00006948d4572a6581ce548120094a12c0d4a1be637c214b4a36952108ce72951f281e540210b86e1,0x6e00c6a1a86a1b86070d2328e8318c4b18dca18c431b86370c6218fe330ce3fa06840c6840d0c1ad03ffca0016073c27309081840d4a1be637ce79ce73b86e1,0x3e36318cfb9df88dce745c367fecf8fe367dc377dc388dc3c3b031ffe3ffc6a5291fffd1f47d1f1a10347d1f621886306840d4350c6c1fc6a28dc318d231abe3,0x1254b93f4fd2c4fd254b9ce4ffe9fa7ff39d3ffbdff2fffffffff7b3e94b19f4a5ec2a5854b19ffa7e94c5314a7ac4b3e967d2efbbee1b86c67ffffffffffc7f,0xf5200c6096258d4318c635147418c6a10c6e50c7f198671fd08e8d081a86a1b06348d4300d4018d4918c431c46350c6e18d0340cacffddffffe5fffff67d2c,0x1c921064227ee184840b99f17dce7385f31bea5200804e73988220a94557fe550d291a940f814c52949024012942a62d4a58969a28745244b1fcc6fa9452a3ea,0x18a528242054c12d4aa2bebf98df52a736304b12dca1a52352be002809483e35092bfa5421ac084014a7b9234fdc3738a52a8aaf95c5701c0ffe690240c529df,0x10f1a06880d08194a551545717ec528a129425609ce17cc6fa9452c2020882a57c654bd251b8bf000bf015384941f194290fd2508c3f0150f414055294c57d5f,0x6019403195231846320c6518c831a06818c651a463195c518fe357c6e19463f806318ca3f8c181a46108c7f28c631846320c7818c231a86e1fc6719c6540fe3,0x70280e000e007c1101c0607c05f81ef01c070280e00000008010080103c0007c0518c657146318ca508c6428c631a86e1fc6719c65422634206918c6a19465,0x1ce540e7988a1288a1294a52bca4294a73954422887392e42108439ce72a9ca39ce7f9c0701c0739c0701c070808738027300e7380e7101c73804739c0507c07,0x14e728e50252007fe03a4e4392a799d2739ce7394a7384a7394e7294a2510a2514aa2154a39d46390a6394a7394e729ce739dc7504a4290a529485294a539caa,0x15f5455f67fecffdeff97fffffffffffffbd9f67d8c51d47fa8ea57d4a57cfffa8ec5295ff9cff380053c0e73cca5fcc27284e731e86398c799c27b84003a527,0x10218901184a5084840d0a5d84840b4a59368d904840c4a5fc691dc5b19064178432094340d02d0b43f886320abeafabeaf9cfffffe5ffffffffff2b185fa95f,0x6508c252846528c252846528eb5ad425284652966384e1384e13414254046840d0140501406680a261084a339423084622b86528865298662cc652c46729061,0xac297e00741188020538a35154100c17b818529425284ac294bf07c0c294ac2b220880a519ce3595cb10ca1281ce28860f98c5614a5b82e06311b2ac4542c21,0x220800006808424084040840408404084040040400400420c1081200802008000000fc08079080294ac294ac2946738c4570be6317a5297bd450b479505094a1,0x10040000340421204201e4200442020410200202002020407c842100401080210000001f81012210012102121034a528020020681a0681a1884840822088220,0x2042020020200802008001000200882003002024010202e0b82e0b800000040940207c04008200002002108421084a7ff40100407c0d0340d240842101007c10,0x711c2072847084210842088120828d08188728050f809011a0882208824104440902121021214fd3e021080801a0681a068404210018340781c108080e83802,0x2e06318cf9ced5b9cb698cd12d846020c8096063562134525b4a4190a3094832102321065210a32946e18a0e80865210a3294661fe068406da37e5210a3814b0,0xa52fda56b7edfc411035b705c1f6b5a339c66738cd319b01c0e701cf020c052b5e86a24d6b280630100b0842303f295800358c631ac67dac882206b6e4602ec,0xa55891446d742fca0014a9495ad297ed094a100185e95a501620200a5bdca04a4a9494ce719a6334a5fbdff7cbed3a4a42820581d20ffc052802420400677ac,0xa04a4a94956e72fe6350a55885f16d7412ca42820580960614ac09081eb0a5ffc1f030ac6158c8822067e94b82e06318c19ce35b9cb10d84701ce80860f98d4,0x142090c1328d2118c2090818a95f13222898d21483f104411044210841107e208a41294ac294bfa30a9494ac67ca56320129485284a5617e00140588080296f7,0x4c0300c02802101820300007c02f83e20080200802000000300003001610046040c61c0757c02138116080c0180603802100207898010241600245042220942,0x14a133e637fe8fffe8f8d081a048120c8ffd0c47fe15106a5046210e425094339ce21a946198ce1a9511a95f18502189011abeafb04c1284a103e0f8140f80c0,0x84210932314a9898c1326634e621488123c821048217c8427c82110825088210842308971104421c671a84a10ce211ce219be6f8d4737c623184cfb3e339c62,0xc6ffc5f27c44128441084211844f8882f904211d4421d5f22944229552048211082150821108212be2a284131086334863108633486519a2318512108424c8c,0x142328d5118c26295f13182618d5104411084210441f8822f84a150441a8aa130601606a1154415115fa088257c5f508c4334ca37c463098424d8a57c4c6099f,0x4b39ce739ce710846398e631cc6398e63a94a17e8a508ea39ce239c4751bf467ce739ce739ce731be71294216fff17c4711c4711c4611c4a12842f8982dfd42,0x3a0003a0100201002051ced528e73a9472854a2114119ce339dca6fd5f829ad41141ba901fb4e75344b52b6afafedf98c6fb44b511432a8a258fec63562,0xdf4751ba3a8ef98c6318c6300c0300c031806018cc0300c03806300c60180001801318043041d31807318023180630806018060080e303fb07fe0f83e0300c0,0xc11b8c3318c630cc6398c330cc2348c630866318c3318c619866318c2198c63769df8dc73fc661b8d131866318c6318c8dd3e8a0d0818861409011a0c8320c8,0xc2318c6318c631a86304c2318c6318c6318c6318c6318d1318c634cc42109373a66318c6318c2304c2304c42108421084218c6318c635c842108719c6131864,0xe73fce6318c2dffe2f88e2388c237c4c16fe6718c6318c6318e630842318c63084631846308e6318c23184611846108c2118c6310c7318c637cc421086308c6,0xe071c40380c0300e0f9c01008020040718c6301c6718c6719c6719fe338c0719ca368fe31986e1fce388c671fd0342068f8d0819ce7398c6318c6318dfa33e7,0x6b40c721a1e340d1f39ce7fffff39ce7f9c0701c0701c0701fe0f80e701ce0f83e038000383ff07fe0380e0f83e000000f8000f802738087080e7380e730047,0x6730ce718ce33fc6738fe81a10347ca368cc319c6a38c431fc7f1a0681987f18c63198e338c6312c63398661d4a31fda31fc6330dc61b86337c6738c7ff8fe8,0x84214e739c2739cc739ce739ce739ce739ce789ce739e672908539ce79ce7339ce799c4709c4709ca42108539ce72108439ce7b9084210e330c6318cc719c63,0xb32107121061408624046718c6339ce339c6318ce338ce33fc6738da81a103434e3a8c661b86538c231fc7f1a06819c8709cc739ce739ce739dc711ce711e85,0x6738fe81a1031a1031ad0347ce338ca42146738ce43946738ced3b4a42146738e739ce7339e73410844146840d0441107412e82208439cf520c4420dc410ca5,0xe7f8d1fffd1f47d1f1a103419061a103fa3e8ffce338c661fc6628dc318cc31a8661986e198e330ce338c6312c633986310c6e18ce31886330c6738c6e70cdf,0x3ff798df31be637cc6f98df398c6f9be6ffcdff9be6f9866198df318c6f98df30cc6318c338ce337cc331cc330cc3918e319946ffffff98df198c3318c6f987f,0xe351c633986310c6618ce31b86350d4340d0331bff37cc631be6318df39ce7f98e6318df31cc5ffcbf31be6318df31ce73fcfffbdff2ffffffcdf37cff3bfff,0x1463b8e420ce43fdc3a87e4213e131be2fb9cef894afb9df6fd9f67d0e435ad10441fb4e330c6318cc719c6319c4319ce319c67f8ce71fd0342068fa86a19863,0xc6fffe6518c12102630966350df59946fb3ecfb5a25897f6b8c331c66318c637c6611967398435fcdf33508318c771c67fb86e714a5314dff9be6338cd318ca,0x21784e1505c1784e17c431904e318cae38c6319ce118ce718c6338ce338cff19ce32a06840d0d38c6330ca329c633986308c6618ce31906328ca340d03298c6,0x12f4892e0392207d260193f01ce92fc0ff83e948140f8000001e04a7e07bc400a44997c20094e10a88151cea090e139ce73b8ea0908189cef53a2a89cf20c82f,0x15339e622c8a12bca2284a5294a5294e72a884510e725c84210892a4a55394a7a53f503e02bc094bce070149024093a4e94a40907d204fc01490044841149927,0x3e6318df328c651bea3a94752beaf9ce739ce5298e129ce539ca528944289452a885528e7504e4298e529c85394a739ce771d45290a4294a529485294e72a9ce,0x3f1a47716c641905e10c8250d0340b42d0fe218c826f9be6f9be637cc631be637cdf318df2ffe5f98dff98df318c6ffdeff97ffffffffffe6f99fffffef51d47,0x3004020f80a0f83e00000080000800212009008210380e568050701d010200300c0200210040f1400204830004a5084840d0a5d84840b4a59368d904840c4a5,0x280a0280fd0143421094673846108c4570ca510ca530cc720ca588ca568c2810c4808c2528430807e52fc10840010140d0340d08410082002820080200001a0,0xe71acc6588660982e31443098a5f9bf0317ec294a60dc28d95622a17ff8423384612942339c6129c2329ced19da7684a508ce71c3f0fc0e76a0a12a02342068,0x731cc6294c630ce7188ae150a5fb0a52a285a3ca82fe812942631cffffccd37e810a9c51a8aa0847f84281bdc2631cc131425318c6298c6318c6318c3]) (hintWords 1024 51 [0x6b1ac9e2786b1ac6b1ac6b27a0927a081ac9e2786b2789e1ac6b2789e7fdfa1adeb77ddb279754d06d4106d1ac6b2786d1ac9e7793382a091e87a8207a1ea07,0x21384a118420b83cb983a0d065f3789771ac6b1e87a1ea0c7846d1ae0b1ac9e8289e1ae062789e1ac6b279fd1ade0279767646b4d46b1ac6b1ac6b1ac9e1ac6b,0x7b1ec7b1ec7b1ec7b1ec941ec7b1ec7b1ee1c250941ec7b874ba1cc73870250f83e4dc3e7921b8687a7d5fb1ea191e87a1ea181ea1785a158506b1adec78d78,0x256683e0fa22666208862087e1e2f0bc2f0bc04d054587e1f8bb2ecbb04c131ec7b1ec7b1ec94874941ec942507b1ec942507b1ec7b1ec7b250941ed381ec7b,0xe08ac194f0631f87e182221f860674604ec48180481206037c4880a2a1dc771dc741d13a1d202802298a2246722787cbc896238999b87a252f0302f03089223,0x3e304c1818b82e0c12e0b88c4bb81458160911cc6e1cc731cda08a86a2aa302a8aa8be2d2a8aa67cc0300aa300c0810bf3862e0662d18e0318d9e18e2c18c63,0x4c1604c150541603d3904c151a4500e368e38095a214c538dc2515236181a18d4254fce2312348ccc48c82509425094734f8c21cc731cc3e0f83e0f8a67753d,0x54150548903d15054699761514215054150541505415054150540f4543945415054150541505415054150541505415054150540f6230f4bb15054696325d541,0x5590055156401e8c51e43a0f9441cc731cc3a8fdaa150ac150ac6a6345e0658fa3d0963c8e49725e3b25c970649725c258e9a88cd7718da714c531523915054,0xae2ba45822449085839dd573c6a90e421cc731ce0790455154551545515455154558943f1545515455155451545515455154551545515455154550fc5539855,0x90c609187e])) n47_cfg n47_l7 n47_len7 rfl (by decide +kernel)
def n47_d8_3 := [[J,EF,GQ,IA,IN,IS,JW,KG],[J,AB,EF,GQ,IA,IS,JW,KG],[AO,EF,GQ,IA,IS,JW,KG],[AR,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,LH],[EF,GQ,IA,IN,IS,JK,JW,KG],[L,EF,GQ,IA,IN,IS,JW,KG],[EF,GG,GQ,IA,IS,JW,KG],[EF,GQ,HS,IA,IS,JW,KG],[K,EF,GQ,IA,JW,KF,KG],[M,EF,GQ,IA,IS,JW,KG],[EC,GQ,IA,IS,JW,KG],[EF,GB,GQ,IA,IS,JW,KG],[EF,GQ,HQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,KL],[EF,GQ,IA,IS,JW,KL],[EF,GQ,IA,IS,JW,JZ],[AB,EF,GQ,IA,JW,KG,LI],[EF,FM,GQ,IA,IS,JW,KG],[EF,GQ,HI,IA,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,KP],[AT,EF,GQ,IA,IS,JK,JW,KG],[AJ,GQ,IA,IS,JW,KG],[AN,EF,GQ,IA,IS,JW,KG],[AU,EF,GQ,IA,IS,JW,KG],[EF,GO,GQ,IA,IS,JW,KG],[EF,GQ,HY,IA,IS,JW,KG],[EF,GQ,IA,IS,JK,JW,LI],[L,EF,GQ,IA,IS,JW,LI],[EF,GQ,IA,IS,JV,JW,KG],[EF,GJ,GQ,IA,IS,JW,KG],[EF,GQ,HV,IA,IS,JW,KG],[EF,GQ,IA,IS,JN,JW,KG],[DZ,GQ,IA,IS,JW,KG],[EF,FL,GQ,IA,IS,JW,KG],[EF,GQ,IA,IO,IS,JW,KG],[L,AV,EF,GQ,IA,IS,JW],[O,GQ,IA,IS,JW,KG],[X,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,JW,KE,KG],[AF,EF,GQ,IA,JW,KG],[EF,GP,GQ,IA,IS,JW,KG],[EF,GQ,HZ,IA,IS,JW,KG],[EF,GI,GQ,IA,IS,JW,KG],[EF,GQ,HU,IA,IS,JW,KG],[EB,GQ,IA,IS,JW,KG],[EF,FX,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l8_3 : LevelN true n47_T 8 n47_d8_3 :=
  levelStep_fast (nl := 392) (nx := n47_x7) (hintZip n47_h 4714 (hintWords 32 102 [0xdf30966317e94d16212c4b310c4a9a82598c63982620686318c6314c6318c6ffcdf818dfa50c1b87f43186738c4b319c6a2c43310c471a82198c5fb1945a10b,0x1710047040e71c0753802138117080c01806038021002010040080c5398c6318c5318c63fcdf297f4a84c6214c1398c6318c6f9a06204c6bdcc1318e949d6e,0xc6398c671842318c610842118d1318ce304c210841329ca7384e1284a103e0f8140700c01300c039c053802101c20000000be0f880200802008000000c0000c,0x4421045128441084211844b8882210ee3b8c2308c611cc2318c6318c6718423184267d9f71cee118c2318c617fff17c47138421084611be260bff0988631826,0x1621a06342068f88420a8843a9c4510aa7142510884108a21104251445508c6210c6690c6218c5328ce118c28908421264290857294e139c2618d31082410824,0x6550c6218c831946310c65198651946b1a0631a86718c6a50c6350c435b86a184231b8a318c6118c431b86310c671a863f986371c6a18fec18dce1950340f63,0x1e9125c072440ea4c0327e039d25d81ff07d290281f0000003c094f402005224840a18c6a50c6351423190a318c671a86371c6a18dce1950342068a1c6318963,0xe739fe72edef794e739cce719e731cc711c2711c277bdefdbd25494aa7294c4a58a05005025270380a4d01d4812749d294b80e48120480292008908229124e9,0x14a52942fa85f308ca1284a1084211ce7394ce31cc6398c6a1ce6398e7398e6718e6304e439ce1398c231ce7388ce39ce231ce72d3a539ce7339c639cc6f9e27,0xa5128852944a294c731c85294852948509445114250fd5f0abeafa842118a629be6f9be6f94a52abff52bff530c6f88a5288a2f8942f894230bff17c54f954a,0x242905e20882208842108220bc4114827394e7294aa2154a39d4729ca739ce771d45294a539caa7395339e65294a5294e72a884510e725c842108739c2511ce7,0x2293a4e97a4497022910189300c9f804248be0788024a402008000000c0252c03d82005224c981004a7084441284710486098e6388c6104840c4e7789d1144c6,0xc2318c6f9a26318c6f985f7bc4511c471084211846108261082678982fbd25494a2709494881f0140949c06009204812749d291240910189027e00a48022420,0xaf288412885f290af28845288e228842108c225c441108739ce61184611846318c6398c63084630841310c6304c631cc631cc2118c630842108bf614e739c46,0x1e220be410847394a7384a7394a7394a12884428845288442884a11c46310a6314a6310a6314a6398e231845290a4294a5290a4294a539ca27384c31a62148a1,0x4630830605873bc4e70986354550bc4110441108421044178822f84e5394a220942388c4314c731c46308a4215873bc4e7098637c5f23c4511c441084211844,0xc6298bf37feeffdc5294a52ffff2b0c6f8be2f88a5288a2f88a230bff17c5bfb8a5a84a5114a1114bf308c2288a2288451082538435155c2508e20d4c131cc7,0xa5014a000000054a011410294701d420094702942074060180a03940fec1ff81405014050000003a0003a010020100201085f297e52fca5f94a677cdf718c5,0x467295da77ea39d46528ddf98dffa95f5454a57f74ffe8a39d46528df31a825494153d425055fff7fba294a5294a5294a52940a03e0501405014c0300a5014a,0x855294a5294a9ce731282a1282a290842154a5294a52884212e4210843a8ea5194651cc639cc6f9a86ffd4639947328ca3182a5288a0a94a39cc61184639d4a,0x231a94318c6218c831a86308c671a8671a86a1a0681a88a0a84a3a94a5294a5294a128ea1294a5294a5294a528ca528ca6a8a42154a5294a52a2a5294a9a8a4,0x441284a1048609946908c6104840c54af8991144c690a417882208822108420883f1045208c6a19c631a94350c6350c4e1a863f9863fb06540e8343c681a281,0x60082103020601401080c10180002a01401010040100401000000180001800848023020630e03aa80109c08b040600c0302801080103c4c008120b0012a821,0xa508d4a1894a130c6aa0a12a02342068120480a03f405140842519d4118843109433a843528c331a8352a2352a830a043120230954108982509420400102815,0x2c1008408273380eef804c081ce10260300c0f8084012609901705c1705c0000013000130080100801004235046a0894a10c4250861298235186231841,0x939b9df339c69b4c6fb6336b633fb48d23484b92e4312e6bdcd731057934247b457093f725da4710907108c739ce010100381f0380c61004201807018e039c0,0x14e72a0d85481206e1504350d421506e1b86e1fdc37f85c4235c6219df36dc631884218cd339ce334ce338c6098c237c8d205ad69dc777da2305ce708c421264,0x84b9084211e4294875094e21445510a5128a6218a4290a4290a43a8875394a510850842a2a8aa507f5129ce105c4239ca538c1a99a1539ca7108e7294e0c201,0x6a739536cfe8d93e82dc68ba0621850240468221482209f4111b210ea21d44214a55154552884211ca5394e72884211ca5394e72a739cc842108a5114422884,0x2008000000c0000c00801008010288322861508642046420caa229c32a8ae50c2328955739c21948428dca57c661b9c677c6a73945210a37295f1c46e745df,0x420984209be2209a4511506088250942010100281f0180261004201805004203040000000b08021020630e03abe0109c08b040600c0303e0108029826200802,0x11f2288a69846118c2f9846218c6318c63084630841310c6304c631cc637cc2118c6308421098424d8a57c46308c631a26318c6f984d23444128441084211846,0x6210d4a129421a8425284350eaa1094750866218a3518661a94637c6231845210a3528711a94a57c625284c31be8f93e828d0818861409011a048120c827d04,0x1f00000040000400f808010081280401294212102e295c12102d2964d73a4121031297f1747b16c641905e10c8250d02e0b42d0fe218c82a20d4a185441a941,0x101fa028d84252842c705c52b810004050540e030210302083005f818e039c080000a80212008c10210380e5f804c201ce10200300c0a8021006008041f0141f,0x615142e1a8aa1842519d42184231288329443094a11954aa8d4e728c3294c5a8c252846552be3539ca88ca5297e385615414254046840d01404430a04808d01,0x3f10c6415294a2a945539ca2a945539ca8361528541506e1b86e1fdc37a04a709d41214a50942509425084a108421128a5128a6298a5294a5094a15294108d41,0x48041081c07290028380e8081001806054010802078a00102418002528424206852ec24205a52c9b46c824206252fe348ee2d8c8320bc21904a1a0681685a1,0x3f0ac2a1a86a10fc2e0fc250fc3f0ffe1fec21294218403f297e080020282a0a82a108201042002fc100401000015006008041f0141f07c00000100001000424,0x12a821a982651aa18302c52bec31aa2a86a208822088220fc4117c3508bf51284a118461304c108421068e084a5095c5706940d5cead4a5a86100c1ceec0a5,0x1494a8040140949c0e029240112049d274a520481204802920089082290a4e97a449701c910269300c9f80e749660790174a40a05c000000f025330080148921,0xe739ce739ce1390e7384e6384e739ce23b8e7388e739ca4214e739d4e728e739fe789ce739fe72b48f214e739d44ba8e739c4709c4709df725da4495252a88a,0xa029405282008000000025380a5080a5380e508045281c510260300c028085014a0294050141705c000001300013008010080101ce73954451ce739c8739ce7,0xe1288a52b8a2290a5294a529ce59d27f99ced295a5894a5294a5294a7396e4b92e7390459142579445097f725da4294a5294a5294a501405014050501f29405,0x1440a8e75048709ce739dc7504840c4e77a9d1544e7906417842f09c2a0b82f09c2f8863209ca7294a5294e729ca529ca539ce53b4ed3fda139ce5284a529ce6,0xa0a4090812749d295240950209026a00a480224208a4e93a5e9125c072440824c0326a008521801e107d290281f0000003c094c00f78801489328040129c21,0x1254842a705494a8100040949c0e]) (hintWords 1024 51 [0xac2b0ac2b0ac2b0ac2b1b22b0ac16c6616c5b2b24a6c5ae6b8731cc732ee493a6262ed4713058130583a04c91e4451908829ac2ea48174c68760991dab160bb,0x60300c0180c0302451cd091cc9725c9725c5d930978e4971745d25c9782db91745d25c5d1905d174973b1b892ceb52e276ddb5528ea921b66d5492b0ac2b0ac,0x2149423e849c45310b3d4ed92a3e84dc31963d849c38f23b8420d7010a3d0193cc56930638ee0f6fdbc18e3a835bc3ca0c93c7e938609187e1f8606ec60934c0,0x1cc738c1d01aa2f721c57161b3ecee0661a19064190643e8641924e925f51cc731ce19944f8862163de17858731cc73])) n47_cfg n47_l7 n47_len7 rfl (by decide +kernel)
def n47_d8 : List (List Nat) := ((n47_d8_0 ++ n47_d8_1) ++ (n47_d8_2 ++ n47_d8_3))
theorem n47_l8 : LevelN true n47_T 8 n47_d8 := (LevelN_append (LevelN_append n47_l8_0 n47_l8_1) (LevelN_append n47_l8_2 n47_l8_3))
def n47_x8 := toC16 n47_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len8 : 239 = n47_d8.length := by decide +kernel
def n47_d9 := [[DQ,EF,GQ,IA,IS,JW,KG],[DQ,GQ,IA,IS,JW,KG],[DB,GQ,IA,IS,JW,KG],[DY,EF,GQ,IA,IS,JW,KG],[AI,EF,GQ,IA,IS,JW,KG],[EA,EF,GQ,IA,IS,JW,KG],[N,EF,GQ,IA,IS,JW,KG],[EE,EF,GQ,IA,IS,JW,KG],[GQ,IA,IS,JW,KG,KX],[E,EF,GQ,IA,IS,JW,KG],[E,GQ,IA,IS,JW,KG],[EF,EV,GQ,IA,IS,JW,KG],[EF,FK,GQ,IA,IS,JW,KG],[AM,EF,GQ,IA,IS,JW,KG],[EF,FV,GQ,IA,IS,JW,KG],[T,EF,GQ,IA,IS,JW,KG],[EF,GH,GQ,IA,IS,JW,KG],[H,EF,GQ,IA,IS,JW,KG],[EF,GQ,HG,IA,IS,JW,KG],[AQ,EF,GQ,IA,IS,JW,KG],[EF,GQ,HO,IA,IS,JW,KG],[Y,EF,GQ,IA,IS,JW,KG],[EF,GQ,HT,IA,IS,JW,KG],[J,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IN,IS,JW,KG],[EF,GQ,IA,IS,JW,KF,KG],[AB,EF,GQ,IA,IS,JW,KG],[AT,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IR,IS,JW,KG],[EF,GQ,IA,IS,JW,KG,LI],[K,EF,GQ,IA,IS,JW,KG],[AV,EF,GQ,IA,IS,JW,KG],[EF,GQ,IA,IS,JK,JW,KG],[EF,GQ,IA,IS,JW,KG,LJ],[L,EF,GQ,IA,IS,JW,KG],[AH,EF,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l9 : LevelN true n47_T 9 n47_d9 :=
  levelStep_fast (nl := 239) (nx := n47_x8) (hintZip n47_h 3758 (hintWords 32 102 [0x24da3641210317c711a47188b632c60320e0320e1f20e1f20e1f20e1f20e1f20e1f20ff0f8e0387c7019070190718785ef90714907149070d9070d905ef8e301,0x3efffdef7bdff7fdff7fdfffe3fffff7fdff7fdfe5f97e5f97e5b97f1fc7f1fc7f1bc7ff8963ffc7e5fc4b12c4b12c4b12c4bffc0484084840d1efd84840b5ef,0x411044178a42dbc420883f104520d43217c3217d4f13d5213de291a4291a42fc702c46429484ffbffffffff7bffffffff7bfffffff8fe3f87bff8fe3f8fe3ff,0x3b789e2908520c841f8822906a2907e2907e2785e2905ef148520c8520fc580e0520ca42091410888250942090c1328d2118c2090818a95f13222898d21483f,0x2f905ef0be218c82f0c82f0c82f7bdef905ef905ef905ef905f1c05f1905ef08484084441384e104840b5ce909ce104840c5d1f89d1145b190a41f883f10452,0x1f10c641a85e1f85e17bcfb53c3b53c323bc323bc3f8bc388bc2f7842420424205ef7bc24205ef7bdb46c8242062f8be348ee2d8c8320bc217bde17bdef905ef,0x2417bc3f2bc2f2c83bbc83bbc832bc832bc83fbe038bc83f9482129c215102a39d4121c2739ce771d412103139dea7455139e41905e10bdef79de1505c1784e1,0x3f57bff5ad6b57bff5fd7f8fbdffc63f8ae1effe3f8fe2b8f84a5084840d0a5d84840b4a59368d904840c4a5fc691dc5b193c320d5e1b84a1b86e1b86e1fdc37,0x255787ff78641fde41fde41dde41dde4195e4195e41fde41fde417bc3f93c2f7c83ba483ba48326c8326c83f8e0388c832907fffbdef7bfefafdeffd7ffafdef,0x252afff5aff75dff7f9565597e5f96e5fafff5ffffffef7ffca5ffffff97e5b96e5294a5ffcbff90484084840d1efd84840b5ef9368d904840c5f1fc691dc5b1,0x25fafe55fcbf2ffff2fcbffc7fffc571fc7f1fc7f1894a58c56bfffff5affeffbfffffffffeffffe31894a58fcbf896258962589625897f12c63ff961f8949f8,0x3e651be23184cfb3ec52bf817d9bc318637ebdf8bfda8bea789eaf8b1817cd2148df17fec17f7f16c4a16c421084616fe260bf878a4278a42afff5afff5fffff,0x1df639cc6519f639dffe19877d8cfb3f4dd3f4a61cea31ce66298a7f0c66e9567ddf655df73dcf77dd8c3bec93a4cfbbff6498f73d9272beaff45d1284a11be6,0x3fffe3f8fe30f7bf0fc7f1fc7f1faffffffebfc631fffffbffffffcbf2fffef7bdffffdff7bdef7fdff7fdfffbf0ffe1ef97def97dd477dcc731ce73bf4a7fee,0x3057e1ef3bdea7395839fe5fbdef2bce77a9ce53ce77bdef7fdf52bcff2bcef79fea79f6a79fe779e4779fef7bdef3bdef3bfefffffffffef7fffffffff7bfff,0x21f87e15857180fcaf0bcb50fe750ee750d6720ca750feb00d4350870128701c0701c07f30c3e1787f5907f578641394e52a9ca53ce7fa8ff394e739cee3a8bf,0x3e4f93e425c9725c9725c9727ee4bfc98c13f0791f0f93f0f9370f93f091250f92b58489f7fc8f27e5f204a5086730fca5f86730d4a5ad6b5ae03585710814bf,0x18a57c4c6099f31bffc0becc33e217e5f1484a1484210846149e2ffe42ffde290be260bf28109081090a7e9f810906fdbf6d1bfae21825610fc3f0a43ff8361f,0x37deee9536ddf355df33dcf36dd291bfb37cd8760df748cf73cd272beaad45b12be2fa846a9aa651bf216cdb91bf5fd7e2fffffa8bea789eaf8a5216f6667d95,0x3e7c1fff7fe5f7c9e73bdf27c9e73c9ef91de794bef93ff2751d5719c677cdb718d4354ce37f72348db3769daf5cef99ce374c6fd374fd29b73a86738d231a9f,0x3ea79f6a79fef3fdef3e1ef3fdef7bcff7bdef39fe7ad7ffaffe73ffe7a9eb23bcef91cff3fea7fffe7ad6523fcfbfecfffbde7afff5f9cfffffffffce7fff1f,0x1a1685e1fd641fd5e1907ff0c3e1394e52a9ca53ce7fa8f5395f23bcef39dc7517ff2bce77a9ce57ce7f97ef7bcaf39dea7394f39def7bdff7d4af3fcaf3bde7,0x2782627f2488f23c92204a5085ad0fca5fc8356d64d694b56d5b59483f2bc2f2d43f6d43b6d435ab430806052fe1f87e0d85701fc310a84350d421f84a1f87e1,0x4616fe260bfba9095a1094a7e9fac9b2255adab6ada36b321273fcff3a4ff3ab67fa92a4a909725c9725c9725c9fb92ff24a44ad5e47d7e4ad364ad3e4ad5b5,0x1fb7abeafb84e16d4f13f6aabbe2fbaa2ded4f788df37cdf51bff118c290be691be267d9f67d4affc4e70b02fbb0ef898637c5fdfc5b1284f1084278a4278a42,0x1e7a94e5395ef397eadb94fda9ea79dfb51e872c8ef3bcff39ce739f6e3fd45a74b87bcef3fdef39dea7395d39fe5dbdef2bdef3bcef7bce77a9ce53ce77bdef,0xe6f9c5f31be22fd8563ce7fbc4e7098637c5f7bc4511c4f108421184f78982fbff5795e2ffde5789ef3fde2f99e2919e2fb1e2c31e2fbde278bef789e279fe5,0x15da77fd52bea7395dff7efdd3efa3d4a7a9ce53e8fa7dfd7ee9556ddf555dfda9ef57d527495b77d587615f7494f73d5271ca7297e2fb84ffa9e7788df314cf,0xca3544630a42a9a46a88306058a57c4c60b02fb30ca8986354550d441104411084278bf590bf578a4210441f8822f855457dca729ff53d5b57e94ffd4afa9ce,0x1a4f91ad73bed73b789fc9827e732127373bf373bb36cfef2488f24884d93e425c9725c9725c9727ee4bec812a8350d455dd14250ab50fd4f13d5517ea20d0c1,0x9f1104a1104210846113e220be4dec9f53c4f57c55a8be690a46f8becc0b0cf8a42789e290b7f23ddb23c9f73be427eb5abaaed92bba3beedb9d26ec9227dbf,0x2e0d4350ff6186c35a87e5785e5a8775756b20cab50fe180e2150fe550bc3f7d4320a88aad774d92a257c5f508c4334ca37c463098424d8a57c4c6098637c5f,0x21f87e15854350d421784a1787f5907f578641785e1785e1fbc2ff843f296a1aee957542e295d50d2b40d4a5ad5cea86100c0a5fc1ceec2b0a86a1a843b09434,0x8f3bcef217e4790b739c8a25d5739c8fb92ff23c352d5e57bc3fa96a1afea1f94bfa87f5fd7f5dd6a10d6a1a94b5906b5956a1ad6b50c201814bfc07f0c42a1,0x365f93e591245f93e5c1305f9245791e5911ff2bde779de5abcbb53cef3fd455114a39d523bcef3fce721ca739ce771d587bcef3fde5210af39dea7395339fef,0xef0fdef0e1ef0fdef0bc3f7bc2f0d5e5796a5f949f216852fca4215a52fdb46fca4216652fe749fe6d9fcbf27c85b94a4b92e4b92e4fdc97f91ef2d6a5f9764,0x2af2bcef0854e0a8e7506a709ce739dc7506100bce77a9ce540e7a86a17842f09c2a0b82f09c2f785ff0d5e17bcff53c3b53c353bc32]) (hintWords 512 56 [0x6fb79ba1209048241209048241209044221108844221109049b81209048241208849b6da6cb61aed66ab51a6d268b419e1108844221108b3822cd660442412,0x66bf824120904824137ebf024ca093ec24127d3e5f0f7090482412093d9eaf479bc824f1093c1deca773b5d81209049d6ea74ba0241273b99cae471b89c2e0,0x947822110884422118ec72371a8cc622f168ac5033130bc4a22198840c2411670461f0e86c32170a84c220e1309c18270509c10270309048250280c01fe13,0x9a84422170b84422f30885e69330bcc82e110bcc6612f974b422110885c2219964ac332a0c85c2f047904423299449e4d259248e452109048252009048251f,0xa853e9d4da61e69679a51e69279a41e68e1108844221108d1a8b44a1d0a8219a005e7f3e0ccf6793b3c9e62b3a82bf9e8f1763a0f2790884673389b9d26c74,0x90499f66b2d92c7620884422118f0460ef508846c3450c85c33608e84abecdaf576b81108846b61908844235a09566b01108c1823570cd582355aa54ea551,0xb18f87d491f4d47d2d1f04a40121f5d22b738484824d0b904a90120904ae370095bc2f6e0cdb4256c0c866d76a0c866d219b151c251f095a033080959c3212,0xc5e2ab14b97c8424d3bc8663b89c461c334a9b4bb0c120904b0a1209049a584b20e874128534706190960b0212c05fefd7dbe5eef412095e6f1770cdd83375,0x7c37b3c19cee702e19cdb23177cb9066cd4e92431ab9acce603397cb6542594c9e4adb9191e431e19c762b1184bddeb1a19b2d72b34da6630332285bddbad4,0x6c6baa6e2d6eb356120ce4eff5293c35f4e16bea833a90cea03219d3e9b4b9bd218cc77e0be8ea3267cb834419a868740126fb5b3ec830624c17daed3cc125,0x6d86771b7096bb4d90c05baab3194c3df6e46d06433b6bced68acb0ced367288736597a5cfe3f6419d8d536137986bc24e3])) n47_cfg n47_l8 n47_len8 rfl (by decide +kernel)
def n47_x9 := toC16 n47_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len9 : 36 = n47_d9.length := by decide +kernel
def n47_d10 := [[EF,GQ,IA,IS,JW,KG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l10 : LevelN true n47_T 10 n47_d10 :=
  levelStep_fast (nl := 36) (nx := n47_x9) (hintWords 256 64 [0xedecebeae9e8e7e6e5e4e3e212e112e012df12de12dd12dc11db11da11d911d811d711d6111211d512d4d3d212d112d012cf12ce12cd12121212cc121111cbca]) n47_cfg n47_l9 n47_len9 rfl (by decide +kernel)
def n47_x10 := toC16 n47_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len10 : 1 = n47_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 11 :=
  lowSearch n47_B n47_l10 (by decide +kernel)

def raw : Nat := 4557573550319911112
def wit : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n47_T) (V := 13) (p0 := 3) (p1 := 11) (p2 := 15) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n47_B n47_L h hlt
end PEqualNP.Outside.V_meta_127838__k13
theorem PEqualNP.Outside.V_meta_127838__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557573550319911112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557573550319911112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127838__k13.upper, PEqualNP.Outside.V_meta_127838__k13.lower⟩
