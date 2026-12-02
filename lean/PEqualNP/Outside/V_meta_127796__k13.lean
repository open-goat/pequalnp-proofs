import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127796__k13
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


def w0 : Nat := 0xff0000

def w1 : Nat := 0x22222222

def w2 : Nat := 0x33330000

def w3 : Nat := 0xaaaa0000

def w4 : Nat := 0xaaaaaaaa

def w5 : Nat := 0xcccccccc

def w6 : Nat := 0xffaaff00

def w7 : Nat := 0xffff0000

def w8 : Nat := 0xffffcccc

def w9 : Nat := 0xffffff00

def w10 : Nat := 0xaaaa0000aaaa

def w11 : Nat := 0xaaaa2222aaaa

def w12 : Nat := 0xcccc0000cccc

def w13 : Nat := 0xffff0000cccc

def w14 : Nat := 0x33000000330000

def w15 : Nat := 0xaa00aa00aa00aa

def w16 : Nat := 0xcc00cc00cc00cc

def w17 : Nat := 0xee00ee00ee00ee

def w18 : Nat := 0xf000f000f000f0

def w19 : Nat := 0xfa00fa00fa00fa

def w20 : Nat := 0xfc00fc00fc00fc

def w21 : Nat := 0xff000000ff0000

def w22 : Nat := 0xff00ff00aa00aa

def w23 : Nat := 0xff00ff00cc00cc

def w24 : Nat := 0xa000a000a000a00

def w25 : Nat := 0xa0a0a0a0a0a0a0a

def w26 : Nat := 0xaaa0aaa0aaa0aaa

def w27 : Nat := 0xc0c0c0c0c0c0c0c

def w28 : Nat := 0xf000f000f000f00

def w29 : Nat := 0xf030f003f333f00

def w30 : Nat := 0xf0f00000f0f0000

def w31 : Nat := 0xf0f0f000c0c0c00

def w32 : Nat := 0xf0f0f000f0f0f00

def w33 : Nat := 0xf0f0f003f3f3f00

def w34 : Nat := 0xf0f0f0f0c0c0c0c

def w35 : Nat := 0xf0f0f0f0f000f00

def w36 : Nat := 0xfaf0faf0cae0cae

def w37 : Nat := 0x1010101010101010

def w38 : Nat := 0x1100110011001100

def w39 : Nat := 0x2222000022220000

def w40 : Nat := 0x2222222222222222

def w41 : Nat := 0x2a0a2a0a2a0a2a0a

def w42 : Nat := 0x3000300030003000

def w43 : Nat := 0x3030303030303030

def w44 : Nat := 0x3300330033003300

def w45 : Nat := 0x3300330033333300

def w46 : Nat := 0x3322330033223300

def w47 : Nat := 0x3333000033330000

def w48 : Nat := 0x3333222233330000

def w49 : Nat := 0x3333330033333300

def w50 : Nat := 0x3333333300000000

def w51 : Nat := 0x3333333300220022

def w52 : Nat := 0x3333333322222200

def w53 : Nat := 0x3333333333003300

def w54 : Nat := 0x3333333333330000

def w55 : Nat := 0x3333ffff0000cccc

def w56 : Nat := 0x4444444444444444

def w57 : Nat := 0x4444444466666666

def w58 : Nat := 0x44cc44cc44cc44cc

def w59 : Nat := 0x4c4c4c4c4c4c4c4c

def w60 : Nat := 0x4f444f444f444f44

def w61 : Nat := 0x5000500050005000

def w62 : Nat := 0x5050505050505050

def w63 : Nat := 0x5050f0f05050d0d0

def w64 : Nat := 0x5050f0f05050f0f0

def w65 : Nat := 0x50f050f050f050f0

def w66 : Nat := 0x5500550055005500

def w67 : Nat := 0x5500ff005500ff00

def w68 : Nat := 0x5511550077337700

def w69 : Nat := 0x5555000055550000

def w70 : Nat := 0x5555000077770000

def w71 : Nat := 0x5555550055555500

def w72 : Nat := 0x5555550077777700

def w73 : Nat := 0x5555ffff4444cccc

def w74 : Nat := 0x5f005f005f005f00

def w75 : Nat := 0x7777000077770000

def w76 : Nat := 0x8888888888888888

def w77 : Nat := 0x8888aaaa8888aaaa

def w78 : Nat := 0x88aa88aa88aa88aa

def w79 : Nat := 0x8a8a8a8a8a8a8a8a

def w80 : Nat := 0xa000a000a000a000

def w81 : Nat := 0xa0a0a0a0a0a0a0a0

def w82 : Nat := 0xa0a0aaaaa0a0aaaa

def w83 : Nat := 0xa0aaa0aaa0aaa0aa

def w84 : Nat := 0xa0f0a0f0a0f0a0f0

def w85 : Nat := 0xa2a2a2a2a2a2a2a2

def w86 : Nat := 0xa8a8a8a8a8a8a8a8

def w87 : Nat := 0xaa00aa00aa00aa00

def w88 : Nat := 0xaa00aa00aa22aa22

def w89 : Nat := 0xaaa0aaa0aaa0aaa0

def w90 : Nat := 0xaaaa0000aaaa0000

def w91 : Nat := 0xaaaa0000aaaa2222

def w92 : Nat := 0xaaaa2222aaaa2222

def w93 : Nat := 0xaaaa8888aaaa8888

def w94 : Nat := 0xaaaaa0a0aaaaa0a0

def w95 : Nat := 0xaaaaaa00aaaaaa00

def w96 : Nat := 0xaaaaaaaa0000aaaa

def w97 : Nat := 0xaaaaaaaa88888888

def w98 : Nat := 0xaaaaaaaa8888aaaa

def w99 : Nat := 0xaaaaaaaaaa00aa00

def w100 : Nat := 0xaaaaaaaaaa88aa88

def w101 : Nat := 0xaaaaaaaaaaaa0000

def w102 : Nat := 0xaaaaaaaaaaaa8888

def w103 : Nat := 0xaaaaaaaaaaaaaaaa

def w104 : Nat := 0xaaaaeeeeaaaaeeee

def w105 : Nat := 0xaaff00ffaaee00cc

def w106 : Nat := 0xaf00af00af00af00

def w107 : Nat := 0xafaf0f0faeae0c0c

def w108 : Nat := 0xb0a0b0a0b0a0b0a0

def w109 : Nat := 0xb0b0b0b0b0b0b0b0

def w110 : Nat := 0xbabababababababa

def w111 : Nat := 0xbbaabbaabbaabbaa

def w112 : Nat := 0xbbbb0000bbbb0000

def w113 : Nat := 0xbbbbaaaabbbb8888

def w114 : Nat := 0xbbbbbbbb88888888

def w115 : Nat := 0xc0c0c0c0c0c0c0c0

def w116 : Nat := 0xc0ccc0ccc0ccc0cc

def w117 : Nat := 0xc0f0c0f0c0f0c0f0

def w118 : Nat := 0xcccc0000cccc0000

def w119 : Nat := 0xcccccccccccccccc

def w120 : Nat := 0xccccccccffffcccc

def w121 : Nat := 0xcccceeeecccceeee

def w122 : Nat := 0xcceecceecceeccee

def w123 : Nat := 0xcf00cf00cf00cf00

def w124 : Nat := 0xcfcccfcccfcccfcc

def w125 : Nat := 0xd0d0d0d0d0d0d0d0

def w126 : Nat := 0xdcdcdcdcdcdcdcdc

def w127 : Nat := 0xdd00dd00dd00dd00

def w128 : Nat := 0xddccddccddccddcc

def w129 : Nat := 0xe0e0e0e0e0e0e0e0

def w130 : Nat := 0xeaeaeaeaeaeaeaea

def w131 : Nat := 0xecececececececec

def w132 : Nat := 0xee00ee00ee00ee00

def w133 : Nat := 0xeecceecceecceecc

def w134 : Nat := 0xeeee0000eeee0000

def w135 : Nat := 0xeeee0000eeee2222

def w136 : Nat := 0xeeeecccceeeecccc

def w137 : Nat := 0xeeeecccceeeeeeee

def w138 : Nat := 0xeeeeee00eeeeee00

def w139 : Nat := 0xeeeeeecceeeeeecc

def w140 : Nat := 0xeeeeeeeecccccccc

def w141 : Nat := 0xeeeeeeeeeecceecc

def w142 : Nat := 0xeeeeeeeeeeeecccc

def w143 : Nat := 0xeeeeeeeeeeeeeeee

def w144 : Nat := 0xefccefccefccefcc

def w145 : Nat := 0xf000f000f000f000

def w146 : Nat := 0xf0f0f000c0c0c000

def w147 : Nat := 0xf0f0f000f3f3f300

def w148 : Nat := 0xf0f0f0f00000c0c0

def w149 : Nat := 0xf0f0f0f0c0c0c0c0

def w150 : Nat := 0xf0f0f0f0f0f0f0f0

def w151 : Nat := 0xf0f0f0f0fffff0f0

def w152 : Nat := 0xf0faf0fac0eac0ea

def w153 : Nat := 0xf0faf0faf0faf0fa

def w154 : Nat := 0xf0fcf0fcc0ccc0cc

def w155 : Nat := 0xf0fcf0fcf0fcf0fc

def w156 : Nat := 0xf200f200f200f200

def w157 : Nat := 0xf2f2f2f2f2f2f2f2

def w158 : Nat := 0xf3f0f3f0f3f0f3f0

def w159 : Nat := 0xf3f30000f3f30000

def w160 : Nat := 0xf500f500f500f500

def w161 : Nat := 0xf5f0f5f0f5f0f5f0

def w162 : Nat := 0xf5f50000f5f50000

def w163 : Nat := 0xfaaafaaafaaafaaa

def w164 : Nat := 0xfaf0faf0faf0faf0

def w165 : Nat := 0xfafa0000fafa0000

def w166 : Nat := 0xfafaf0f0eaeac0c0

def w167 : Nat := 0xfafaf0f0fafaf0f0

def w168 : Nat := 0xfafaf0f0fafaf2f2

def w169 : Nat := 0xfafafafafafafafa

def w170 : Nat := 0xfc00fc00fc00fc00

def w171 : Nat := 0xfcccfcccfcccfccc

def w172 : Nat := 0xfcfc0000fcfc0000

def w173 : Nat := 0xfcfcf0f0ccccc0c0

def w174 : Nat := 0xfcfcf0f0fcfcf0f0

def w175 : Nat := 0xfcfcfcfcfcfcfcfc

def w176 : Nat := 0xfefef0f0eeeec0c0

def w177 : Nat := 0xfefefcfceeeecccc

def w178 : Nat := 0xff000000ff330000

def w179 : Nat := 0xff00ff00ff00ff00

def w180 : Nat := 0xff00ff00ff22ff22

def w181 : Nat := 0xff00ff00ff33ff00

def w182 : Nat := 0xff00ff00ffffff00

def w183 : Nat := 0xff0aff0aff0aff0a

def w184 : Nat := 0xff0fff00ff0fff00

def w185 : Nat := 0xff330000ff330000

def w186 : Nat := 0xff33ff00ff33ff00

def w187 : Nat := 0xff33ff33cc00cc00

def w188 : Nat := 0xff550000ff550000

def w189 : Nat := 0xff55ff00ff55ff00

def w190 : Nat := 0xff55ff55cc44cc44

def w191 : Nat := 0xffaa0000ffaa0000

def w192 : Nat := 0xffaaff00cc88cc00

def w193 : Nat := 0xffaaff00dd88dd00

def w194 : Nat := 0xffaaff00ffaaff00

def w195 : Nat := 0xffaaffaaff88ff88

def w196 : Nat := 0xffaaffaaffaaffaa

def w197 : Nat := 0xffccccccffffcccc

def w198 : Nat := 0xffccffccffccffcc

def w199 : Nat := 0xffccffccffffffcc

def w200 : Nat := 0xffeeff00ffeeff00

def w201 : Nat := 0xffeeffccffeeffcc

def w202 : Nat := 0xffeeffeeffccffcc

def w203 : Nat := 0xfff00000fff00000

def w204 : Nat := 0xfff0fff0fff0fff0

def w205 : Nat := 0xffff000033330000

def w206 : Nat := 0xffff0000aaaa0000

def w207 : Nat := 0xffff0000cccc0000

def w208 : Nat := 0xffff0000ff000000

def w209 : Nat := 0xffff0000ffff0000

def w210 : Nat := 0xffff5555cccc4444

def w211 : Nat := 0xffffaaaaffff8888

def w212 : Nat := 0xffffaaaaffffaaaa

def w213 : Nat := 0xffffccccffffcccc

def w214 : Nat := 0xfffff0f0fffff0f0

def w215 : Nat := 0xffffff00aaaaaa00

def w216 : Nat := 0xffffff00cccccc00

def w217 : Nat := 0xffffff00dddddd00

def w218 : Nat := 0xffffff00ffaaff00

def w219 : Nat := 0xffffff00ffccff00

def w220 : Nat := 0xffffff00ffffff00

def w221 : Nat := 0xffffffff00000000

def w222 : Nat := 0xffffffff0000aaaa

def w223 : Nat := 0xffffffff0000cccc

def w224 : Nat := 0xffffffff00aa00aa

def w225 : Nat := 0xffffffff00cc00cc

def w226 : Nat := 0xffffffff0c0c0c0c

def w227 : Nat := 0xffffffff33330000

def w228 : Nat := 0xffffffff44444444

def w229 : Nat := 0xffffffff88888888

def w230 : Nat := 0xffffffffaaaa0000

def w231 : Nat := 0xffffffffaaaaaa00

def w232 : Nat := 0xffffffffaaaaaaaa

def w233 : Nat := 0xffffffffcccc0000

def w234 : Nat := 0xffffffffcccccccc

def w235 : Nat := 0xffffffffff00ff00

def w236 : Nat := 0xffffffffffaaff00

def w237 : Nat := 0xffffffffffccffcc

def w238 : Nat := 0xffffffffffff0000

def w239 : Nat := 0xffffffffffffcccc

def n3_T : Nat := 0xacacacacacacacac
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,32,0x80]
def n3_QM : List Nat := [1,2,16,64]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d2_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 1 = n3_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 :=
  lowSearch n3_B n3_l2 (by decide +kernel)

def n8_T : Nat := 0x28a028a028a028a
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,0x80,0x200]
def n8_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d3_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n12_T : Nat := 0xa8aca8aca8aca8ac
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n12_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n14_T : Nat := 0xaee0aee0aee0aee
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n14_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n20_T : Nat := 0xeeaee000eeaee
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n20_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n20_B n14_B n14_L (by decide +kernel)
def n20_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n20_s0
  · exact n20_s1
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,2,3,5,6,7,9,11,13,14,15,17,18,19],[0,4,8,10,12,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000]
def n20_QM : List Nat := [1,16,0x100,0x400,0x1000,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 2 2 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d5_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [12]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)

def n22_T : Nat := 0x1e1e1e1e1e1e1e1e
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,16]
def n22_QM : List Nat := [1,32,64,0x80]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 15 4 4 16 0x1111 0xffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d1_0 : List (List Nat) := [[w143,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l1_0 : LevelN true n22_T 1 n22_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 0) rfl rfl (by decide +kernel)
def n22_d1 : List (List Nat) := n22_d1_0
theorem n22_l1 : LevelN true n22_T 1 n22_d1 := n22_l1_0
def n22_x1 := toC16 n22_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len1 : 1 = n22_d1.length := by decide +kernel
def n22_d2_0 : List (List Nat) := [[w103,w143,w150],[w143,w150],[w40,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 1) (nx := n22_x1) (hintWords 2 64 [0]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 3 = n22_d2.length := by decide +kernel
def n22_d3_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 3) (nx := n22_x2) (hintWords 8 21 [0x5458]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)

def n24_T : Nat := 0x3e3e3e3e3e3e3e3e
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,16,32]
def n24_QM : List Nat := [1,64,0x80]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 7 5 3 8 0x1249 0x7fff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d1_0 : List (List Nat) := [[w119,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l1_0 : LevelN true n24_T 1 n24_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 0) rfl rfl (by decide +kernel)
def n24_d1 : List (List Nat) := n24_d1_0
theorem n24_l1 : LevelN true n24_T 1 n24_d1 := n24_l1_0
def n24_x1 := toC16 n24_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len1 : 1 = n24_d1.length := by decide +kernel
def n24_d2_0 : List (List Nat) := [[w119,w143,w150],[w25,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 1) (nx := n24_x1) (hintWords 2 64 [1]) n24_cfg n24_l1 n24_len1 rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 2 = n24_d2.length := by decide +kernel
def n24_d3_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 2) (nx := n24_x2) (hintWords 4 32 [0x6c]) n24_cfg n24_l2 n24_len2 rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n26_T : Nat := 0x3fe03fe03fe03fe
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n26_B n24_B n24_L (by decide +kernel)
def n26_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n26_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x356035603560356
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n27_B n22_B n22_L (by decide +kernel)
def n27_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,16,64,0x100,0x200]
def n27_QM : List Nat := [1,8,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe5400]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)

def n28_T : Nat := 0x6e6e6e6e6e6e6e6e
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,32,64]
def n28_QM : List Nat := [1,16,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 7 5 3 8 0x1249 0x7fff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d1_0 : List (List Nat) := [[w85,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l1_0 : LevelN true n28_T 1 n28_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 0) rfl rfl (by decide +kernel)
def n28_d1 : List (List Nat) := n28_d1_0
theorem n28_l1 : LevelN true n28_T 1 n28_d1 := n28_l1_0
def n28_x1 := toC16 n28_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len1 : 1 = n28_d1.length := by decide +kernel
def n28_d2_0 : List (List Nat) := [[w81,w103,w119],[w25,w103,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 1) (nx := n28_x1) (hintWords 2 64 [1]) n28_cfg n28_l1 n28_len1 rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 2 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 2) (nx := n28_x2) (hintWords 4 32 [0xe4]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0x7fa07fa07fa07fa
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n29_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n29_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n29_B n28_B n28_L (by decide +kernel)
def n29_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n29_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d3_0 : List (List Nat) := [[w103,w119,w153,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
def n29_d4_0 : List (List Nat) := [[w87,w103,w119,w150,w179],[w103,w119,w150,w179,w196],[w15,w103,w119,w150,w179],[w66,w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 1) (nx := n29_x3) (hintWords 8 21 [0x2a8c522d1]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 4 = n29_d4.length := by decide +kernel
def n29_d5_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 4) (nx := n29_x4) (hintWords 16 16 [0x9876000000121111,0x211111000000]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)

def n30_T : Nat := 0x1efe1efe1efe1efe
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n30_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)

def n31_T : Nat := 0xf777a000f777a
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n31_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n31_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xffff,5,[2,3,0,1],false) :=
  mkSlice (w := 0) n31_B n30_B n30_L (by decide +kernel)
def n31_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xffff,5,[2,3,0,1],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(3,0,3)]),(3,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,4,5,6,8,9,10,12,13,14,16,17,18,19],[0,2,7,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def n31_QM : List Nat := [1,4,0x80,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d6_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfffff58d2481000,0x2492490008000000,0x7fffffa]) n31_cfg (LevelN_nil true n31_T 5) rfl rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 1 = n31_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 :=
  lowSearch n31_B n31_l6 (by decide +kernel)

def n32_T : Nat := 0x2c2c2c2c2c2c2c2c
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32]
def n32_QM : List Nat := [1,2,16,64,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 31 3 5 32 0x421 0x7fff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d1_0 : List (List Nat) := [[w119,w129],[w126,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1_0 : LevelN true n32_T 1 n32_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_d1 : List (List Nat) := n32_d1_0
theorem n32_l1 : LevelN true n32_T 1 n32_d1 := n32_l1_0
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 2 = n32_d1.length := by decide +kernel
def n32_d2_0 : List (List Nat) := [[w119,w143,w150],[w40,w119,w150],[w81,w119,w150],[w62,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 2) (nx := n32_x1) (hintWords 2 64 [2]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 4 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 4) (nx := n32_x2) (hintWords 4 32 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)

def n33_T : Nat := 0x2e2e2e2e2e2e2e2e
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,32]
def n33_QM : List Nat := [1,16,64,0x80]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 15 4 4 16 0x1111 0xffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d2_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 1) rfl rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 1 = n33_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 3 :=
  lowSearch n33_B n33_l2 (by decide +kernel)

def n34_T : Nat := 0xaf80af80af80af8
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n34_B n33_B n33_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n34_s0
  · exact n34_s1
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n34_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xd904]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)

def n35_T : Nat := 0x1a1a1a1a1a1a1a1a
def n35_R : List Nat := [0,1,2]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,8,16]
def n35_QM : List Nat := [1,4,32,64,0x80]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 31 3 5 32 0x421 0x7fff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d1_0 : List (List Nat) := [[w103,w109],[w130,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l1_0 : LevelN true n35_T 1 n35_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 0) rfl rfl (by decide +kernel)
def n35_d1 : List (List Nat) := n35_d1_0
theorem n35_l1 : LevelN true n35_T 1 n35_d1 := n35_l1_0
def n35_x1 := toC16 n35_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len1 : 2 = n35_d1.length := by decide +kernel
def n35_d2_0 : List (List Nat) := [[w103,w143,w150],[w56,w103,w150],[w103,w115,w150],[w43,w103,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l2_0 : LevelN true n35_T 2 n35_d2_0 :=
  levelStep_fast (nl := 2) (nx := n35_x1) (hintWords 2 64 [2]) n35_cfg n35_l1 n35_len1 rfl (by decide +kernel)
def n35_d2 : List (List Nat) := n35_d2_0
theorem n35_l2 : LevelN true n35_T 2 n35_d2 := n35_l2_0
def n35_x2 := toC16 n35_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len2 : 4 = n35_d2.length := by decide +kernel
def n35_d3_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 4) (nx := n35_x2) (hintWords 4 32 [0xe4]) n35_cfg n35_l2 n35_len2 rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0x6a6a6a6a6a6a6a6a
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,32,64]
def n36_QM : List Nat := [1,4,16,0x80]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 15 4 4 16 0x1111 0xffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d1_0 : List (List Nat) := [[w103,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l1_0 : LevelN true n36_T 1 n36_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 0) rfl rfl (by decide +kernel)
def n36_d1 : List (List Nat) := n36_d1_0
theorem n36_l1 : LevelN true n36_T 1 n36_d1 := n36_l1_0
def n36_x1 := toC16 n36_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len1 : 1 = n36_d1.length := by decide +kernel
def n36_d2_0 : List (List Nat) := [[w103,w115,w119],[w103,w115],[w27,w103,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 1) (nx := n36_x1) (hintWords 2 64 [0]) n36_cfg n36_l1 n36_len1 rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 3 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w103,w119,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 3) (nx := n36_x2) (hintWords 8 21 [0x5458]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n37_T : Nat := 0x7a807a807a807a8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n37_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n37_B n36_B n36_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n37_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d5_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff002005555004]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0x2cf02cf02cf02cf0
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n38_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n38_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n38_B n32_B n32_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(2,0,1)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000]
def n38_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w103,w119,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w103,w115,w119,w150,w179],[w103,w119,w150,w175,w179],[w27,w103,w119,w150,w179],[w43,w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 1) (nx := n38_x3) (hintWords 8 21 [0x2282b10c1]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 4 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 4) (nx := n38_x4) (hintWords 16 16 [0x100000000100,0x2222222222987620]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0x3aa03aa03aa03aa
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n39_B n33_B n33_L (by decide +kernel)
def n39_Z : List SliceD := [(0x3333,3,[0,3,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,32,0x80,0x100,0x200]
def n39_QM : List Nat := [1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0x2cec2cec2cec2cec
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n40_B n33_B n33_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n40_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n41_T : Nat := 0x2cc02cc02cc02cc
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n41_B n35_B n35_L (by decide +kernel)
def n41_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,64,0x80,0x200]
def n41_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)

def n42_T : Nat := 0xeacaeacaeacaeaca
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n42_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 4 :=
  lowSearch n42_B n42_l3 (by decide +kernel)

def n44_T : Nat := 0xeac8eac8eac8eac8
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n44_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)

def n45_T : Nat := 0x1af81af81af81af8
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n45_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n45_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n45_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n35_B n35_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xcccc,3,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(0,[(2,0,1)]),(0,[(1,0,1)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(3,[(1,0,1)]),(1,[(0,1,2)]),(3,[(3,1,2)]),(3,[(0,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[3,4,5,6,7,9,11,12],[0,1,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,16,32,64,0x80,0x200,0x800,0x1000]
def n45_QM : List Nat := [1,2,4,0x100,0x400,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 12 12 255 8 8 256 0x101010101010101 0xffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w103,w119,w150,w156],[w25,w131,w150,w179],[w25,w133,w150,w179],[w25,w65,w119,w179],[w103,w133,w145,w150],[w103,w119,w145,w164],[w41,w119,w150,w179],[w103,w124,w145,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 8 = n45_d3.length := by decide +kernel
def n45_d4_0 : List (List Nat) := [[w103,w119,w150,w157,w179],[w103,w119,w125,w150,w179],[w103,w119,w127,w150,w179],[w25,w40,w119,w150,w179],[w25,w81,w119,w150,w179],[w81,w103,w131,w150,w179],[w103,w131,w150,w179],[w59,w81,w103,w150,w179],[w80,w103,w119,w150,w179],[w74,w103,w119,w150,w179],[w24,w103,w119,w150,w179],[w103,w119,w150,w160,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 8) (nx := n45_x3) (hintWords 16 16 [0x21211d54dd1223c1]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4_1 : List (List Nat) := [[w25,w87,w119,w150,w179],[w87,w103,w133,w150,w179],[w103,w133,w150,w179],[w58,w87,w103,w150,w179],[w103,w119,w150,w164,w179],[w65,w103,w119,w150,w179],[w87,w103,w119,w145,w150],[w86,w103,w119,w150,w179],[w103,w119,w150,w170,w179],[w79,w103,w119,w150,w179],[w103,w119,w123,w150,w179],[w78,w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_1 : LevelN true n45_T 4 n45_d4_1 :=
  levelStep_fast (nl := 8) (nx := n45_x3) (hintWords 32 12 [0x4402171c2133dc3,0x218820f18221]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4_2 : List (List Nat) := [[w103,w119,w150,w158,w179],[w103,w117,w119,w150,w179],[w44,w103,w119,w145,w150],[w26,w103,w119,w150,w179],[w28,w103,w119,w145,w150],[w83,w103,w119,w150,w179],[w28,w103,w124,w150,w179],[w103,w124,w150,w179],[w28,w103,w116,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_2 : LevelN true n45_T 4 n45_d4_2 :=
  levelStep_fast (nl := 8) (nx := n45_x3) (hintWords 32 12 [0xaa73586620c802]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4 : List (List Nat) := (n45_d4_0 ++ (n45_d4_1 ++ n45_d4_2))
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := (LevelN_append n45_l4_0 (LevelN_append n45_l4_1 n45_l4_2))
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 33 = n45_d4.length := by decide +kernel
def n45_d5_0 : List (List Nat) := [[w40,w103,w119,w150,w179],[w81,w103,w119,w150,w179],[w25,w103,w119,w150,w179],[w87,w103,w119,w150,w179],[w103,w119,w150,w175,w179],[w43,w103,w119,w150,w179],[w44,w103,w119,w150,w179],[w103,w119,w145,w150,w179],[w28,w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 33) (nx := n45_x4) (hintWords 64 10 [0xc1341301041001,0x423c0040041381,0x4c1481442010042,0x5430d4000082,0x81042010010,0x103c05c30d6,0x6c1681642003018,0x9000756714082,0xde0c9003000600,0x4108100105f141,0x43060042042041,0xc1081041841001,0x281081041042881,0x9419010418c1001,0xc10410810420c1,0x420de0270140e6,0xc30e80c3983042,0xac1a82a40016a03,0xe80e80c3082b01,0xc3]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5 : List (List Nat) := n45_d5_0
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := n45_l5_0
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 9 = n45_d5.length := by decide +kernel
def n45_d6_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 :=
  levelStep_fast (nl := 9) (nx := n45_x5) (hintWords 32 12 [0xc0f0380d03002,0xa0c7390c6288a02]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_d6 : List (List Nat) := n45_d6_0
theorem n45_l6 : LevelN true n45_T 6 n45_d6 := n45_l6_0
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)

def n47_T : Nat := 0x1aee1aee1aee1aee
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n47_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n47_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n47_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n47_B n35_B n35_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(1,0,1)]),(3,[(3,0,1)]),(3,[]),(0,[]),(2,[]),(1,[]),(2,[(1,0,1)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(0,[(0,0,2)]),(2,[(3,0,1)]),(0,[(2,0,1)]),(3,[(3,1,2)]),(0,[(3,0,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[1,2,3,5,6,7,9,11,12],[0,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x1000]
def n47_QM : List Nat := [1,16,0x100,0x400,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 14 14 127 9 7 128 0x102040810204081 0x7fffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d3_0 : List (List Nat) := [[w66,w119,w143,w145],[w110,w143,w150,w179],[w111,w143,w150,w179],[w103,w119,w132,w145],[w66,w132,w143,w150],[w66,w143,w145,w150],[w66,w143,w145],[w103,w132,w143,w145],[w143,w150,w163,w179],[w143,w145,w163,w179],[w60,w103,w179],[w103,w144,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1bec3ed97]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_d3_1 : List (List Nat) := [[w103,w106,w119,w145],[w66,w119,w145,w163],[w103,w119,w123,w145],[w103,w108,w119,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_1 : LevelN true n47_T 3 n47_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [7]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_d3 : List (List Nat) := (n47_d3_0 ++ n47_d3_1)
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := (LevelN_append n47_l3_0 n47_l3_1)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 16 = n47_d3.length := by decide +kernel
def n47_d4_0 : List (List Nat) := [[w66,w119,w143,w150,w179],[w43,w103,w143,w150,w179],[w44,w103,w143,w150,w179],[w103,w119,w129,w150,w179],[w37,w103,w119,w150,w179],[w103,w119,w132,w150,w179],[w38,w103,w119,w150,w179],[w103,w119,w143,w145,w179],[w28,w103,w119,w143,w179],[w66,w143,w150,w179],[w103,w129,w143,w150,w179],[w37,w103,w143,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 16) (nx := n47_x3) (hintWords 32 12 [0x31842818837b845,0x300a81440771e20,0x31800a026090066,0x19e6]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4_1 : List (List Nat) := [[w103,w132,w143,w150,w179],[w38,w103,w143,w150,w179],[w103,w143,w145,w150,w179],[w103,w143,w145,w179],[w28,w103,w143,w179],[w56,w103,w145,w150,w179],[w56,w103,w145,w179],[w28,w56,w103,w179],[w103,w119,w126,w150,w179],[w61,w103,w119,w150,w179],[w103,w106,w119,w150,w179],[w62,w103,w119,w145,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_1 : LevelN true n47_T 4 n47_d4_1 :=
  levelStep_fast (nl := 16) (nx := n47_x3) (hintWords 32 12 [0x34cc61d810ac8a0,0x302b4024004dce1,0x50008080c6318c0,0x4282a4842739c07,0x16845c810152958,0x7a]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4_2 : List (List Nat) := [[w103,w119,w128,w150,w179],[w84,w103,w119,w150,w179],[w66,w103,w119,w145,w150],[w66,w103,w119,w145],[w103,w110,w119,w150,w179],[w42,w103,w119,w150,w179],[w103,w119,w123,w150,w179],[w43,w103,w119,w145,w179],[w103,w111,w119,w150,w179],[w103,w117,w119,w150,w179],[w103,w119,w150,w163,w179],[w103,w119,w150,w171,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_2 : LevelN true n47_T 4 n47_d4_2 :=
  levelStep_fast (nl := 16) (nx := n47_x3) (hintWords 32 12 [0xa392421ce214c84,0x10b8262c2f4ed29,0x821589d0c19c]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4_3 : List (List Nat) := [[w103,w119,w145,w163,w179],[w61,w103,w119,w145,w179],[w103,w119,w145,w171,w179],[w42,w103,w119,w145,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_3 : LevelN true n47_T 4 n47_d4_3 :=
  levelStep_fast (nl := 16) (nx := n47_x3) (hintWords 32 12 [0x338221d3a20b77]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4 : List (List Nat) := ((n47_d4_0 ++ n47_d4_1) ++ (n47_d4_2 ++ n47_d4_3))
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := (LevelN_append (LevelN_append n47_l4_0 n47_l4_1) (LevelN_append n47_l4_2 n47_l4_3))
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 40 = n47_d4.length := by decide +kernel
def n47_d5_0 : List (List Nat) := [[w103,w119,w143,w150,w179],[w103,w143,w150,w179],[w56,w103,w150,w179],[w62,w103,w119,w150,w179],[w66,w103,w119,w150,w179],[w43,w103,w119,w150,w179],[w44,w103,w119,w150,w179],[w103,w119,w145,w150,w179],[w103,w119,w145,w179],[w28,w103,w119,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 :=
  levelStep_fast (nl := 40) (nx := n47_x4) (hintWords 64 10 [0x1861431450c30c3,0x53c61850c3383,0x502093484111400,0x1861860c50c3595,0x1866170c00030c3,0x18001d71b000699,0x1452852850c50de,0x430ca283141045,0x10484a04181f0c1,0x9020a3103152885,0x821251041030c3,0x839c4123154985,0xa020820c30d7383,0x1040d2a83082a42,0x10b14fb020ab105,0xb8312d30c104105,0x85bc412b0820d4,0x7dc082082085150,0xa029441098c3c03,0x87b44107ac5c45,0x102102082084082,0xcc9c8980725d549,0xd47d07a42082082,0x1021020820821c2,0x84104104104104,0x8284835e58d084,0x82082082]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 10 = n47_d5.length := by decide +kernel
def n47_d6_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_0 : LevelN true n47_T 6 n47_d6_0 :=
  levelStep_fast (nl := 10) (nx := n47_x5) (hintWords 32 12 [0x10e2420e051bdc3,0xb56821166421642,0xb9042]) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
def n47_d6 : List (List Nat) := n47_d6_0
theorem n47_l6 : LevelN true n47_T 6 n47_d6 := n47_l6_0
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)

def n48_T : Nat := 0x2fe02fe02fe02fe
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n33_B n33_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n48_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)

def n50_T : Nat := 0x246024602460246
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n50_B n35_B n35_L (by decide +kernel)
def n50_Z : List SliceD := [(0xf0f,4,[0,3,1],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4,64,0x200]
def n50_QM : List Nat := [1,8,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_d4 : List (List Nat) := n50_d4_0
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := n50_l4_0
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)

def n52_T : Nat := 0x2fc02fc02fc02fc
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n52_B n22_B n22_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n52_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)

def n53_T : Nat := 0x256025602560256
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n53_B n35_B n35_L (by decide +kernel)
def n53_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,16,64,0x200]
def n53_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0x1eee1eee1eee1eee
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n54_B n22_B n22_L (by decide +kernel)
def n54_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n54_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x55780]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n57_T : Nat := 0x3ec03ec03ec03ec
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n57_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n57_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s2 : SliceProp true n57_R n57_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n57_B n32_B n32_L (by decide +kernel)
def n57_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n57_s0
  · exact n57_s1
  · exact n57_s2
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n57_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d3_0 : List (List Nat) := [[w103,w150,w171,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_0 : LevelN true n57_T 3 n57_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_d3 : List (List Nat) := n57_d3_0
theorem n57_l3 : LevelN true n57_T 3 n57_d3 := n57_l3_0
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 1 = n57_d3.length := by decide +kernel
def n57_d4_0 : List (List Nat) := [[w103,w119,w145,w150,w179],[w103,w119,w150,w179,w204],[w18,w103,w119,w150,w179],[w28,w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 1) (nx := n57_x3) (hintWords 8 21 [0xa09042cc1]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 4 = n57_d4.length := by decide +kernel
def n57_d5_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l5_0 : LevelN true n57_T 5 n57_d5_0 :=
  levelStep_fast (nl := 4) (nx := n57_x4) (hintWords 16 16 [0x100100000000100,0x9876222222222200]) n57_cfg n57_l4 n57_len4 rfl (by decide +kernel)
def n57_d5 : List (List Nat) := n57_d5_0
theorem n57_l5 : LevelN true n57_T 5 n57_d5 := n57_l5_0
def n57_x5 := toC16 n57_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len5 : 1 = n57_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 6 :=
  lowSearch n57_B n57_l5 (by decide +kernel)

def n58_T : Nat := 0x3ecfcfc03ecfcfc
def n58_R : List Nat := [0,1,2,3,4]
def n58_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,16,24),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n58_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n58_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n58_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s3 : SliceProp true n58_R n58_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n58_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s4 : SliceProp true n58_R n58_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n58_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s5 : SliceProp true n58_R n58_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n58_B n57_B n57_L (by decide +kernel)
def n58_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,3,2,4],false),(0x5050505,4,[1,3,4],false),(0x55005500,4,[1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
  · exact n58_s3
  · exact n58_s4
  · exact n58_s5
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(5,[]),(2,[]),(0,[]),(3,[]),(0,[(3,1,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,21,22,23,24,25],[0,1,8,9,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n58_QM : List Nat := [1,2,0x100,0x200,0x10000,0x20000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 7 7 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d7_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l7_0 : LevelN true n58_T 7 n58_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4443018088432c1,0x626a49325badba81,0x11452492]) n58_cfg (LevelN_nil true n58_T 6) rfl rfl (by decide +kernel)
def n58_d7 : List (List Nat) := n58_d7_0
theorem n58_l7 : LevelN true n58_T 7 n58_d7 := n58_l7_0
def n58_x7 := toC16 n58_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len7 : 1 = n58_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 8 :=
  lowSearch n58_B n58_l7 (by decide +kernel)

def n59_T : Nat := 0xa333a000a333a
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n59_B n48_B n48_L (by decide +kernel)
def n59_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[1,3,4,5,8,9,12,13,17,19],[0,2,6,7,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,8,16,32,0x100,0x200,0x1000,0x2000,0x20000,0x80000]
def n59_QM : List Nat := [1,4,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 2 2 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d4_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)

def n60_T : Nat := 0x2fcfefc02fcfefc
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n60_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n60_B n48_B n48_L (by decide +kernel)
def n60_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n60_s0
  · exact n60_s1
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25],[0,1,8,16,17,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000]
def n60_QM : List Nat := [1,2,0x100,0x10000,0x20000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 5 5 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d5_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_0 : LevelN true n60_T 5 n60_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x131a489000]) n60_cfg (LevelN_nil true n60_T 4) rfl rfl (by decide +kernel)
def n60_d5 : List (List Nat) := n60_d5_0
theorem n60_l5 : LevelN true n60_T 5 n60_d5 := n60_l5_0
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 1 = n60_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 6 :=
  lowSearch n60_B n60_l5 (by decide +kernel)

def n62_T : Nat := 0x35faaa0035faaa0
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaa,6,[3,1,2,4],false) :=
  mkSlice (w := 1) n62_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x33333333,7,[0,3,4,2],false) :=
  mkSlice (w := 0) n62_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n62_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xf0f0f0f,5,[0,4,3,1],false) :=
  mkSlice (w := 0) n62_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n62_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s5 : SliceProp true n62_R n62_T (0x330033,4,[4,0,2],false) :=
  mkSlice (w := 0) n62_B n36_B n36_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaa,6,[3,1,2,4],false),(0x33333333,7,[0,3,4,2],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,4,3,1],false),(0x30303030,4,[0,3,4],false),(0x330033,4,[4,0,2],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
  · exact n62_s5
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[]),(4,[]),(5,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[5,7,9,11,13,15,16,17,18,19,20,22,24,25],[0,1,2,3,4,6,8,10,12,14,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [32,0x80,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def n62_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x4000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d7_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l7_0 : LevelN true n62_T 7 n62_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x3490249249048249,0x41041024934924d0,0xf75]) n62_cfg (LevelN_nil true n62_T 6) rfl rfl (by decide +kernel)
def n62_d7 : List (List Nat) := n62_d7_0
theorem n62_l7 : LevelN true n62_T 7 n62_d7 := n62_l7_0
def n62_x7 := toC16 n62_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len7 : 1 = n62_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 8 :=
  lowSearch n62_B n62_l7 (by decide +kernel)

def n63_T : Nat := 0xeac8eacaeac8eaca
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xff00ff,4,[1,0,2,4],false) :=
  mkSlice (w := 0) n63_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n63_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n63_B n44_B n44_L (by decide +kernel)
def n63_Z : List SliceD := [(0xff00ff,4,[1,0,2,4],false),(0xffff,4,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[1,3,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n63_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 3 3 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d4_0 : List (List Nat) := [[w15,w103,w119,w150,w209],[w103,w119,w150,w198,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n63_cfg (LevelN_nil true n63_T 3) rfl rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 2 = n63_d4.length := by decide +kernel
def n63_d5_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 2) (nx := n63_x4) (hintWords 8 21 [0x8a284458]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5 : List (List Nat) := n63_d5_0
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := n63_l5_0
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 1 = n63_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 6 :=
  lowSearch n63_B n63_l5 (by decide +kernel)

def n73_T : Nat := 0x1afe1afe1afe1afe
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0x5555,3,[2,1,3],false) :=
  mkSlice (w := 0) n73_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n73_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n73_B n35_B n35_L (by decide +kernel)
def n73_Z : List SliceD := [(0x5555,3,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800,0x1000]
def n73_QM : List Nat := [1,0x100,0x400,0x2000,0x4000,0x8000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d3_0 : List (List Nat) := [[w143,w150,w169,w179],[w103,w132,w143,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_0 : LevelN true n73_T 3 n73_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3 : List (List Nat) := n73_d3_0
theorem n73_l3 : LevelN true n73_T 3 n73_d3 := n73_l3_0
def n73_x3 := toC16 n73_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len3 : 2 = n73_d3.length := by decide +kernel
def n73_d4_0 : List (List Nat) := [[w103,w143,w150,w179],[w103,w119,w150,w169,w179],[w62,w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 2) (nx := n73_x3) (hintWords 8 21 [0x4550108]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4 : List (List Nat) := n73_d4_0
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := n73_l4_0
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 3 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 3) (nx := n73_x4) (hintWords 8 21 [0x1249258630a09108,0x36d9]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := n73_d5_0
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := n73_l5_0
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 1 = n73_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 6 :=
  lowSearch n73_B n73_l5 (by decide +kernel)

def n74_T : Nat := 0x1bf01bf01bf01bf0
def n74_R : List Nat := [0,1,2,3]
def n74_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n74_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n74_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n74_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n74_B n3_B n3_L (by decide +kernel)
def n74_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n74_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d3_0 : List (List Nat) := [[w103,w119,w161,w179],[w84,w103,w119,w179],[w66,w119,w161,w179],[w66,w84,w119,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_0 : LevelN true n74_T 3 n74_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n74_cfg (LevelN_nil true n74_T 2) rfl rfl (by decide +kernel)
def n74_d3 : List (List Nat) := n74_d3_0
theorem n74_l3 : LevelN true n74_T 3 n74_d3 := n74_l3_0
def n74_x3 := toC16 n74_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len3 : 4 = n74_d3.length := by decide +kernel
def n74_d4_0 : List (List Nat) := [[w103,w119,w150,w169,w179],[w62,w103,w119,w150,w179],[w87,w119,w150,w179],[w66,w103,w119,w150,w179],[w66,w119,w150,w179],[w103,w119,w145,w150,w179],[w28,w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_0 : LevelN true n74_T 4 n74_d4_0 :=
  levelStep_fast (nl := 4) (nx := n74_x3) (hintWords 16 16 [0x9098ba3211100054,0x1100dc8]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4 : List (List Nat) := n74_d4_0
theorem n74_l4 : LevelN true n74_T 4 n74_d4 := n74_l4_0
def n74_x4 := toC16 n74_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len4 : 7 = n74_d4.length := by decide +kernel
def n74_d5_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_0 : LevelN true n74_T 5 n74_d5_0 :=
  levelStep_fast (nl := 7) (nx := n74_x4) (hintWords 32 12 [0x601605004200c40,0x84421084273401,0x2010bc62]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5 : List (List Nat) := n74_d5_0
theorem n74_l5 : LevelN true n74_T 5 n74_d5 := n74_l5_0
def n74_x5 := toC16 n74_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len5 : 1 = n74_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 6 :=
  lowSearch n74_B n74_l5 (by decide +kernel)

def n75_T : Nat := 0x1ff01ff01ff01ff0
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n75_B n28_B n28_L (by decide +kernel)
def n75_Z : List SliceD := [(0x5555,4,[2,3,1],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n75_s0
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def n75_QM : List Nat := [1,2,4,8,0x2000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d4_0 : List (List Nat) := [[w103,w119,w150,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_0 : LevelN true n75_T 4 n75_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n75_cfg (LevelN_nil true n75_T 3) rfl rfl (by decide +kernel)
def n75_d4 : List (List Nat) := n75_d4_0
theorem n75_l4 : LevelN true n75_T 4 n75_d4 := n75_l4_0
def n75_x4 := toC16 n75_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len4 : 1 = n75_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 5 :=
  lowSearch n75_B n75_l4 (by decide +kernel)

def n76_T : Nat := 0x357ecfc0357ecfc
def n76_R : List Nat := [0,1,2,3,4]
def n76_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0x55555555,6,[1,2,4,3],false) :=
  mkSlice (w := 0) n76_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xaa00aa,4,[1,2,4],false) :=
  mkSlice (w := 1) n76_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s2 : SliceProp true n76_R n76_T (0x33333333,6,[0,3,4,2],false) :=
  mkSlice (w := 0) n76_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s3 : SliceProp true n76_R n76_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n76_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s4 : SliceProp true n76_R n76_T (0xf0f0f0f0,4,[4,3,0,1],true) :=
  mkSlice (w := 4) n76_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s5 : SliceProp true n76_R n76_T (0xff00ff,5,[1,2,4,0],false) :=
  mkSlice (w := 0) n76_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s6 : SliceProp true n76_R n76_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n76_B n57_B n57_L (by decide +kernel)
def n76_Z : List SliceD := [(0x55555555,6,[1,2,4,3],false),(0xaa00aa,4,[1,2,4],false),(0x33333333,6,[0,3,4,2],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xf0f0f0f0,4,[4,3,0,1],true),(0xff00ff,5,[1,2,4,0],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n76_s0
  · exact n76_s1
  · exact n76_s2
  · exact n76_s3
  · exact n76_s4
  · exact n76_s5
  · exact n76_s6
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(0,[]),(3,[]),(4,[]),(2,[]),(6,[]),(0,[(1,1,2)]),(1,[]),(2,[(1,2,3)]),(0,[(3,1,2)]),(2,[(2,2,3)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[[]],[2,3,4,5,6,7,10,11,13,14,15,16,17,18,20,22,24,25],[0,1,8,9,12,19,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000]
def n76_QM : List Nat := [1,2,0x100,0x200,0x1000,0x80000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 11 11 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d6_0 : List (List Nat) := [[w103,w119,w150,w179,w209,w214],[w30,w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_0 : LevelN true n76_T 6 n76_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8334237363313166,0x3253503030333323,0x2303503343a31393,0x23332399]) n76_cfg (LevelN_nil true n76_T 5) rfl rfl (by decide +kernel)
def n76_d6 : List (List Nat) := n76_d6_0
theorem n76_l6 : LevelN true n76_T 6 n76_d6 := n76_l6_0
def n76_x6 := toC16 n76_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len6 : 2 = n76_d6.length := by decide +kernel
def n76_d7_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_0 : LevelN true n76_T 7 n76_d7_0 :=
  levelStep_fast (nl := 2) (nx := n76_x6) (hintWords 16 16 [0x1110111021121111,0x4444044042444211,0x5050c2b20250]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7 : List (List Nat) := n76_d7_0
theorem n76_l7 : LevelN true n76_T 7 n76_d7 := n76_l7_0
def n76_x7 := toC16 n76_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len7 : 1 = n76_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 8 :=
  lowSearch n76_B n76_l7 (by decide +kernel)

def n78_T : Nat := 0xf7770000f7770
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0xaaaaaaaa,5,[4,2,3,1],false) :=
  mkSlice (w := 1) n78_B n53_B n53_L (by decide +kernel)
def n78_Z : List SliceD := [(0xaaaaaaaa,5,[4,2,3,1],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n78_s0
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[4,5,6,8,9,10,12,13,14,16,17,18,19],[0,1,2,3,7,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def n78_QM : List Nat := [1,2,4,8,0x80,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d5_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_0 : LevelN true n78_T 5 n78_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2c24b400000]) n78_cfg (LevelN_nil true n78_T 4) rfl rfl (by decide +kernel)
def n78_d5 : List (List Nat) := n78_d5_0
theorem n78_l5 : LevelN true n78_T 5 n78_d5 := n78_l5_0
def n78_x5 := toC16 n78_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len5 : 1 = n78_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 6 :=
  lowSearch n78_B n78_l5 (by decide +kernel)

def n100_T : Nat := 0x256fefc0256fefc
def n100_R : List Nat := [0,1,2,3,4]
def n100_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_B : baseOK n100_T n100_R n100_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s0 : SliceProp true n100_R n100_T (0xaaaaaaaa,5,[3,1,2,4],false) :=
  mkSlice (w := 1) n100_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s1 : SliceProp true n100_R n100_T (0x33333333,7,[0,3,2,4],false) :=
  mkSlice (w := 0) n100_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s2 : SliceProp true n100_R n100_T (0xff00ff,5,[1,2,0,4],false) :=
  mkSlice (w := 0) n100_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s3 : SliceProp true n100_R n100_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n100_B n53_B n53_L (by decide +kernel)
def n100_Z : List SliceD := [(0xaaaaaaaa,5,[3,1,2,4],false),(0x33333333,7,[0,3,2,4],false),(0xff00ff,5,[1,2,0,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n100_Z_ok : ∀ s ∈ n100_Z, SliceProp true n100_R n100_T s := by
  simp only [n100_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n100_s0
  · exact n100_s1
  · exact n100_s2
  · exact n100_s3
def n100_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(2,0,1)]),(1,[(0,0,3)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(0,2,3)]),(1,[(3,2,3)]),(1,[(3,1,3)])]
def n100_t : Tabs := (n100_C.map (mkCut true n100_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,20,22,25],[0,1,8,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_tp : TabsP true n100_R n100_T n100_t :=
  mkTabsP (cutsGood n100_Z_ok (by decide +kernel)) (by decide +kernel)
def n100_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n100_QM : List Nat := [1,2,0x100,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n100_C16 := toC16 n100_t.cuts
def n100_K16 := toC16 (n100_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_cfg : DagCfg true n100_R n100_T n100_E n100_t 13 13 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n100_PM n100_QM n100_C16 n100_K16 := mkDagCfg n100_B n100_tp (by decide +kernel)
def n100_d7_0 : List (List Nat) := [[w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_0 : LevelN true n100_T 7 n100_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x307060205040101,0x3312112111111111,0xc232b33a29821]) n100_cfg (LevelN_nil true n100_T 6) rfl rfl (by decide +kernel)
def n100_d7 : List (List Nat) := n100_d7_0
theorem n100_l7 : LevelN true n100_T 7 n100_d7 := n100_l7_0
def n100_x7 := toC16 n100_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len7 : 1 = n100_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_L : LowN true n100_R n100_T 8 :=
  lowSearch n100_B n100_l7 (by decide +kernel)

def n108_T : Nat := 0x540fff22662ecc
def n108_R : List Nat := [0,1,2,3,4,5]
def n108_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,1,17),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_B : baseOK n108_T n108_R n108_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s0 : SliceProp true n108_R n108_T (0x5555555555555555,6,[1,5,2,4,3],false) :=
  mkSlice (w := 0) n108_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s1 : SliceProp true n108_R n108_T (0xaaaaaaaaaaaaaaaa,7,[3,2,1,5,4],false) :=
  mkSlice (w := 1) n108_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s2 : SliceProp true n108_R n108_T (0xcccccccc,4,[3,4,0,2],true) :=
  mkSlice (w := 2) n108_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s3 : SliceProp true n108_R n108_T (0xff00ff00ff00ff,8,[2,1,5,0,4],false) :=
  mkSlice (w := 0) n108_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s4 : SliceProp true n108_R n108_T (0xff00ff00ff00ff00,5,[0,2,1,5,4],false) :=
  mkSlice (w := 8) n108_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s5 : SliceProp true n108_R n108_T (0xffff0000ffff,6,[0,1,5,3,2],false) :=
  mkSlice (w := 0) n108_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s6 : SliceProp true n108_R n108_T (0xffffffff,8,[0,2,4,3,1],false) :=
  mkSlice (w := 0) n108_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s7 : SliceProp true n108_R n108_T (0xffffffff00000000,6,[4,3,2,0,1],true) :=
  mkSlice (w := 32) n108_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s8 : SliceProp true n108_R n108_T (0x1111111111111111,4,[5,2,4,3],false) :=
  mkSlice (w := 0) n108_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s9 : SliceProp true n108_R n108_T (0x2222222222222222,6,[3,2,4,5],false) :=
  mkSlice (w := 1) n108_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s10 : SliceProp true n108_R n108_T (0x505050505050505,4,[1,5,3,4],false) :=
  mkSlice (w := 0) n108_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s11 : SliceProp true n108_R n108_T (0xa0a0a0a0a0a0a0a,5,[3,1,5,4],false) :=
  mkSlice (w := 1) n108_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s12 : SliceProp true n108_R n108_T (0xa0a0a0a0a0a0a0a0,5,[1,3,4,5],false) :=
  mkSlice (w := 5) n108_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s13 : SliceProp true n108_R n108_T (0xaa55aa55aa55aa55,8,[2,1,5,4,0],false) :=
  mkEqSlice (src := 0) (dst := 3) n108_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s14 : SliceProp true n108_R n108_T (0xa000a000a000a,4,[1,5,4],false) :=
  mkSlice (w := 1) n108_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s15 : SliceProp true n108_R n108_T (0xaaaa5555aaaa5555,6,[2,3,1,5,0],false) :=
  mkEqSlice (src := 0) (dst := 4) n108_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s16 : SliceProp true n108_R n108_T (0xaaaa0000aaaa,5,[1,5,3,2],false) :=
  mkSlice (w := 1) n108_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s17 : SliceProp true n108_R n108_T (0xaaaaaaaa,6,[3,2,4,1],false) :=
  mkSlice (w := 1) n108_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s18 : SliceProp true n108_R n108_T (0x5555555500000000,4,[3,4,2,1],true) :=
  mkSlice (w := 32) n108_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s19 : SliceProp true n108_R n108_T (0x303030303030303,5,[0,3,5,4],false) :=
  mkSlice (w := 0) n108_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s20 : SliceProp true n108_R n108_T (0x3030303030303030,6,[0,4,3,5],false) :=
  mkSlice (w := 4) n108_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s21 : SliceProp true n108_R n108_T (0x33003300330033,6,[2,0,5,4],false) :=
  mkSlice (w := 0) n108_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s22 : SliceProp true n108_R n108_T (0x3300330033003300,4,[0,2,4,5],false) :=
  mkSlice (w := 8) n108_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s23 : SliceProp true n108_R n108_T (0x333300003333,5,[0,5,3,2],false) :=
  mkSlice (w := 0) n108_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s24 : SliceProp true n108_R n108_T (0x3333000033330000,5,[2,0,3,5],false) :=
  mkSlice (w := 16) n108_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s25 : SliceProp true n108_R n108_T (0x3333333300000000,4,[4,3,2,0],true) :=
  mkSlice (w := 32) n108_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s26 : SliceProp true n108_R n108_T (0xcccccccc00000000,4,[3,4,0,2],true) :=
  mkSlice (w := 34) n108_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s27 : SliceProp true n108_R n108_T (0xf000f000f000f0,5,[1,5,0,4],false) :=
  mkSlice (w := 4) n108_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s28 : SliceProp true n108_R n108_T (0xf000f000f000f00,4,[0,1,5,4],false) :=
  mkSlice (w := 8) n108_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s29 : SliceProp true n108_R n108_T (0xf0f00f0ff0f00f0f,8,[0,1,5,3,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n108_B n100_B n100_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s30 : SliceProp true n108_R n108_T (0xf0f00000f0f0,5,[0,1,5,3],false) :=
  mkSlice (w := 4) n108_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s31 : SliceProp true n108_R n108_T (0xf0f00000f0f0000,5,[0,1,5,3],false) :=
  mkSlice (w := 16) n108_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s32 : SliceProp true n108_R n108_T (0xf0f00000f0f00000,5,[0,1,5,3],false) :=
  mkSlice (w := 20) n108_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s33 : SliceProp true n108_R n108_T (0xf0f0f0f,7,[0,3,1,4],false) :=
  mkSlice (w := 0) n108_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s34 : SliceProp true n108_R n108_T (0xf0f0f0f0,6,[0,4,3,1],false) :=
  mkSlice (w := 4) n108_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s35 : SliceProp true n108_R n108_T (0xff000000ff00,4,[0,1,5,2],false) :=
  mkSlice (w := 8) n108_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s36 : SliceProp true n108_R n108_T (0xff000000ff0000,6,[2,1,5,0],false) :=
  mkSlice (w := 16) n108_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s37 : SliceProp true n108_R n108_T (0xf000f,4,[1,0,4],false) :=
  mkSlice (w := 0) n108_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s38 : SliceProp true n108_R n108_T (0xff00ff00,4,[0,2,4,1],false) :=
  mkSlice (w := 8) n108_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s39 : SliceProp true n108_R n108_T (0xffff,5,[0,1,3,2],false) :=
  mkSlice (w := 0) n108_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s40 : SliceProp true n108_R n108_T (0xf0f0000,4,[0,3,1],false) :=
  mkSlice (w := 16) n108_B n35_B n35_L (by decide +kernel)
def n108_Z : List SliceD := [(0x5555555555555555,6,[1,5,2,4,3],false),(0xaaaaaaaaaaaaaaaa,7,[3,2,1,5,4],false),(0xcccccccc,4,[3,4,0,2],true),(0xff00ff00ff00ff,8,[2,1,5,0,4],false),(0xff00ff00ff00ff00,5,[0,2,1,5,4],false),(0xffff0000ffff,6,[0,1,5,3,2],false),(0xffffffff,8,[0,2,4,3,1],false),(0xffffffff00000000,6,[4,3,2,0,1],true),(0x1111111111111111,4,[5,2,4,3],false),(0x2222222222222222,6,[3,2,4,5],false),(0x505050505050505,4,[1,5,3,4],false),(0xa0a0a0a0a0a0a0a,5,[3,1,5,4],false),(0xa0a0a0a0a0a0a0a0,5,[1,3,4,5],false),(0xaa55aa55aa55aa55,8,[2,1,5,4,0],false),(0xa000a000a000a,4,[1,5,4],false),(0xaaaa5555aaaa5555,6,[2,3,1,5,0],false),(0xaaaa0000aaaa,5,[1,5,3,2],false),(0xaaaaaaaa,6,[3,2,4,1],false),(0x5555555500000000,4,[3,4,2,1],true),(0x303030303030303,5,[0,3,5,4],false),(0x3030303030303030,6,[0,4,3,5],false),(0x33003300330033,6,[2,0,5,4],false),(0x3300330033003300,4,[0,2,4,5],false),(0x333300003333,5,[0,5,3,2],false),(0x3333000033330000,5,[2,0,3,5],false),(0x3333333300000000,4,[4,3,2,0],true),(0xcccccccc00000000,4,[3,4,0,2],true),(0xf000f000f000f0,5,[1,5,0,4],false),(0xf000f000f000f00,4,[0,1,5,4],false),(0xf0f00f0ff0f00f0f,8,[0,1,5,3,2],false),(0xf0f00000f0f0,5,[0,1,5,3],false),(0xf0f00000f0f0000,5,[0,1,5,3],false),(0xf0f00000f0f00000,5,[0,1,5,3],false),(0xf0f0f0f,7,[0,3,1,4],false),(0xf0f0f0f0,6,[0,4,3,1],false),(0xff000000ff00,4,[0,1,5,2],false),(0xff000000ff0000,6,[2,1,5,0],false),(0xf000f,4,[1,0,4],false),(0xff00ff00,4,[0,2,4,1],false),(0xffff,5,[0,1,3,2],false),(0xf0f0000,4,[0,3,1],false)]
theorem n108_Z_ok : ∀ s ∈ n108_Z, SliceProp true n108_R n108_T s := by
  simp only [n108_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n108_s0
  · exact n108_s1
  · exact n108_s2
  · exact n108_s3
  · exact n108_s4
  · exact n108_s5
  · exact n108_s6
  · exact n108_s7
  · exact n108_s8
  · exact n108_s9
  · exact n108_s10
  · exact n108_s11
  · exact n108_s12
  · exact n108_s13
  · exact n108_s14
  · exact n108_s15
  · exact n108_s16
  · exact n108_s17
  · exact n108_s18
  · exact n108_s19
  · exact n108_s20
  · exact n108_s21
  · exact n108_s22
  · exact n108_s23
  · exact n108_s24
  · exact n108_s25
  · exact n108_s26
  · exact n108_s27
  · exact n108_s28
  · exact n108_s29
  · exact n108_s30
  · exact n108_s31
  · exact n108_s32
  · exact n108_s33
  · exact n108_s34
  · exact n108_s35
  · exact n108_s36
  · exact n108_s37
  · exact n108_s38
  · exact n108_s39
  · exact n108_s40
def n108_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(8,[]),(10,[]),(4,[]),(0,[]),(35,[]),(26,[]),(23,[]),(28,[]),(5,[]),(11,[]),(12,[]),(9,[]),(27,[]),(39,[]),(32,[]),(17,[]),(1,[]),(33,[]),(20,[]),(36,[]),(13,[]),(16,[]),(3,[]),(24,[]),(5,[(1,1,2)]),(11,[(1,1,2)]),(12,[(1,0,3)]),(35,[(1,1,2)]),(16,[(1,0,1)]),(30,[(1,1,2)]),(33,[(3,2,3)]),(36,[(1,1,2)]),(30,[]),(6,[]),(1,[(1,2,3)]),(19,[]),(3,[(1,1,2)]),(7,[]),(34,[]),(21,[]),(18,[]),(3,[(0,1,3),(1,2,5)]),(3,[(0,1,3)]),(14,[]),(22,[]),(14,[(1,0,1)]),(13,[(1,1,4),(1,1,2)]),(16,[(1,0,1),(3,3,4)]),(1,[(1,2,3),(3,0,5)]),(36,[(1,1,3),(1,1,2)]),(17,[(1,0,2)]),(11,[(1,0,3),(1,1,2)]),(12,[(1,1,2),(1,0,3)]),(5,[(1,0,1),(1,1,2)]),(11,[(1,0,3)]),(12,[(1,1,2)]),(5,[(1,0,1)]),(39,[(1,0,1)]),(11,[(1,1,2),(1,0,3)]),(5,[(1,1,2),(1,0,1)]),(12,[(1,0,3),(1,1,2)]),(16,[(1,0,1),(0,3,4)]),(24,[(1,1,2)]),(11,[(1,1,2),(1,0,4)]),(4,[(1,2,3)]),(28,[(1,1,2)]),(6,[(3,3,4)]),(5,[(1,1,2),(3,4,5)]),(34,[(3,2,3)]),(34,[(0,2,3)]),(1,[(1,2,3),(0,0,5)]),(40,[]),(5,[(1,1,2),(0,4,5)]),(36,[(1,1,2),(1,1,3)]),(6,[(0,1,4)]),(31,[(0,0,2),(1,1,4)]),(38,[]),(27,[(1,0,1)]),(1,[(1,2,3),(1,0,5)]),(5,[(1,1,2),(2,0,5)]),(20,[(2,0,3)]),(3,[(3,1,3),(3,2,5)]),(9,[(1,0,2)]),(23,[(2,0,1)]),(20,[(2,0,2)]),(30,[(2,0,1)]),(20,[(0,0,1),(1,2,4)]),(5,[(2,0,1)]),(39,[(2,0,1)]),(20,[(0,0,1)]),(3,[(3,1,3)]),(33,[(2,0,2)]),(20,[(1,1,2)]),(9,[(3,0,2)]),(20,[(2,1,2)]),(9,[(1,0,3)]),(31,[]),(9,[(1,2,3)]),(36,[(3,1,3)]),(9,[(2,2,3),(1,0,4)]),(9,[(2,2,3)]),(24,[(0,0,3)]),(25,[]),(33,[(0,0,2)]),(3,[(1,0,3)]),(36,[(1,0,3)]),(1,[(2,0,2)]),(1,[(2,0,2),(1,2,3)]),(9,[(2,0,1)]),(17,[(2,0,1)]),(1,[(2,0,3)]),(34,[(2,0,2)]),(36,[(3,2,3)]),(32,[(1,1,2)]),(13,[(1,0,1),(1,1,2)]),(19,[(2,0,2)]),(24,[(3,0,3)]),(23,[(2,1,3)]),(9,[(3,1,3)]),(13,[(1,1,2)]),(9,[(0,0,3)]),(3,[(1,1,2),(2,3,5)]),(23,[(0,1,3)]),(9,[(0,1,3),(2,0,4)]),(31,[(1,1,2)]),(9,[(0,1,3)]),(9,[(3,1,3),(2,0,4)]),(3,[(1,1,2),(3,0,5)]),(24,[(3,2,3)]),(33,[(0,2,3)]),(13,[(3,1,2)]),(14,[(3,0,1)]),(1,[(3,2,3)]),(33,[(2,0,1)]),(17,[(1,1,2)]),(33,[(0,0,3),(1,2,4)]),(36,[(1,1,3)]),(12,[(2,1,2)]),(23,[(1,0,1)]),(5,[(1,0,2)]),(30,[(2,0,2)]),(34,[(0,0,1),(1,2,4)]),(5,[(2,0,2)]),(13,[(1,1,2),(0,4,5)]),(9,[(0,1,3),(1,0,2)]),(9,[(3,1,3),(1,0,2)]),(16,[(3,0,1)]),(11,[(3,1,2)]),(40,[(1,0,1)]),(30,[(3,1,2)]),(12,[(3,0,3)]),(5,[(3,1,2)]),(33,[(0,0,3),(1,1,4)]),(27,[(0,2,3)]),(30,[(2,0,2),(1,1,2)]),(5,[(2,0,2),(1,1,2)]),(30,[(1,1,2),(2,0,4)]),(17,[(1,0,2),(1,1,2)]),(9,[(1,0,2),(0,1,3)]),(39,[(0,1,3)]),(39,[(2,1,3)]),(9,[(3,2,3),(1,0,2)]),(13,[(1,0,3)]),(13,[(3,0,3)]),(32,[(1,0,3)]),(20,[(2,0,3),(0,0,1)]),(34,[(0,0,1)]),(33,[(0,0,3)]),(33,[(1,1,2)]),(1,[(1,0,2)]),(37,[]),(1,[(1,0,2),(1,2,3)]),(21,[(0,0,2)]),(21,[(3,0,2)]),(3,[(1,1,2),(0,0,5)]),(20,[(3,2,3)]),(33,[(3,1,2)]),(9,[(3,2,3)]),(36,[(3,1,2)]),(3,[(3,1,2)]),(20,[(1,2,3)]),(20,[(2,0,1)]),(36,[(1,1,2),(0,0,4)]),(31,[(3,1,2)]),(36,[(1,1,2),(3,0,4)]),(32,[(3,1,2)]),(15,[(1,2,3)]),(15,[]),(27,[(2,2,3)]),(34,[(2,0,1)]),(3,[(3,2,3)]),(17,[(1,2,3)]),(17,[(2,2,3)]),(17,[(2,2,3),(1,0,4)]),(3,[(3,2,3),(1,1,2)]),(17,[(3,0,2)]),(34,[(1,1,2)]),(17,[(2,0,2)]),(34,[(2,1,2)]),(17,[(1,1,3)]),(21,[(0,1,2)]),(21,[(2,1,2)]),(3,[(1,0,1),(1,1,2)]),(36,[(1,0,1),(1,1,2)]),(36,[(1,1,2),(1,0,1)]),(32,[(1,1,2),(3,3,4)]),(3,[(1,0,1)]),(6,[(1,3,4)]),(17,[(2,0,3)]),(17,[(3,1,3)]),(3,[(1,1,2),(0,1,3)]),(1,[(1,2,3),(2,0,5)]),(1,[(1,2,3),(1,0,2)]),(3,[(1,1,2),(0,3,5)]),(17,[(0,1,3)]),(9,[(3,0,3)]),(36,[(1,1,2),(3,1,2)]),(17,[(0,0,3)]),(36,[(3,1,2),(1,1,2)]),(40,[(3,1,2)]),(33,[(3,2,3),(1,1,4)]),(21,[(0,0,2),(2,3,4)]),(24,[(0,2,3)]),(1,[(1,2,3),(1,0,3)]),(29,[(1,1,2),(0,4,5)]),(16,[(2,0,1)]),(5,[(2,1,2)]),(30,[(2,1,2)]),(1,[(1,0,3)]),(17,[(1,0,3)]),(7,[(1,1,3)]),(34,[(0,0,3)]),(20,[(0,0,3)]),(39,[(0,0,2)]),(20,[(1,1,2),(0,0,4)]),(23,[(0,0,2)]),(33,[(3,1,3)]),(34,[(0,0,2)]),(17,[(3,0,3)]),(17,[(3,2,3)]),(23,[(2,1,3),(2,2,4)]),(27,[(0,2,3),(1,0,1)]),(30,[(0,0,3),(1,1,2)]),(34,[(3,1,3)]),(20,[(3,2,3),(1,1,2)]),(36,[(1,0,3),(1,1,2)]),(36,[(2,0,3),(1,1,2)]),(17,[(1,0,1)]),(34,[(1,1,2),(0,0,4)]),(29,[]),(12,[(3,1,2)]),(13,[(1,1,4)]),(13,[(1,2,4)]),(13,[(1,2,4),(3,1,5)]),(36,[(0,2,3)]),(6,[(0,1,3)]),(3,[(3,0,2)]),(6,[(2,1,2)])]
def n108_t : Tabs := (n108_C.map (mkCut true n108_Z),[],[[]],[2,3,6,7,9,10,11,13,17,18,21,22,25,29,32,33,34,35,36,37,38,39,40,41,42,43,50,52,54],[0,1,4,5,8,12,14,15,16,19,20,23,24,26,27,28,30,31,44,45,46,47,48,49,51,53,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_tp : TabsP true n108_R n108_T n108_t :=
  mkTabsP (cutsGood n108_Z_ok (by decide +kernel)) (by decide +kernel)
def n108_PM : List Nat := [4,8,64,0x80,0x200,0x400,0x800,0x2000,0x20000,0x40000,0x200000,0x400000,0x2000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x4000000000000,0x10000000000000,0x40000000000000]
def n108_QM : List Nat := [1,2,16,32,0x100,0x1000,0x4000,0x8000,0x10000,0x80000,0x100000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n108_C16 := toC16 n108_t.cuts
def n108_K16 := toC16 (n108_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_cfg : DagCfg true n108_R n108_T n108_E n108_t 259 259 34359738367 29 35 34359738368 0x100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n108_PM n108_QM n108_C16 n108_K16 := mkDagCfg n108_B n108_tp (by decide +kernel)
def n108_d4_0 : List (List Nat) := [[w13,w103,w176,w179,w234],[w150,w193,w201,w209,w234],[w29,w103,w179,w207,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l4_0 : LevelN true n108_T 4 n108_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n108_cfg (LevelN_nil true n108_T 3) rfl rfl (by decide +kernel)
def n108_d4 : List (List Nat) := n108_d4_0
theorem n108_l4 : LevelN true n108_T 4 n108_d4 := n108_l4_0
def n108_x4 := toC16 n108_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len4 : 3 = n108_d4.length := by decide +kernel
def n108_d5_0 : List (List Nat) := [[w34,w143,w179,w194,w209,w234],[w143,w150,w179,w192,w209,w234],[w143,w149,w194,w209,w234],[w34,w143,w194,w209,w234],[w143,w150,w192,w194,w209,w234],[w13,w143,w150,w194,w234],[w57,w150,w179,w195,w209,w234],[w34,w143,w179,w195,w209,w234],[w72,w143,w150,w179,w209,w234],[w17,w23,w34,w103,w209,w234],[w103,w176,w179,w209,w234],[w13,w103,w134,w149,w179,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l5_0 : LevelN true n108_T 5 n108_d5_0 :=
  levelStep_fast (nl := 3) (nx := n108_x4) (hintWords 512 7 [0xd468341a0d06801,0xc068341a8d4523e,0xd46a3f0e8046829,0x1248849148a46c36,0x40c3503]) n108_cfg n108_l4 n108_len4 rfl (by decide +kernel)
def n108_d5_1 : List (List Nat) := [[w103,w135,w149,w179,w209,w234],[w103,w143,w147,w179,w209,w234],[w34,w103,w138,w179,w209,w234],[w34,w103,w135,w179,w209,w234],[w23,w103,w138,w150,w209,w234],[w1,w15,w20,w150,w209,w234],[w47,w103,w152,w179,w209,w234],[w36,w47,w103,w179,w209,w234],[w1,w150,w194,w198,w209,w234],[w34,w103,w194,w198,w209,w234],[w103,w150,w192,w198,w209,w234],[w1,w150,w194,w201,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l5_1 : LevelN true n108_T 5 n108_d5_1 :=
  levelStep_fast (nl := 3) (nx := n108_x4) (hintWords 512 7 [0xce0835199106a1b]) n108_cfg n108_l4 n108_len4 rfl (by decide +kernel)
def n108_d5_2 : List (List Nat) := [[w34,w103,w194,w201,w209,w234],[w103,w150,w192,w201,w209,w234],[w13,w103,w150,w194,w201,w234],[w1,w119,w150,w194,w214,w234],[w1,w73,w150,w179,w198,w209],[w103,w166,w179,w198,w209,w234],[w103,w107,w179,w198,w209,w234],[w103,w166,w177,w179,w209,w234],[w20,w100,w103,w150,w209,w234],[w23,w34,w97,w103,w198,w209],[w68,w103,w150,w179,w209,w234],[w29,w103,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l5_2 : LevelN true n108_T 5 n108_d5_2 :=
  levelStep_fast (nl := 3) (nx := n108_x4) (hintWords 512 7 [0x108841b1ea783a35,0xe50521378841b]) n108_cfg n108_l4 n108_len4 rfl (by decide +kernel)
def n108_d5_3 : List (List Nat) := [[w103,w149,w179,w186,w207,w234],[w23,w34,w103,w186,w209,w234],[w23,w103,w119,w147,w209,w221],[w23,w33,w103,w119,w209,w234],[w33,w103,w119,w179,w207,w234],[w103,w119,w147,w196,w209,w234],[w23,w103,w119,w147,w209,w234],[w103,w119,w147,w179,w207,w234],[w23,w30,w95,w119,w150,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l5_3 : LevelN true n108_T 5 n108_d5_3 :=
  levelStep_fast (nl := 3) (nx := n108_x4) (hintWords 512 7 [0x6b05]) n108_cfg n108_l4 n108_len4 rfl (by decide +kernel)
def n108_d5 : List (List Nat) := ((n108_d5_0 ++ n108_d5_1) ++ (n108_d5_2 ++ n108_d5_3))
theorem n108_l5 : LevelN true n108_T 5 n108_d5 := (LevelN_append (LevelN_append n108_l5_0 n108_l5_1) (LevelN_append n108_l5_2 n108_l5_3))
def n108_x5 := toC16 n108_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len5 : 45 = n108_d5.length := by decide +kernel
def n108_d6_0 : List (List Nat) := [[w15,w34,w143,w179,w209,w234],[w15,w23,w143,w150,w209,w234],[w143,w150,w179,w194,w209,w234],[w143,w150,w194,w209,w234],[w73,w143,w150,w179,w209,w234],[w90,w143,w149,w179,w209,w234],[w34,w90,w143,w179,w209,w234],[w23,w90,w143,w150,w179,w209,w234],[w13,w90,w143,w150,w179,w234],[w57,w97,w150,w179,w209,w234],[w97,w143,w150,w179,w195,w209,w234],[w143,w150,w179,w195,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_0 : LevelN true n108_T 6 n108_d6_0 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0xc0341a0d8a43629,0xa4521a0d0a45230,0xb45a2d188b45a2d,0xb40229148a45a2d,0xb45a34008046801,0x40303170d46a35,0xa45a2e168745a36,0xc83a2d820b46c2d,0x45a011a0046801,0xd0023c008d0023b,0xd87a2d168ec6801,0x41468351b0d06a35,0x745a36830d46835,0x746c2d148b60e2d,0xa40201840746c1d,0x402361b0b45a29,0xf8783c148a40201,0xfa0a2e1f0687c1a,0x6834291f068343e,0xc0523e0d868341a,0x6c601a0d06c361b,0x6834301841a0630,0xb45a01148c05230,0xd8361b0c0743a18,0xc83a1d0e8743a36,0x29148743b08,0x43a0100c243401,0x40201848a4521a,0x6142e169000201,0xb46c2d170b85a01,0x5a1a]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_1 : List (List Nat) := [[w97,w143,w150,w179,w209,w211,w234],[w97,w143,w149,w179,w209,w234],[w34,w97,w143,w179,w209,w234],[w97,w143,w150,w179,w209,w220,w234],[w23,w97,w143,w150,w179,w209,w234],[w13,w97,w143,w150,w179,w209,w234],[w17,w34,w103,w179,w209,w234],[w17,w23,w103,w150,w209,w234],[w103,w150,w179,w200,w209,w234],[w103,w134,w149,w179,w209,w234],[w13,w103,w134,w150,w179,w234],[w13,w103,w143,w149,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_1 : LevelN true n108_T 6 n108_d6_1 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0xf87c29170005236,0x68001a0d000001a,0xc06029850005200,0x30b008b4001a,0x4342d16804361a,0x6c362e0d8740200,0x110880000068341b,0x6884420d86c8c45,0x104824120c305c1a,0x1048441208688241,0x104823420c308447,0x108844221104821a,0x1045c410e104821e,0x68641c20920821c,0x1261a1a249243449,0x1209200001088449,0x761c4922068921a,0x6c00000c068341a,0x6494190c870381b,0xa61e00148683d0e,0x990e]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_2 : List (List Nat) := [[w34,w103,w143,w179,w209,w220,w234],[w23,w34,w103,w143,w179,w209,w234],[w13,w34,w103,w143,w179,w209,w234],[w95,w143,w150,w179,w209,w234],[w103,w138,w150,w179,w209,w234],[w23,w103,w143,w150,w209,w220,w234],[w103,w143,w150,w179,w209,w216,w234],[w100,w143,w150,w179,w209,w234],[w103,w141,w150,w179,w209,w234],[w102,w143,w150,w179,w209,w234],[w103,w142,w150,w179,w209,w234],[w91,w143,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_2 : LevelN true n108_T 6 n108_d6_2 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x2221a148d6201b,0x1161829001143429,0x43c2989000521a,0x402010e8b40201,0x10482010e8a40236,0xa46a35268043801,0x402290e8a45229,0x40201168040201,0x10482010d874021d,0xb86a35268040001,0x5a180ec4c5d11,0x6800010d0062629,0xd8020116800021b,0x1209040000,0x45a01000000000,0x48241008009e01,0,0x6c01008b40001,0x40000000000000,0x1209040200,0x40200000000000,0x46c01008b40201,0x14002010e8043a1d,0x148a43a01]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_3 : List (List Nat) := [[w103,w135,w150,w179,w209,w234],[w103,w119,w150,w179,w209,w217,w221],[w103,w112,w149,w179,w209,w234],[w34,w103,w122,w179,w209,w234],[w23,w103,w122,w150,w209,w234],[w103,w122,w150,w179,w207,w209,w234],[w4,w15,w47,w150,w179,w209,w234],[w1,w15,w150,w175,w179,w209,w234],[w15,w20,w103,w150,w209,w234],[w15,w23,w103,w150,w175,w209,w234],[w47,w103,w150,w179,w190,w209,w234],[w1,w15,w47,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_3 : LevelN true n108_T 6 n108_d6_3 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x4021d008040201,0x4361b008740250,0x640200009048201,0x340b0100e250f,0x124844224868921a,0x11034490d1989249,0x154001b33124cc49,0x881b000680000,0x2d000000000,0x1d09c000e0000200,0x10482410d1048314,0x104384120908821b,0x10482410d1048200,0x10839140d9388241,0x803000208003642,0x803c24]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_4 : List (List Nat) := [[w15,w47,w103,w149,w179,w209,w234],[w15,w34,w47,w103,w179,w209,w234],[w103,w119,w152,w179,w209,w234],[w36,w103,w119,w179,w209,w234],[w103,w150,w179,w201,w209,w234],[w103,w136,w149,w179,w209,w234],[w34,w103,w136,w179,w209,w234],[w23,w103,w136,w150,w179,w209,w234],[w13,w103,w136,w150,w179,w234],[w4,w119,w150,w179,w194,w209,w234],[w103,w150,w194,w198,w209,w234],[w103,w119,w150,w179,w192,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_4 : LevelN true n108_T 6 n108_d6_4 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x1d43d16124540066,0x108847c170683400,0xa43629149f22a7c,0x68522e170b8fe29,0x1fcfe2e0d86c361b,0x1048229148a4ff16,0x104000021104821a,0x10400410e1040041,0xf6000d0000000,0x3c00000009242,0x1e0006c0000,0x221d8001a,0xa43041209040000,0xe00000643200,0x1048201268cc6600,0x45ca61d208d08241,0x1063042211088441,0x10438418c9048241,0xc000a10070820e,1]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_5 : List (List Nat) := [[w1,w119,w150,w179,w194,w209,w234],[w103,w119,w149,w179,w194,w209,w234],[w34,w103,w119,w179,w194,w209,w234],[w103,w119,w150,w179,w192,w209,w234],[w4,w46,w119,w150,w194,w209,w221],[w4,w119,w150,w194,w209,w234],[w103,w150,w194,w201,w209,w234],[w103,w119,w150,w192,w194,w209,w221],[w1,w119,w150,w194,w209,w234],[w103,w119,w149,w194,w209,w234],[w34,w103,w119,w194,w209,w234],[w103,w119,w150,w192,w194,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_5 : LevelN true n108_T 6 n108_d6_5 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0xa5222e00c5d2033,0x1c92503210008442,0x46435043b000ed18,0x40233008048200,0x740233008040233,0x4024d00a6c0201,0xa4525447134029c,0xd08241209045254,0x10884418d14c3a41,0x106384120c6c8442,0xde3a1c20838821c,0xcc0201009345201,0x40201480040201,0x14002018d0053a1d,0x15052292a478b201,0x27c687b829ec6829,0x1ed322914a445229,0x265407b249248442,0x783c293d9d83c7b,0xd4f61e1a8d46a35,0xa524291a9da0c76,0x284ec44221da3629,0x3852010ec1c5276,0x23841]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_6 : List (List Nat) := [[w13,w103,w119,w150,w194,w234],[w4,w90,w150,w179,w198,w209,w234],[w4,w73,w119,w150,w179,w209],[w73,w103,w150,w179,w198,w209,w234],[w1,w90,w150,w179,w198,w209,w234],[w90,w103,w149,w179,w198,w209,w234],[w34,w90,w103,w179,w198,w209,w234],[w1,w73,w119,w150,w179,w209],[w103,w119,w166,w179,w209,w234],[w103,w107,w119,w179,w209,w234],[w103,w105,w119,w150,w179,w209,w234],[w103,w121,w149,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_6 : LevelN true n108_T 6 n108_d6_6 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x646a350c8fc523f,0xa43a078401c3a19,0x1e3a070f0a452a2,0x1342000148a41c07,0xa40201008043a00,0x1389c420c2700229,0x4040188f9041c41,0x5c42214823f17,0x9d182748434ad,0x402010e80436ae,0x53a29149640201,0x488341a28004031f,0x280f649249ee407b,0x1d8361b149ec367b,0x1da421a3b06cec1e,0x45276509d88844,0xf87c1a000700200,0x4921000e400,0xe400]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_7 : List (List Nat) := [[w34,w103,w121,w179,w209,w234],[w4,w103,w150,w179,w186,w209,w234],[w103,w150,w175,w179,w195,w209,w234],[w20,w97,w103,w150,w179,w209,w234],[w103,w150,w175,w179,w180,w209,w234],[w1,w20,w103,w150,w179,w209,w234],[w20,w103,w150,w209,w234,w237],[w100,w103,w150,w175,w179,w209,w234],[w88,w103,w150,w175,w179,w209,w234],[w34,w97,w103,w179,w198,w209,w221],[w96,w103,w150,w179,w198,w209,w234],[w97,w103,w150,w179,w202,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_7 : LevelN true n108_T 6 n108_d6_7 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0xc03400001c8001b,0x221d40030,0x1342041611040000,0x10482410d869921b,0x6c344e20804821a,0x841b209388241,0x10482418a0043441,0x1048241208008241,0x420e106461b,0x3841209088241,0xc44800918680041,0x6a0748206]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_8 : List (List Nat) := [[w97,w103,w149,w179,w198,w209,w234],[w34,w97,w103,w179,w198,w209,w234],[w23,w97,w103,w150,w198,w209,w234],[w103,w150,w180,w198,w209,w234],[w23,w103,w149,w198,w209,w234],[w14,w103,w149,w179,w209,w234],[w103,w149,w179,w198,w207,w209,w234],[w23,w34,w103,w198,w209,w234],[w34,w103,w179,w198,w207,w209,w234],[w23,w88,w103,w150,w198,w209,w234],[w11,w103,w150,w179,w198,w209,w234],[w98,w103,w150,w179,w198,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_8 : LevelN true n108_T 6 n108_d6_8 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0xb88324170005c00,0x1040041208000124,0x1088400001080000,0x84000d0000000,0x1080000248008400,0x248000000,0x24800210009c00,0x748200001100000,0x3a41]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_9 : List (List Nat) := [[w103,w150,w181,w198,w209,w234],[w103,w154,w179,w209,w234],[w103,w149,w179,w185,w209,w234],[w103,w173,w179,w209,w234],[w34,w103,w179,w186,w209,w221,w234],[w97,w103,w150,w179,w186,w209,w234],[w1,w103,w150,w179,w186,w209,w234],[w103,w149,w179,w186,w209,w234],[w34,w103,w179,w186,w209,w234],[w23,w103,w150,w186,w209,w234],[w103,w150,w179,w186,w207,w234],[w47,w99,w103,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_9 : LevelN true n108_T 6 n108_d6_9 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x1040000211043a41,0x1043841001048241,0x903642000008200,0x6cf61b211089c42,0x10836670d9f83672,0x1ec8472211088442,0x1089c423d86c361b,0x1ece47b21138844e,0x124e43e249243472,0x108844200108881e,0x6c4866249989242,0x124367e0d9383624,0x6cce1b3f1247c1b,0x1c8e44927090484e,0x138e4490d86c3649,0x1c892ad2719c9c49,0x8082000006ce449,0x104841e0d86a4a41,0x6c3a1c0c3688220,0x10884420d1087c42,0x3c42931088442,0x10892425b9089200,0x6c3c1e3349c84ab,0xc084423a86c361e,0x1108800000683430,0x78ea462211250b9,0x1048242209043a75,0x10882416f9043841,0x7438810e1048328,0x3d270e070381e,0x60381c100703800,24]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_10 : List (List Nat) := [[w97,w103,w113,w150,w179,w209,w234],[w47,w97,w103,w149,w179,w209,w234],[w34,w47,w97,w103,w179,w209,w234],[w13,w47,w97,w103,w150,w179,w234],[w23,w47,w103,w149,w179,w209,w234],[w47,w103,w149,w179,w207,w234],[w13,w47,w103,w149,w179,w234],[w23,w34,w47,w103,w179,w209,w234],[w13,w34,w47,w103,w179,w234],[w47,w100,w103,w150,w179,w209,w234],[w47,w88,w103,w150,w179,w209,w234],[w34,w103,w119,w179,w195,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_10 : LevelN true n108_T 6 n108_d6_10 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x6000756b800cc00,0x49c00e1211080000,0x3c00000000000,0x124fa7d0019c0049,0x3c0033000e400,0x1c8e400394a0ea00,0x600075000780044,0x600000]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_11 : List (List Nat) := [[w72,w103,w119,w150,w179,w209,w221],[w103,w119,w147,w179,w209,w221,w234],[w23,w34,w103,w119,w209,w220,w221],[w34,w103,w119,w179,w209,w216,w221],[w23,w95,w119,w150,w209,w221],[w95,w119,w150,w179,w207,w221],[w31,w103,w119,w179,w209,w216,w221],[w103,w140,w150,w179,w195,w209,w234],[w103,w119,w149,w179,w195,w209,w234],[w34,w103,w119,w179,w195,w209,w234],[w48,w97,w103,w150,w179,w209,w234],[w13,w97,w103,w119,w149,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_11 : LevelN true n108_T 6 n108_d6_11 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x86520d078098a03,0x2c0c0014ca4000f,0xb40603018a40c02,0x3b1d81602820102d,0xb4e402028140a38,0x4288400171048241,0x131ae1a000743400]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_12 : List (List Nat) := [[w23,w34,w97,w103,w119,w179,w209],[w72,w103,w119,w150,w179,w209,w234],[w49,w97,w103,w150,w179,w209,w234],[w103,w119,w150,w179,w209,w217,w234],[w95,w119,w149,w179,w209,w234],[w49,w103,w149,w179,w209,w234],[w33,w103,w119,w179,w209,w234],[w23,w103,w119,w149,w209,w220,w234],[w103,w119,w149,w179,w207,w220,w234],[w103,w119,w149,w179,w209,w216,w234],[w103,w119,w149,w179,w209,w219,w234],[w91,w119,w149,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_12 : LevelN true n108_T 6 n108_d6_12 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x42c000116c908a1b,0x68000116800002d,0x1c8fa29148a4521b,0x1f452b83e9f48442,0xa45229149c8e47d,0x42001c8001a,0x390000049,0xb8fa1b3e9c80000,0x121707d3e9088466,0x52003ecae54b7,0x68007b95800532a,0xa4524e0d000f61b,0x1f4ccb7391f45229,0x1c8e47d3e8a5707d]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_13 : List (List Nat) := [[w103,w119,w147,w179,w209,w234],[w34,w95,w119,w179,w209,w234],[w34,w49,w103,w179,w209,w234],[w23,w34,w103,w119,w209,w220,w234],[w34,w103,w119,w179,w207,w220,w234],[w34,w103,w119,w179,w209,w216,w234],[w34,w103,w119,w179,w209,w219,w234],[w34,w91,w119,w179,w209,w234],[w103,w139,w150,w179,w209,w234],[w95,w139,w150,w179,w209,w234],[w23,w95,w119,w150,w209,w234],[w95,w119,w150,w179,w207,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_13 : LevelN true n108_T 6 n108_d6_13 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 512 7 [0x2e4e4725ccb0eb10,0x138e4c55d0783c75,0x4ba5ab978bc4e41a,0xa4e4f2793c9e472,0x3cceab9148a45229,0x1c85229148a574f3,0x78001a001c83600,0x1100000,0x29968000000,0xec1a0d800532e,0x274e429001d85c1b,0x1d57229148a4e49d,0x4000014ae93a9d,0xec008045a00,0x1209040200,0,0x4022f168040201,0x10402f214805d801,0x3ac304d008700241,0xa45229148a45229,0xb4522916904822d,0x2049a2d0e0b45ace,0x3b05229148a4532f,0x70381c763cc3aec,0xa452ec793a9d81c,0x393b05229]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6_14 : List (List Nat) := [[w23,w49,w103,w150,w209,w234],[w49,w103,w150,w179,w207,w234],[w23,w103,w119,w150,w207,w220,w234],[w103,w119,w146,w179,w209,w216,w234],[w31,w103,w119,w179,w209,w216,w234],[w23,w103,w150,w179,w197,w209,w234],[w103,w150,w181,w199,w209,w234],[w91,w137,w150,w179,w209,w234],[w91,w119,w168,w179,w209,w234],[w63,w91,w119,w179,w209,w234],[w52,w95,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_14 : LevelN true n108_T 6 n108_d6_14 :=
  levelStep_fast (nl := 45) (nx := n108_x5) (hintWords 256 8 [0x1c00000000002d,0x2900000700000000,0x727d1a721b482400,0x42411d4141414127,0x411c410041410000,0x101010100004100,0x19d290154010132,0x29295901500101f0,0x1f6019d72010101,0x172722929019d01,0x10129297d7d017d,0xfe0129017d0101f7,41]) n108_cfg n108_l5 n108_len5 rfl (by decide +kernel)
def n108_d6 : List (List Nat) := (((n108_d6_0 ++ (n108_d6_1 ++ n108_d6_2)) ++ ((n108_d6_3 ++ n108_d6_4) ++ (n108_d6_5 ++ n108_d6_6))) ++ (((n108_d6_7 ++ n108_d6_8) ++ (n108_d6_9 ++ n108_d6_10)) ++ ((n108_d6_11 ++ n108_d6_12) ++ (n108_d6_13 ++ n108_d6_14))))
theorem n108_l6 : LevelN true n108_T 6 n108_d6 := (LevelN_append (LevelN_append (LevelN_append n108_l6_0 (LevelN_append n108_l6_1 n108_l6_2)) (LevelN_append (LevelN_append n108_l6_3 n108_l6_4) (LevelN_append n108_l6_5 n108_l6_6))) (LevelN_append (LevelN_append (LevelN_append n108_l6_7 n108_l6_8) (LevelN_append n108_l6_9 n108_l6_10)) (LevelN_append (LevelN_append n108_l6_11 n108_l6_12) (LevelN_append n108_l6_13 n108_l6_14))))
def n108_x6 := toC16 n108_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len6 : 179 = n108_d6.length := by decide +kernel
def n108_d7_0 : List (List Nat) := [[w47,w103,w150,w179,w209,w234],[w15,w143,w150,w179,w209,w234],[w119,w143,w150,w179,w194,w209,w221],[w119,w143,w150,w194,w209,w221],[w90,w143,w150,w179,w209,w234],[w97,w143,w150,w179,w209,w234],[w17,w103,w150,w179,w209,w234],[w103,w134,w150,w179,w209,w234],[w103,w143,w149,w179,w209,w234],[w34,w103,w143,w179,w209,w234],[w103,w143,w150,w179,w209,w220,w234],[w103,w143,w150,w179,w209,w234,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_0 : LevelN true n108_T 7 n108_d7_0 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x3219000683200,0x7000190c8003619,0x64321c0e0640018,0x743000000003200,0x74381c0e8743a1d,0x1d0e064321c,0x64381e0e0703c1d,0x7800000f8783819,0x401c0e070381e,0x6400000c8703800,0xb83601118b80218,0x4341a168b83401,0xbc021d0e8045c1d,0x43401170a40229,0x68021a008b4021a,0x6834010d0043401,0x6c341b0d06c5a2d,0x76061b0d06c5c1a,0xa45a2e170b45c2d,0xb4641d14876082d,0x4022d008b40204,0xb4022d16c14662d,0xb40216168dc022d,0xb46e330b0b40218,0xe402011c0e0702d,0xb4662d1d0b42c2d,0xe00204020045a39,0x45a01168046e01,0xcc0e07008e40216,0xdc02070381c0306,0xdc022d0a8046e01,0xdc0239008dc0216,0xb45a371b8cc0216,0xe072371c0e07238,0x585a391c0dc7037,0x58722d198b4742d,0x6c021d0e8042c39,0x743a010e868021d,0xd83a1d0e8060d05,0x74021d0e804341a,0x68021a008680307,0x478010d0043401,0x6c341b0d068021a,0x6836360d06c3636,0x746d090d8683708,0xda1429148b86c1d,0x430030b0e8d83a1d,0x434021a0086c0223,0x43c3a01170bc030e,0x4341a0d0743a01,0x200008000200,0x40001,0x6c341b0d06c3400,0x6c000088068361a,0x5c1d174483b11,0x1062800000762600,0x10882010d1043401,0xb8841b2084c362e,0x1043819208683441,0xb8822e21904321c,0x104024200868022e,0x434010d068821a,0x68841a00868021c,0x1083642210688241,0x45436420d8b8841c,0x1045c2e20870821c,0xc838320e458822e,0x43201008680201,0x68021c00868021a,0x4321c008683201,0x6c321900868021a,0x7002190c8640213,0x64321c0e0640317,0x689019008643201,0x6436190e06c381c,0x6c341b8c068321c,0x705c1c0e070381e,0x6438190c870382e,0x68341a0d0683519,0x685c1a0d068341a,0x68341a0d06a101a,0x341a0d0000110,0x68001a00068341a,0x6801180d0005c1a,0x258003400,0x68341a0d068341a,0xb87c1b0d068341a,0xf85c00000b87c2e,0x6c341a0dc680000,0x6c361b00000361b,0x6c361b0d86c361b,0x6c361b0d068341a,0x424361a8186c361a,0x2221b0d868361a,0x6c36000d86c3400,0x36000f06c0115,0x6c00000009c001b,0x2e180ba3630,0xb45b1d00000611c,0x743a34168745a34,0x7434010d4783001,0x104824e0e876241a,0x4011f0c004381c,0xd46a4d240683a00,0x60361a0d868301a,0x74301d0ec6c5c1b,0x74301d900b83a1d,0x5a18000024218,0x40000278a45a2d,0x68001a000024400,0x1c209049c00,0x918000000,0x68001a000003400,0x5c1b0006c0000,0x1d000c40000,24]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_1 : List (List Nat) := [[w23,w103,w143,w150,w179,w209,w234],[w103,w143,w150,w179,w209,w234,w239],[w13,w103,w143,w150,w179,w209,w234],[w103,w119,w150,w179,w200,w209,w221],[w95,w119,w143,w150,w179,w209,w221],[w103,w119,w138,w150,w179,w209,w221],[w1,w103,w119,w150,w179,w209,w220,w221],[w1,w21,w103,w119,w150,w179,w209,w221],[w40,w119,w150,w179,w194,w209,w221],[w40,w119,w150,w194,w209,w221],[w40,w103,w119,w150,w179,w182,w209,w221],[w103,w112,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_1 : LevelN true n108_T 7 n108_d7_1 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x68342d0d0bc022d,0x8200218048201,0x341b0d868021a,0x11c5c1d0c0603a00,0x4105a29168a45a2d,0xc49c4e18c4c630a,0x10c381c8b1046241,0x5c2e904705c4d,0x74521d00074002e,0x2480000800001d,0x3c000d0003400,0x324a,0x3400000000125,0x6c00000d0003400,0x746400000b83600,0xe8000000,0x4301a0d0683a01,0x60001a000740326,0x60341b0d86a4e01,0x743a00000b83032,0x42c3a1d190743a1d,0x743c1d0ec503a1d,0x120321d8c8643a4a,0x3a1d0c476341d,0x1006011b80c001d,0x40601018280603,0xb62e4d168000603,0x2010080180c042d,0x140605018140603,0x402030300c0003,0x40216168040201,0x4785201008047201,0x404010b0040201,0x140216008580603,0x47038268042c01,0x40601020040201,0x580201008b40201,0x47c66010000c0001,0x40401058040201,0x216008000603,0x347038000040c00,0xc0005078340608,0x14404230094e5003,0x3c100d018002803,0xb4022d021500205,0xb45a5316810022d,0x45a010214c5a04,0xb4042d16804022d,0x16002010395cac02,0xb4522d2c8b40e2d,0x80216020045a58,0x10022d020040401,0x100204008100253,0x40e01020100253,0x1c022d008b40202,0x1c020703804b001,0x1c0456010b40407,0x8ac02039600457,0xb4b22d038b4b056,0xc0e58039605a29,0x705a0c0180c0064,0x6834190e0643419,0x70341c0e074341a,0x683a190e0643419,0x64381b0c870341d,0x70321c0c0703819,0x7032190e064321c,0x70361c0e0683019,0x4a434190e0643619,0x70321c0f06c341b,0x705c1c17070301c,0x30190e064321c]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_2 : List (List Nat) := [[w103,w114,w150,w179,w209,w234],[w56,w103,w149,w179,w209,w234],[w103,w122,w150,w179,w209,w221,w234],[w103,w122,w150,w179,w209,w234],[w51,w103,w119,w150,w179,w209,w221],[w4,w15,w47,w119,w150,w179,w209,w221],[w4,w15,w119,w150,w179,w209,w234],[w15,w103,w150,w175,w179,w209,w234],[w15,w20,w103,w119,w150,w209,w221],[w15,w47,w103,w150,w179,w209,w221,w234],[w15,w47,w103,w150,w179,w209,w234],[w15,w34,w103,w119,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_2 : LevelN true n108_T 7 n108_d7_2 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x68341a148683429,0x68521a14868341a,0x6834290d074341d,0x6c361b0d0683429,0xa05028338b8341b,0x643a18338643a67,0x6c341b0d068341a,0x6cd01a0d868361a,0x7430180e84c361a,0x74521d140a4522e,0x68341a0d0683418,0x685c1a0d068341a,0x68341a0d068341a,0x68341a340683529,0x68341a0d068341a,0x68341a0d068341a,0x68341a0d068341a,0xf8cc661f06c341a,0xf8523e170a4522e,0x206000680066,0x649a000d8000001,0,0x302000000e,0xb40000000000c06,0x3018000006,0x200000000c06,0x4d8010d004001a,0x1b0026c008b4026c,0x4520000004d801,0x2000d8043600,0x32010008c021a,0x10000640001,0xb8aa2d168b81c00,0x2e171545c55,0xb85a2e168ba5455,0x2592b16800002e,0x200050006400,0xc00020002c0000,0xa00078009a03,0x3000000e00,0xb40000130000001,0x4200100cb40000,0x40201080040200,0x40229009380201,0x44601008040201,0x4e029008040254,0xa49a0196804024d,0x6c341b270a45229,0x6c481a1706c361b,0x90362e0006c001b,0x1cc0e723901c341a,0x689c1a0d0b80000,0x13802019706c361a,0x104361b170b8361b,0x134201c0e4bc821b,0xc060a0180e604e,0xc1003018001603,0x2806030300c0a03,0x1345a2d0180c0603,0x145a2d979345a4d,0x1800480f0003008,0x25a1d268700006,0x64001c0e060381c,0x703c1e0e0703a1c,0x70381c0e07c481c,0x6a620000070381c,0x4024120870361c,0x74381d0e070201c,0x80381c104d26732,0x2c160b1602c520b,0x1d800003b02c1a0b,0xec0f079d8160b,0x2c160b058000c06,0x2c160b05834520b,0x1dc5229]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_3 : List (List Nat) := [[w15,w23,w103,w119,w150,w209,w221],[w103,w119,w150,w179,w190,w209,w234],[w1,w15,w119,w150,w179,w209,w234],[w15,w103,w119,w149,w179,w209,w234],[w15,w34,w103,w119,w179,w209,w234],[w15,w23,w103,w119,w150,w209,w234],[w15,w103,w119,w150,w179,w207,w209,w234],[w15,w103,w119,w120,w150,w179,w209,w221],[w15,w103,w119,w151,w179,w209,w221],[w103,w136,w150,w179,w209,w221,w234],[w103,w136,w150,w179,w209,w234],[w103,w119,w150,w179,w201,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_3 : LevelN true n108_T 7 n108_d7_3 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0xa40603018280603,0x1406030180c0003,0x280603018180603,0x1345a2d0180c0603,0xa45c79148b45a4d,0x805201148000229,0x1e45c29008a4021a,0x4000714804f22e,0xa4f3313c8385200,0xa4361a0d890521a,0xb4002d270a45213,0x43272390645a2d,0x40201100040201,0x40201008042001,0x40201008a4024e,0x402012a0044601,0x4c802013d0065c29,0xa45229148a45201,0xa4002e000a4f629,0xa66a2e14868487b,0x1f4f61a0d0903429,0x685200000a4f629,0xa4527e0d0a45c7e,0x1f85c29149f8341a,0x154527e999f88442,0x4d8aa290d8a45229,0x1d89c4e0986c5229,0x1dcec29004a80029,0xa4ec72391d8361b,0x6c36293b8a40000,0x6c53033b86c5255,0x20052292706c364e,0xa452293bcd0ee77,0xa45a2d0008c5a2d,0xb45a2d004ac002d,0xb45a00000b45a81,0xa45a41208b45a1a,0xa4522d16c105a29,0xa49a2d0e0b45b30,0xb802820f01e5829,0x4461d148643201,0x1c0600018703801,0x141605008a49021,0x2c16050281c0c06,0x140a051602c0a05,0x380c06028140a05,0x2c0a0b02814520b,0x18001a0021c5229,0x3600000040001,0x324d,0x800000380000,0x30180000,0x180c00000180c00,0xa00,0x43401000680001,0x74021d00874021d,0x10c8043a01,0x36010d800021d,0x4000700cdc0001,0x1c0019000040019,0x2203c32070000000,0x4e110190381c321e,0x1c0e199c8780000,0x1c333a000006419,0x1006019d81c0000,0x600018280603,0x800009b8000003,0xc0a03018200603,0x600018000605]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_4 : List (List Nat) := [[w103,w119,w167,w179,w194,w209,w221],[w103,w119,w167,w194,w209,w221],[w67,w103,w119,w167,w209,w221],[w64,w103,w119,w179,w194,w209,w221],[w64,w103,w119,w194,w209,w221],[w64,w67,w103,w119,w209,w221],[w119,w150,w179,w194,w209,w221,w232],[w4,w119,w150,w179,w194,w209,w221],[w103,w119,w150,w194,w198,w209,w221],[w46,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w194,w209,w221,w234],[w103,w119,w150,w179,w194,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_4 : LevelN true n108_T 7 n108_d7_4 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x100205028040816,0x40a04028042c05,0x40816028100a04,0x1c02050081c0205,0x87002028080e07,0x402051c02c0405,0x380a0e028140a05,0x141c05028140a05,0x100216008040a0e,0x100202008080201,0x1008010b0100205,0x42c04008100a01,0x404011c0040804,0x1402090081c0205,0x80e070081c0e01,0x87009010e00405,0x1470021c0081205,0x141c05070140a05,0x100a01048141205,0x140401038140201,0x340a0502814048a,0x40201008141a05,0x40801010040401,0x2280204008100205,0x40a01048040401,0x240407038040e07,0x151402450080a02,0x200408010240a09,0x581008040081002,0x200801040200204,0x100208020200216,0x1c0208008102c08,0x40e07038041001,0x201c08028200a01,0x38100504014100e,0x40402008201c08,0x81002008080e01,0x240a02108240408,0x580201108084202,0x41004008040801,0x40a01020042c04,0x200204020042c04,0x40a01048040e01,0x200a07038040e07,0x14100e040381005,0x840405010240a09,0x80e01008080401,0x240a02108240401,0x100a01108084202,0x140a01038140201,0x40a0e028380a05,0x140204008040201,0x41201020040801,0x1c0e010381c0205,0x1349a8b048141205,0x1346e530b134a653,0x2309a4d1c0e0704d,0x1349a4d269342c4d,0x1342c37269342c4d,0x1202c4d000009a8c,0x40833021349a4d,0x134664d020049a4d,0x134024d02134084d,0x89a0226cf0e201,0x1351e01008391c8d,0x23c9a4d269349a0e,0xc062d16800004d,0x5806370180c0601,0xb40603018049a4d,0x85a2d9e9345a03,0xc0608040200603,0xc0a030180c0604,0x64d019340605,0xb4000301804002d,0xc0803000000400,0x5a00168000200,0xc0003000000000,0x4f0a629298cc0000,0x1349a00269340816,0xb05a29168384208,0xc2d0000c5203,0x74280501800073e,0xb45a01168b60a2d,0x605a01298b43a01,0x7a7e5316868022d,0x104033d208b4022d,0x66e41000045a07,0x1345a1c168000e41,0xb45a1a0f0b45a20,0x40341a001cae1b,0xa45a201681c5a19,0x2842d038b4322d,0x1001c5a00]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_5 : List (List Nat) := [[w50,w103,w119,w150,w179,w194,w209],[w30,w103,w119,w150,w179,w194,w221],[w103,w119,w150,w194,w209,w221,w235],[w119,w150,w194,w209,w221,w232],[w4,w119,w150,w194,w209,w221],[w103,w119,w150,w194,w201,w209,w221],[w46,w103,w119,w150,w194,w209,w221],[w103,w119,w150,w194,w209,w221,w234],[w103,w119,w150,w194,w209,w234],[w50,w103,w119,w150,w194,w209],[w103,w119,w150,w194,w214,w221],[w30,w103,w119,w150,w194,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_5 : LevelN true n108_T 7 n108_d7_5 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0xb45a4d169349a4d,0xb45a4d000b4004d,0x14c5a93008b45a01,0xb52801168605a01,0x40001168045a01,0xb52896168b52a00,0x26002010395d2e2d,0xb40e2d4c0b40e2d,0x200a08040141005,0x810080101c7005,0x93408010e01037,0x1c1008038387008,0x200408040080e07,0x20040a040087008,0xb4109a042680402,0xc024d2680c062d,0xb45a16018dc0603,0x810081680c0601,0x8406080180d3203,0x1006030180c0003,0xc06050180c0603,0xdc064d0a00c0a03,0x14c9a4d458dc7038,0x14c1c4d460582c8c,0xdc2c370b0389a8b,0x230704d268dca616,0xe09a38460dc7038,0x2306e371b8dc9a37,0x1349a4d269342c4d,0x1349a161b9342a16,0x591837461351816,0x46601008100804,0x40401010040204,0x100233020049a04,0x2340216020100801,0x68601268040401,0x6880e00a3c0254,0x91a02268081c4d,0x234040e478091c8d,0x1349a0e26a3c9a02,0x1351e0e269349a4d,0x1006010180c5a2d,0x1349a16018dc0603,0xb4062d0180c0601,0xc0602168b68a4d,0xc0a03018201008,0xb4064d019340605,0x42c37168b40801,0x40438168080603,0xb49a2d038b40a01,0x14c5a2d168b45a29,0xb45a030080c0343,0x740e33038740e57,0x4a60e0e804a629,0x58523700876880e,0x1340e1e1b8105201,0x1c024d00864324d,0x380e57269341c4d,0xe1322901078521e,0xa45a0e108a47002,0x1c32031480e8c2d,0x140e09038140e19,0x40201008505207,0x74020700c180e1d,0xb4f0010e8043a01,0x64021d0094c3a01,0x43b470094c3a01,0xb40207038043c07,0x1c32011681c0345,0x2641c07038643201,0x1cae070c8785a2d,0x78521ea42640e19,0xb6942d038b43349,0x1c3207038645a29,0x38024d0724c034b,0x389a962681c1c07,0x1340e4d268b45a4d,0x40e01038040298,0xb50601498052601,0x26002930094d2601,0x45a01038040e01,0xb52a980081c022d,0x2600e5703a612c2d,0xdc042d038b53007,0xe004021b95c0438,0x810a3010e00402,0x86e021b8087037,0xe00437470087037,0x2010072b8087038,0x15c0e381c0e07057,0xe010022b8380e57,0x81209048213202,0x2070381c008700e,0xe0108e040381038,0x80a09010e07038,0xe01209048141205,0x141205028201005,0xdc0e021c0dc0409,0x214802010080402,0x87037010e06e02,0x1c04381c0086e0e,0x1c0e070381c1008,0x2004084c8080e07,0x201c38010e00438,0x100e]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_6 : List (List Nat) := [[w103,w119,w150,w194,w209,w221,w236],[w6,w103,w119,w150,w194,w209,w221],[w4,w90,w119,w150,w179,w198,w209,w221],[w4,w90,w119,w150,w179,w209,w234],[w90,w103,w150,w179,w198,w209,w221,w234],[w90,w103,w150,w179,w198,w209,w234],[w73,w103,w119,w150,w179,w209,w221],[w73,w103,w119,w150,w179,w209,w234],[w1,w90,w119,w150,w179,w209,w234],[w90,w103,w119,w149,w179,w209,w234],[w34,w90,w103,w119,w179,w209,w234],[w23,w90,w103,w119,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_6 : LevelN true n108_T 7 n108_d7_6 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x49a4d0180c5a2d,0x5806370180c0803,0x205a03018045a2d,0x2006034c80c0408,0xc06032680c4203,0x1406030480c0a03,0x10024d019342803,0x13402010b0dc9a4d,0x1340438268080229,0xc0605529340a4d,0xa49a4d269345233,0x1340603268391c4d,0x4034c268400200,0x42001008000218,0x40254008400201,0x40201008043a01,0x40201a24f00201,0x26e9a29008040254,0x38029c008069801,0x4c5254148a4a8a6,0x180028000809aab,0x38394c060740006,0x70264e0e108301c,0x4f4821c0e2a4841c,0x104381c100703841,0x7038280e0708337,0x70381ca7000001c,0x7038ac0e870341c,0x70b41b0e53c181c,0x70382000806a350,0xa402200e0701c1c,0x204008a41400,0xa4160a010a40200,0x34060306808160b,0x180e000281c0005,0x40e07000040207,0x1c3219a6838020e,0x680029008643207,0xe01038600229,0x90342900838000e,0xb49c1a0986c521b,0x43207000649c2d,0x43a078381c3a01,0x5380e1ea90a40229,0xa4520e038643207,0x40218008043219,0x800201008400201,0x43a0100804a801,0x68f3f008040201,0xa40201009500201,0x1400201a78053b52,0x15052292a298b201,0x4e0007b3d8a4f629,0x2a0f61a121ecf600,0x1ecf6240d1ecf753,0x695e2e3d9ee9140,0x1ec342900000f61a,0x1f852293f068f708,0x2a052290d1ecf61a,0x280f649249eea07b,0x6c527b3b078f6a8,0x1d826760dd50ec1e,0x78361b0d86c3c1e,0x4e400763b1c8ec7b,0x504ec763b9d8ec00,0x6c3680271d8ed49,0x424ec1b148000076,0x1d8ec1b3b8a43676,0x1108876a88a4521b,0xb6aa01149d94276,0xb6741c008043a01,0x70530a100b562b0]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_7 : List (List Nat) := [[w13,w90,w103,w119,w150,w179,w234],[w53,w90,w103,w119,w150,w179,w209,w221],[w103,w121,w150,w179,w209,w221,w234],[w103,w121,w150,w179,w209,w234],[w103,w119,w150,w179,w209,w210,w234],[w10,w103,w119,w149,w179,w209,w234],[w10,w34,w103,w119,w179,w209,w234],[w10,w103,w119,w150,w179,w207,w234],[w95,w119,w150,w179,w209,w221,w232],[w103,w119,w150,w179,w209,w215,w221],[w103,w119,w150,w179,w209,w218,w221],[w4,w103,w150,w179,w198,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_7 : LevelN true n108_T 7 n108_d7_7 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0xa434230d0600e18,0x1c32190d86c3218,0x1c0e009d8000e72,0xe07a58800e07,0xa43a078581c3a00,0x1c40070f0a452b2,0x5a00148a41c07,0xb556b5008280201,0x3a1d0d00052b3,0x6c0000008000206,0x649a00,0x1000000e8000000,0x6030000000,0x180000030180000,0x1d000000006,0x6802000d0000200,0x43a010e8043a01,0x743a010e874021d,0x6c00010e8000001,0x43a00008003601,0x2000c8040018,0x740000000600019,0x743a1d391f4e47d,0x55ce40000558fa1d,0x200e8743a1d,0x603a00000743a20,0x43401000043a1d,0x743a18101c8e401,0x740001000743a01,0x6c341b0d0a5261d,0x645a4e168745229,0x4021d0e868001d,0x2ac001f1ecf67b,0x68527d0d090f63e,0xa4341a170a56e29,0x68f61a0d0a40000,0xf8ccb7391f4f61a,0x1c8e47d3e8a5703e,0x1d836723906c5229,0xc00157000c0ec76,0x6c9c725c938ee76,0x6c362900000e41b,0x1d8361b149c8361b,0xc060755c9d8361b,0x743219390a452ba,0x74521d0e8003a00,0x2ec341d0e800001d,0x24c3219038800e1e,0x1c83a291486c360e,0x2300804268589a04,0x4a629269340000,0x5804381c14c0216,0x14061601a693402,0x1346e01008580a16,0x1090010b0586e4d,0x49a4d26800060a,0xe07053298000200,0x289016058081602,0x580c160280c0c03,0x46e03018040c00,0x4060a0180c0803,0x20102d168000603,0xc1003018280602,0xc060301814060b,0xc060901814064d,0x606018000605,0x1040c42031380c00,0x1042041030189c41,0x700c18030400c06,0x189a4d03000002d,0x6c0c0603032981a,0x740c06008040c06,0x180c06]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_8 : List (List Nat) := [[w4,w103,w119,w150,w179,w186,w209,w221],[w4,w47,w103,w150,w179,w209,w234],[w4,w103,w119,w150,w179,w209,w220,w234],[w4,w21,w103,w119,w150,w179,w209,w234],[w97,w103,w150,w175,w179,w209,w234],[w1,w103,w150,w175,w179,w209,w234],[w20,w103,w150,w179,w209,w234],[w103,w150,w172,w179,w209,w234],[w103,w150,w175,w179,w209,w234,w237],[w23,w103,w150,w175,w179,w209,w234],[w103,w150,w159,w179,w209,w234],[w97,w103,w150,w179,w198,w209,w221,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_8 : LevelN true n108_T 7 n108_d7_8 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x1342003018058403,0x600c060002c0558,0x1800000c8000c06,0x3040c1c030900c1e,0x60e0183a06,0x1ab0060d8183406,0x2725a1d030180201,0x180c06030180c9c,0x45a01198b45a33,0x1802230094c5a10,0x3105a0108004a212,0xc012a0045a2d,0x6c361a0d86c3400,0x138341a0d0003600,0x1ce47203938e759,0x1a0d068341a,0x1a0361b64804021a,0x40361dad06c3668,0x6c36000006c001b,0x120680000,0x56c002400000001b,0xe00390009c00,0x6c46000d0000000,0x34000006d3b2e,0xb81b0db280001,0xed700000,0x1049c1a208683641,0x10836410606c9c42,0x7032410d86c824e,0x1049c24208643841,0x138841b0d9089c4e,0x6c381b97904824e,0x108375c0dd683872,0x13836422086c824e,0x1083824211383642,0x104384e0d9083624,0x574824e209383872,0x1c838720e1049c4e,0x68321c0d86c361b,0x6c381c0e8643819,0x74361d0e064321c,0x6418190d864381b,0x703824270643819,0x64321b0c8703c1b,0x7836240f0643819,0x6438720e0703c1b,0x64321c0c864381c,0x70381c0e1c8321c,0x70321c0e138384e,0x680000af13c0019,0x1984e27138002d,0x6c0000120003400,0x5748200208003600,0x90000000000001c,0x9c1b000000000,0x7001380000,0x57c341a398000072,0x69621b0d86c9c1a,0x8200121388224,0x1c8e407000009c1b,0x4c09c31271389c07,0x2c59a4e271385a2d,0x134861c0e104824e,0x6c004e001389cce,0x6434190e06c361b,0x70361c0e074321c,0x6c3a1b0e8703219,0x138321c0c86c321c,0x6436190e06c381c,0x6c3c1b0f878321c,0x70321c39070381e,0x7032190e064321c,0x138381c0e070e419,0x7032190e0709c1c,0xb40c0068800e419,0x2010b00180c00]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_9 : List (List Nat) := [[w34,w103,w179,w198,w209,w221,w234],[w23,w103,w150,w198,w209,w221,w234],[w7,w103,w150,w179,w198,w209,w234],[w103,w150,w179,w198,w207,w209,w221,w234],[w97,w103,w150,w179,w198,w209,w234],[w1,w103,w150,w179,w198,w209,w234],[w103,w149,w179,w198,w209,w234],[w34,w103,w179,w198,w209,w234],[w23,w103,w150,w198,w209,w234],[w14,w103,w150,w179,w209,w234],[w103,w150,w179,w198,w207,w209,w234],[w2,w103,w150,w179,w198,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_9 : LevelN true n108_T 7 n108_d7_9 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x4c000603000001b,0xc060006c0000,0x180c000019c0160,0x3c00000001a00,0x3480000000000000,0x180000000340000,0x1040000000000006,0x180000268008206,0x6030000006,0x41001040000,0x180000000180c00,0x4c9c06035840cac,0x1048206549080c06,0x188248208180c1c,0x180000168000006,0x700c060f0183a06,0x180c060e0180c06,0x383800000640c06,0xc06000b40c00,0x1049c42271388400,0x105a041b134c9c41,0x7030180e0b85c2e,0xd50d06958ac,0x40364b186c36d5,0x20100e876cad6,0x1327000000c,0x106cc41000015242,0x408200000809c00,0x3000080000041,0x68007a06000001c,0xd500000194f,0x800001b,0xb8fc4200000001d,0x15a7e211085c42,0x2dcfd500d1f8001a,0x108847e00002c67e,0x10800a9001088442,0x4c26a9212dc84ad,0xb8842e120908413,0x59c8400002bc5c42,0x2d0005b8015aad,0x2d2d700000004b,0x138264e3b9396e00,0x1b271389c4e,0x4c264e09938261b,0x2b89c803b9395e13,0x1dea21b3b8003600,0x1dcee0000590eeb9,0x139724e5c938ee77,0x795d6a400000080,0x4e000f0017200,0x2e40000b5b480000,0x1048441b6105b041,0x3082412081c8242,0x8040200e1043841,0x1048228212c1b042,0x2ca1c1036038d8,0x108844120909b000,0x1672107084b0,0x821c20872d4b0,0x3841100008225,0x64821a0c9044000,0x10832410d9088219,0x10432190e0603241,0x748410001040019,0x703a4120874841d,0x7400000e8703219,0x1083242211048242,0x783c00005a0841c,0x822020870821c,0x803200000643841,0x70396d560703a1c,0x70844e210783820,0x70821c0e072d769,0x70381c100703841,0x70321c208708219,0x380e0c8700000,0x7000000e0603800,0x1380000b70015800,0xa9210000013,0x401c00106de41,0x800000209208200,0x3a00000003800,0xe000001e,0x70000000000001c,0]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_10 : List (List Nat) := [[w96,w103,w119,w150,w179,w198,w209,w221],[w103,w155,w179,w209,w234],[w103,w150,w179,w185,w209,w234],[w103,w150,w179,w187,w209,w234],[w16,w103,w149,w179,w209,w234],[w103,w174,w179,w209,w234],[w55,w103,w150,w179,w209,w234],[w103,w118,w149,w179,w209,w234],[w103,w119,w149,w179,w209,w213,w234],[w103,w119,w148,w179,w209,w223],[w103,w150,w179,w186,w209,w221,w234],[w103,w150,w179,w186,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_10 : LevelN true n108_T 7 n108_d7_10 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x6c37610b00c0601,0x1c360c0d938361b,0x6c181b0606ce41b,0x7836070d938364e,0x4c36240ddc0481b,0x139964e03938e407,0x743a72039c80ecb,0x703a1c0e0743a1d,0x6438190e0643419,0x743a1d0e0743219,0x64381e0e0703c1d,0x64321c0c870321b,0x783c1e0f5c43c1c,0x70321c0e060381c,0x7040190e070301c,0x6438190c8703820,0x64321c0c0643819,0x90180c12060321c,0x68ce0c06030180c,0x1c3018038681867,0x9026240619cce0c,0x4cce1b33aac4813,0x1c48180384c261b,0x36426133399d5624,0x600e0e6d19c2067,0x2acceab33b6c0e18,0x640e18338640eab,0x600e670381c0e07,0x108481a210684842,0x1084842b80904842,0x1ec4842578908424,0x109562433dc4f642,0x1f884423f1084824,0x19cce7e3d998cc7b,0x90844221108847e,0x108f67712090f642,0x1ec8467210b88466,0x6c361b0d998f667,0x7436190d830364e,0x6c9c1b0606c1819,0x90321e0d864364e,0x1c832130d8903772,0x64504e14138324e,0x74341d061c83272,0x78361e24090ce1a,0xa0ce483384c3613,0x60ce190c99c9048,0x7448190c8643219,0x643a0c0e8303a1e,0x74ce1d060643a1d,0x783c190f0903c24,0x4c3c670f1204819,0x19ccedb0c8603019,0x603219338643228,0x9034491f0687c49,0xf8fc3e3f0f8483e,0x19c7c7e248f87c49,0x126e42412090923e,0x1255a24248904824,0x90ce1f121244824,0x909224120904848,0x1f4921e0f0789224,0x1255a6733adc927d,0xf67b001f49267,0xf6003d8003400,0x3e0000000007b,0xe47b000003400,0x7b3d800007b,0x18f600000000000,0xa44829120a4f606,0x1ec1e0f3d9f8527e,0x900c7b148180c29,0x18f6063d818487b,0x18c2063d818487b,0x904824030184806,0x3cf60f079ec4824,0x120f60f079ec1e0f,0x3c0c063d9200c06,0x5603a4d0d1343a4d,0x134364d26935b84d,0x5cdba4d210788413,0x104004d268640000,0x649a2007000824d,0x1049a41070009a4d,0x134380e0e135b400,0x783a42168b4300e,0x743a410e9044042,0x70341d208688218,0x76ea1dba0703a1d,0x10884dd209044042,0x6036422086c8218,0x5d8841c210788413,0x643241bb878841e,0x8032410e104321c,0x643978208808220,0x10556180c9043841,0x7031790e0608218,0x3018]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_11 : List (List Nat) := [[w103,w119,w150,w179,w181,w209,w221],[w103,w119,w150,w181,w209,w221],[w47,w103,w119,w149,w179,w209,w234],[w47,w97,w103,w150,w179,w209,w221,w234],[w34,w47,w103,w179,w209,w221,w234],[w47,w103,w150,w179,w209,w234,w235],[w23,w47,w103,w150,w179,w209,w221,w234],[w13,w47,w103,w150,w179,w221,w234],[w47,w97,w103,w150,w179,w209,w234],[w1,w47,w103,w150,w179,w209,w234],[w47,w103,w149,w179,w209,w234],[w34,w47,w103,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_11 : LevelN true n108_T 7 n108_d7_11 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0xc06010b00c0616,0xc02000180c5a0a,0xc0608168b40003,0xc06080180c0408,0x180600018140605,0xc00030280c0a03,0x205a00000b40606,0x5806030b0202c16,0x180c00028241205,0xc5a00168005a00,0x2d000b40003,0xc1007000000e00,0xa08048201003,0xc0a03028000c06,0x180c00018180600,0x29000680000,0xcc000d0004800,0x1ec0066,0x1ec007b1f000007b,0x12400003d800f600,0x7800003d8000024,0x403a000c0000000,0xc06000180c00,0x3c0003018001b,0x3c00005cc001b,0x3c00,0x180c00078000000,0x180000030180000,0x1e000000006,0x104820627019c000,0x640c00030185a2d,0x180d7a030180006,0x183e06120180c1d,0xc060f0183c06,0x700c060e0180c00,0x9a00000180006,0x189a1c268000c06,0x1800180c000ce06,0x18000640006,0x180000000000000,0x6030000006,0x30180000,0x643a000c5ec3a00,0x76e81b0d868341d,0x900000080740201,0x80381c100903c1e,0x743a1d0e0743a1c,0x5f83b7dbe0740000,0xc0000000,0x783c00000740019,0x38000f8900000,0x180e8000020,0x6c001a00000321c,0x100002ea00,0x74000028142641d,0xf80000000000000,0x7ccc001f068001a,0x2ec66000903e00,0x35c002412124cd68,0x7c7c24258000000,0xf8923e998f96e3e,0x907c00005f0923e,0x124487d24adc481f,0x124fa7d248783c1e,0x30049bf80000b7,0x783c1b00604fa00,0x783c3018078001b,0x1103c1e220783c1e,0x36300007c3c1e,0x7801770f000601b,0x3c000f078881e,0xc268305c89c0000,0x17d220c06044,0x172440f0788830,0x7800000f1130400,0x183]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_12 : List (List Nat) := [[w47,w103,w150,w179,w209,w234,w237],[w23,w47,w103,w150,w179,w209,w234],[w47,w103,w150,w179,w207,w234],[w13,w47,w103,w150,w179,w234],[w47,w99,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w195,w209,w221,w234],[w34,w97,w103,w119,w179,w209,w221],[w23,w97,w103,w119,w150,w179,w209,w221],[w97,w103,w119,w150,w179,w207,w209,w221],[w13,w97,w103,w119,w150,w179,w209,w221],[w97,w103,w119,w150,w179,w209,w220,w221],[w21,w97,w103,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_12 : LevelN true n108_T 7 n108_d7_12 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x824100138004f,0x320000000002d,0x1840c0000000,0x3e0012000001d,0x1c0f0003c00,0x3800000003800,0x30000e0000019,0x70821c0c8008200,0x730a1c0e8700018,0x70380000090381e,0x138383110070381c,0xb43841bc104381c,0x60afe1c10080382d,0x70001c00070381c,0x640019000640020,0x6401790e0003200,0x6438000c870001c,0x743200000640000,0x74381c0e8743a1d,0x1d0e064321c,0x64381e0e0703c1d,0x780000c00783819,0x401c0e070381e,0x6030180c8643800,0x60301d0c074e418,0x1c83072390783c72,0x3a000c8643218,0x60001e00078001d,0xc0800018,0x74401d0f074fa00,0x1f43a00005f83a20,0x1813e878fa1e,0x400000083061e,0x39cc0e6bd0040018,0x618104d268000860,0x8c00061680006d6,0xa416770580c0003,0x2c0000690a45277,0x34161b003480029,0x1d81e0f3b0345386,0x36063b8185200,0x180c1b0d800001b,0x3485277149dec01b,0x402230080c4603,0x60021d16880064d,0x4461d028600a01,0x446010501c0201,0x1340e07078380210,0xb70e03018041a03,0xc2803748084601,0xb49a01]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_13 : List (List Nat) := [[w34,w103,w119,w179,w209,w220,w221,w234],[w21,w34,w103,w119,w179,w209,w221,w234],[w23,w34,w103,w119,w179,w209,w221],[w95,w119,w150,w179,w209,w221,w234],[w49,w103,w150,w179,w209,w221,w234],[w23,w103,w119,w150,w209,w220,w221,w234],[w23,w103,w119,w150,w209,w220,w221],[w103,w119,w150,w179,w207,w220,w221,w234],[w103,w119,w150,w179,w207,w220,w221],[w103,w119,w150,w179,w209,w216,w221,w234],[w103,w119,w150,w179,w209,w216,w221],[w99,w103,w119,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_13 : LevelN true n108_T 7 n108_d7_13 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0xce77148231013,0x18000f10e241ac5,0x781e00006280006,0xec00030180000,0x2c1e76508217200,0xa4160b1482c48b0,0x1d800003b0000076,0x1dc0cb0001d81e0f,0x2c160b0580009c06,0x2c00000131145229,0x189c062720312b0,0x45201148a45229,0x1c8e429008a40229,0x49a01753a89a4d,0x3ac304d269209a18,0x1845202390a4e47d,0xb4900f14a68049a,0x268061414a685a29,0x1c9d8727662c5203,0xa41e0507e305205,0x36000d004020f,0x3800000c800004d,0x600000000000,0x6030001e00,0xb40000000000c06,0x3018000006,0x1e00000000c06,0x1340029068000000,0xc0c2d408171208,0x1406030180c6e00,0xc06090180c0603,0xc060301e2c0629,0xc1008168b40600,0x1806030180c0a03,0x144021240380029,0x580a00000180c0f,0x502e300a16,0x140a05028e00e07,0x140a05028140a05,0x1200007030180a05,0x40c00c51202624,0x1341401050040600,0x60300001800024d,0x6341602058289002,0xb45a030000c1a0b,0xe472068001a05,0x4062d0081c0c18,0x40123000040201,0x434010d8040e01,0x64027200868002d,0xb40201148000001,0x55601771800201,0xa4522914806f401,41]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_14 : List (List Nat) := [[w53,w103,w150,w179,w209,w234],[w23,w88,w103,w119,w150,w179,w209,w221],[w101,w103,w119,w150,w179,w209,w234],[w54,w103,w150,w179,w209,w234],[w96,w103,w119,w150,w179,w209,w234],[w103,w120,w150,w179,w209,w234],[w103,w119,w150,w179,w182,w209,w234],[w103,w119,w150,w179,w209,w219,w221,w234],[w103,w119,w150,w179,w209,w219,w221],[w91,w119,w150,w179,w209,w221,w234],[w97,w103,w140,w150,w179,w209,w234],[w97,w103,w119,w150,w179,w195,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_14 : LevelN true n108_T 7 n108_d7_14 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x5a1a000685a00,0xb4002d0d800362d,0xb43200168380010,0xe000645a00,0xa4c029300a40e00,0x1805260149805a2d,0xb45adb148000029,0x984cb56dad556b5,0x36c5adb132d40000,0x985a00000984c2d,0xc060a130000026,0x402010180c5201,0x1c0201004940001,0x45a010d0043601,0x219001c8024e,0x40210008045200,0x1c80206009c8c401,0x38021d008044001,0x681c00148385229,0x3672000383400,0x380018070001c1b,0x640e0039064000e,0xa40e00000001c00,0x1885262149f4e472,0x29039c8e407,0x1c80e723e9c8fa29,0x1c80000131f40e72,0x4c07391c80e26,0x1c800000701c4c00,0x740001008040218,0x436010e8040200,0x68001d008b4021a,0x43a00000043201,0x6c2010f0640201,0x745229070043201,0x683a000d0000e29,0xa43a290e8783a29,0x52190e874321d,0x6c0e1b0001c3a00,0xe07240000e00,0x3200038003219,0x78900e000000007,0x1203207038643c48,0x1c32260f0000048,0x644c00000983207,0xb43a48038000007,0x783401168043a2d,0x40e41169045a2d,0xb40041009208200,0x6c5a2d0d1345a1c,0x985a19168b44c48,0xf200038b4322d,0x13400072401c5a00,0x620108202624,0xc00030c0000c2d,0x41403018042c03,0xc042d168000603,0x1416030400c060a,0x1406030280c0603,0xa45229018180600,0xa40229008a40229,0x1643020391c85201,0x120b218009640259,0x8e429391f4b259,0x3c520f0103cc229,0xa45214240a45248,0x3ca8722a1c8a820,0x40000008041e54,0x434010d8043401,0x740248008b8038e,0x4600008683401,0x43601000000201,0xa434010e8040362,0x138020116e39ce29,0x6c50d]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_15 : List (List Nat) := [[w103,w119,w150,w179,w195,w209,w234],[w97,w103,w119,w150,w179,w209,w211,w234],[w70,w97,w103,w119,w150,w179,w209,w234],[w97,w103,w119,w149,w179,w209,w234],[w34,w97,w103,w119,w179,w209,w234],[w97,w103,w119,w150,w179,w209,w220,w234],[w21,w97,w103,w119,w150,w179,w209,w234],[w23,w97,w103,w119,w150,w179,w209,w234],[w97,w103,w119,w150,w179,w207,w209,w234],[w13,w97,w103,w119,w150,w179,w209,w234],[w103,w119,w150,w179,w180,w209,w234],[w1,w103,w119,w150,w179,w209,w220,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_15 : LevelN true n108_T 7 n108_d7_15 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x4022d16c385a4f,0x565ce600d0005a01,0x340820000904822d,0xb4382d000688201,0x6c5a2d0d0b5ac4d,0x359ac2d00807218f,0x462d390b4322d,0x6402010e9205a00,0x1503a0139644030f,0x1d008043a1d,0x68340025800527b,0x63c521a149f8341a,0x68f6293e9ec5c29,0x1f8340088000341a,0x1f8d01a000003429,0x3a4527ebe1f8fd63,0xa436770de485229,0x52e90d86c5277,0x6c0027000a4ec00,0x1d89c29c8138361b,0x361b0d9d8e472,0x6c00000d86c0111,0xa45277be9dcef64,0xb40220168b49193,0x654022300c4b2801,0x4022d10005d268,0xb446010e8b43a1d,0xb48610008044601,0x743b93b2c4c402d,0x7432180c8043001,0x1c021d0e8040223,0x12002100088c021a,0xc7257e8a01ce41d,0x68022d00804022d,0x8366208005b5b,0x1c8201081040001,0xb4344d168705a00,0xb4000013098362d,0xb4e42d0c800007a,0x1f4e43316800004e,0x5a00039c8402d,0x170000111804a796,81]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_16 : List (List Nat) := [[w1,w21,w103,w119,w150,w179,w209,w234],[w103,w119,w149,w179,w209,w220,w234],[w21,w103,w119,w149,w179,w209,w234],[w23,w103,w119,w149,w179,w209,w234],[w103,w119,w149,w179,w207,w209,w234],[w13,w103,w119,w149,w179,w209,w234],[w34,w103,w119,w179,w209,w220,w234],[w21,w34,w103,w119,w179,w209,w234],[w23,w34,w103,w119,w179,w209,w234],[w34,w103,w119,w179,w207,w209,w234],[w13,w34,w103,w119,w179,w209,w234],[w95,w103,w119,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_16 : LevelN true n108_T 7 n108_d7_16 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x3b43cc4168004000,0xb800012a0043218,0x6b2e7d14a452266,0x108e47d3f1f43429,0x487d3d9f4fa42,0x1f490b8cc1f4007b,0x1f4347d121f4347d,0x1f4f62e391cb327d,0x1f4fb9a5b9ecf67b,0x1ecfa0000670fb9b,0x487b210a4341a,0x1ed6e1a3dda00042,0xf67b3d9f4f61a,0x108f6ed1f0f96e00,0x1ed6ea03d9249242,0x1ecf62e3d9ecec1e,0x1ec84290d06852b7,0x68f6d7001080024,0x1f4f600000682613,0xa45c2e170b8f67d,0x10ace42002b56229,0x2bd622655dfd5a00,0xb8002e57e6960b0,0x68521a3d8f87c00,0x1ecf7693da08527b,0x35c92003d8004849,0x280f780248000049,0x78f6823d868261a,0x1ef367b17674f676,0x7b3e9ec0000,0x1f4347e0d1f4527b,0x96003e9ef3c29,0x68fa7d0d090f67d,0x1ec0000171f56e7d,0x9b24291499a347b,0x7d332dce47d,0x1c8fa7d242e3027d,0xf6003dadcfa72,0x4ce41b271389c4e,0x1f4e59f391c83672,0x680e42949248eb1b,0x1d572773906ce41b,0x1d80077391d83c1e,0x1d89cc55d684e400,0x13b44b93b1d8ec4e,0x1c80000d21cb464e,0x6c36760d9d83c1b,0x88000f1d88829,0x1d8ec76391d8ec1e,0x783c4e3b2e40000,0x2e460303d8789c76,0x1d8eca13b1108876,0x91601b5c9d8ec4e,0x1d960290d86c521b,0xecd2001140077,0x1389c76391c8ec00,0x4704cb0582c09c4e,0x2000026c98a452b0,0x115618258001616a,0x1d8004e0013901a2,0x1d83c760d878361e,0xa43676180c0f61e,0x110ec76b58a4ec1b,0x1103c44001d8001e,0x1d942760f1100000,0x76d19d89da5,0x6cec00001d8e476,0x1dc36723906ce472,0xe476d30a4e41b,0x2e49c1e3b0780027,0x78ec76000009c72,0x1d63a7d391c8e41e,0x1e3aae4e429,0x1d972727a2eb061e,0x4020100800ec00,0x40e01008034e00,0x1c5a0100868021b,0x640272008680201,0x40201148000001,0x1c8021800804031e,0x4022d00804fa01,0x5d80139004a653,0x44001390a40229,0xa5d618148043a01,0x29148a45229]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_17 : List (List Nat) := [[w95,w119,w150,w179,w209,w234],[w49,w103,w150,w179,w209,w234],[w23,w103,w119,w150,w209,w220,w234],[w103,w119,w150,w179,w207,w220,w234],[w103,w119,w150,w179,w209,w216,w234],[w100,w103,w119,w150,w179,w209,w234],[w23,w88,w103,w119,w150,w179,w209,w234],[w88,w103,w119,w150,w179,w209,w234],[w23,w103,w119,w150,w178,w179,w209,w234],[w23,w103,w119,w150,w179,w207,w209,w234],[w11,w103,w119,w150,w179,w209,w234],[w103,w119,w150,w179,w209,w219,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_17 : LevelN true n108_T 7 n108_d7_17 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x4300100ea00201,0x4f02d009f40272,0x5d80139004a653,0x4e472008a40229,0x60022016804fa72,0x61d80176060022d,0x1c85a2d3e9203018,0x1f5d6ec39060e4ec,0xb5d9a0390a4e597,0xb4522d100805a72,0x60e4ec396a9d9a9,0x5a1a000685a00,0xb4002d0d800362d,0xb43200168640018,0xe000645a00,0x80fa72391f43000,0x1ce4720394c5a2d,0xb45a7d298000195,0x660fa07391c80e72,0x1c85a07d09c80000,0x6ac5a0000080402d,0x743072000035807,0x645a2d16904822d,0x37c5a07168b4002d,0xb45ba9168a45b20,0x2d0e0b45ace,0xb5ea81268b7562d,0x2075a2d40e8b342d,0x743a1d000b4002d,0x783029d5060521d,0xe1c0e0703807,0x1c9c0e03eb03000,0x1383207d1e6c3018,0x600fad100643219,0x4312100000e407,0x60407239068021a,0x400070c0043018,0x6b834480c0389000,0x67027af0d8683624,0xb45a2d000b49da4,0xb4e47227000e419,0x48c000100800002d,0x436010d0040200,0x1c8021a008b4021a,0x43400000043201,0x4022d008024400,0x5ac01af0000060,0xa45229148070801,0x3bdde01168043429,0x4036c16800522d,0x40200080000201,0xb4021a0086c0207,0x43201390043400,0x45a01008a40000,0x1e8035f14805b001,0xa4522900e140201,0xb7602d169c8381c,0x705a8116ac5601c,0x643019168605a1c,0x6b4402d0e0705a1c,0x3a00008040201,0x68021b008740201,0x434000e8045a01,0x4021d000000219,0x783a010c804021d,0x38021900806da01,0x43a2d168745229,0x104822d0f068022d,0x4000716804382d,0xb4344d16aac5a00,0x674262d0d8b45a24,0xb4402d168b433a5,0x18038005a19,45]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_18 : List (List Nat) := [[w102,w103,w119,w150,w179,w209,w234],[w98,w103,w119,w150,w179,w209,w234],[w103,w119,w150,w179,w181,w209,w234],[w103,w119,w150,w181,w209,w234],[w91,w103,w119,w150,w179,w209,w234],[w91,w119,w150,w179,w209,w234],[w50,w95,w103,w119,w150,w179,w209],[w50,w95,w119,w150,w179,w209],[w30,w95,w103,w119,w150,w179,w221],[w30,w95,w119,w150,w179,w221],[w103,w119,w139,w150,w179,w209,w221],[w95,w119,w139,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_18 : LevelN true n108_T 7 n108_d7_18 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x24a00008040000,0x68021b008680201,0x4e401270045a01,0x21a000000219,0x4e462008040124,0x40220009c80000,0xa45229148a4021d,0x3a00008040000,0x68021b008680201,0x434010e8045a01,0x21a000000219,0x1900804001d,0x4320100db8021e,0xb43a290e8a4520e,0x45a010e8b45a29,0x5bc8200168b43c1a,0x10400010001c822d,0x705a00039040248,0x683c2d168809a2d,0x261306c5a2d,0x261681c5a19,0x9c2d038b4322d,0x74002d1301c5a00,0x743c1d148745a00,0x743a190e8b45a29,0x5a1d000005219,0x6c4002d0001c5a1e,0xb40019168000e2d,0xb5ba0e038003200,0x983207038643c2d,0xb432260f0000026,0x645a00000985a07,0x40226038000007,0x40200080000201,0x402130d8040207,0x49c0116804481a,0x1c0000008640072,0x40201930040201,0x2c8027d009c80218,0x4a801390056401,0x44001390a40229,0x45229148043a01,0x1c80218008076401,0x44001da1f403b3,0xa40254009c80220,0x1c80272390045201,0x60300110060027d,0x603054009503001,0x150e47d391f49018,0xa4e59e3e950e472,0x80a872391534c72,0x1c8a8722a0805229,0x134a60100800ce00,0x201008045201,0x528014b8040200,0x528010081c5a01,0x4020100a6002ba,0xb402015c0057401,0x574012994c0201,0x49a4800bac30ec,0x2e09aba268609018,0x135744d268b45a4d,0x2e802010080402ec,0x14c0283168057001,0x2e802ec00ae80253,0x45a01168057001,0x2e85a2d5c3b002ec,0x3b1d6ec5d06174ec,0xe004021c0b5742d,0x80402010e00405,0x80402048200402,0x80402010e00438,0xe07002010200402,0x9d6eb1c0087002,0x3b00a0202a680438,0x200a9a4d0e1d805,0x934054d0140a08,0x80402013b004eb,0x87038012901002,0x87038013a804f9,0x3add6ec4d02010ec,0x8109a013add4ec,0x26870021c0093408,0x8213408,0x203000100001,0x76004022d,0x40001000034e00,0x2000180c0200,0x40000000000001,0xb40201008040201,0x402ec0080402fc,0x268020100ea05201,0x42c03018040401,0x134022900814020f,0x1d618]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7_19 : List (List Nat) := [[w95,w119,w150,w179,w209,w221,w231],[w103,w119,w141,w150,w179,w209,w221],[w103,w119,w142,w150,w179,w209,w221],[w45,w103,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_19 : LevelN true n108_T 7 n108_d7_19 :=
  levelStep_fast (nl := 179) (nx := n108_x6) (hintWords 512 7 [0x3a8080426bf49a04,0xa49a4d268049a01,0x3e5f3b5008a40248,0x58069a4d0093402,0x4020f0283c0a03,0xb40203000040001,0x200001800201,0x2000048c0000,0x40003018040001,0x200,0x200000040001,0x24a00000000200,0xc0200008000200,0x1000040003,0x4002d000000000,0x400168000603,0x200018240600,0xb4002d,0x18000600]) n108_cfg n108_l6 n108_len6 rfl (by decide +kernel)
def n108_d7 : List (List Nat) := ((((n108_d7_0 ++ n108_d7_1) ++ (n108_d7_2 ++ (n108_d7_3 ++ n108_d7_4))) ++ ((n108_d7_5 ++ n108_d7_6) ++ (n108_d7_7 ++ (n108_d7_8 ++ n108_d7_9)))) ++ (((n108_d7_10 ++ n108_d7_11) ++ (n108_d7_12 ++ (n108_d7_13 ++ n108_d7_14))) ++ ((n108_d7_15 ++ n108_d7_16) ++ (n108_d7_17 ++ (n108_d7_18 ++ n108_d7_19)))))
theorem n108_l7 : LevelN true n108_T 7 n108_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n108_l7_0 n108_l7_1) (LevelN_append n108_l7_2 (LevelN_append n108_l7_3 n108_l7_4))) (LevelN_append (LevelN_append n108_l7_5 n108_l7_6) (LevelN_append n108_l7_7 (LevelN_append n108_l7_8 n108_l7_9)))) (LevelN_append (LevelN_append (LevelN_append n108_l7_10 n108_l7_11) (LevelN_append n108_l7_12 (LevelN_append n108_l7_13 n108_l7_14))) (LevelN_append (LevelN_append n108_l7_15 n108_l7_16) (LevelN_append n108_l7_17 (LevelN_append n108_l7_18 n108_l7_19)))))
def n108_x7 := toC16 n108_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len7 : 232 = n108_d7.length := by decide +kernel
def n108_d8_0 : List (List Nat) := [[w90,w103,w119,w150,w179,w209,w221],[w47,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w234],[w75,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w221,w229],[w103,w119,w150,w179,w209,w229],[w15,w119,w143,w150,w179,w209,w221],[w90,w119,w143,w150,w179,w209,w221],[w103,w143,w150,w179,w209,w234],[w17,w103,w119,w150,w179,w209,w221],[w103,w119,w134,w150,w179,w209,w221],[w103,w119,w143,w150,w179,w209,w220,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_0 : LevelN true n108_T 8 n108_d8_0 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x1c0204008100801,0x80801038040801,0x1004040084c1604,0x54080502004240a,0x501a04028100215,0x380804008240805,0x580201070100801,0x80202008040801,0x102c04008140801,0x40805020041204,0x2c0204020042c04,0x40e01028040401,0x40e07008140209,0x81602028080e07,0x2c0409028081609,0x380a05028141602,0x240a09028141c05,0x241200050240800,0x241200038240004,0x24000a04824000b,0x141a05048003005,0x1c00048001209,0x5800000b0380009,0x140a160b0582c16,0x180005048240a16,0x1c00070001c0006,0x240009028000a00,0x380e00000240e09,0x1442070001c0103,0xa09048144205,0x140a05028000c06,0x180c00000180c00,0x8c0e0c1188c0e00,0x30460c120304624,0x8c18070c0600e23,0x300e131201c460c,0x301807128300e24,0x3206070381c1807,0x1c262409890200c,0x9026121201c4818,0x800e180c01c2613,0x600e18038944c26,0x101205050240805,0x240a07048240a04,0x141609048140e09,0x600a09028281209,0x100805068141205,0x241205070241205,0x580e040b058080e,0x140a040b0102c04,0x140804048100a16,0x1c0e070b0102c04,0x240a07028140e07,0x1c0e070281c1209,0x840a051081c0e07,0x844221028241205,0x141c05028140a21,0x101205048140a0e,0x8c0823038184606,0x104604118104804,0x8c0c040201c0818,0x180804118a40806,0x180e0a148100c0a,0x1c0c070301c0c07,0x300c07030180e06,0x180e06060180e06,0x4c480e030280c0c,0x900e240c01c2624,0x4020240304c0c24,0x4c1406058181424,0x4020070c0600e0b,0x982010130184c06,0xa04c0d030980c0d,0x600e060c0180e07,0x240c0f030240e18,0x8c0804020181e18,0x1046041181c0823,0x6008230208c0824,0x1c4604118100e04,0x300e0c038900e24,0x3018070381c0e07,0x4c4813120301807,0x902624038903007,0x9854070c0600e13,0x430070c01c5026,0xb00207008040207,0xb014011602c0211,0x4581600828142d,0x42001080042c16,0x41401058040804,0x58020c008b4022d,0x300304080301801,0x4140105004180c,0x28020d050045a0d,0x400211050041401,0x2c140b168b4140a,0x58160a05828160a,0xb4202d080b4582d,0x42c01080582016,0x42c160081c0201,0x580216050042c0b,0x582c1600c1a0a16,0x580216008281439,0x28020b008100801,0x42c01038040e01,0x60e100381c0239,0x28020a0081c0e07,0x42c0a008282801,0x2802390b0042c0a,0x28160a050400216,0x2c720a0582c720b,0x582c3905828160a,0x58723a080407439,0x683423118682c39,0x41046230d08c341a,0x8c341d0d41c3a1a,0x68461a1186a1023,0x68461a09868461a,0x6a141d0d4244623,0x8c34221188c341d,0x68361a0d868461a,0x68370b0d06c341b,0xb83a2e86876181b,0x4443b100ec3c5d0e,0x41403050040803,0x10060c0081c0604,0x2c58080500c0e01,0x48142c0402c0613,0x3c0a09018281403,0x1341c03048141e03,0x4020e268400610,0x41001050040201,0x28020a0500c1403,0x49a01050040a01,0xc180300820020b,0x40a0106004182d,0x134180184840180c,0x20140301828100c,0x201608028201608,0x409a030280c0a4d,0x1420050800c9a03,0x10020100804024d,0x41201020041401,0x28020500828020a,0x41205008281201,0x1c020900828020a,0x41601020040e01,0x24020700814020a,0x1c0e01048140207,0x40e0703806140e,0x240213058241209,0x141201090281209,0x240a0d028240312,0x24020e048240209,0x141605028281c09,0x2c1409028241609,0x380a0502814160a,0x141209028141c05,0xb45a16168581c09,0x586e2d0b0b46e2d,0x28020a898600216,0x400010b0601416,0x203018868cc3000,0x580603068201a16,0x4503001028582c05,0x1e03008280600,0xe09a330b1341416,0x2c140b050601438,0x582c180b0581618,0xc06000602c16]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_1 : List (List Nat) := [[w39,w103,w119,w150,w179,w209,w221],[w1,w103,w119,w150,w179,w209,w221],[w15,w40,w119,w150,w179,w209,w221],[w40,w90,w119,w150,w179,w209,w221],[w40,w103,w119,w150,w179,w209,w220,w221],[w21,w40,w103,w119,w150,w179,w209,w221],[w40,w103,w119,w150,w179,w209,w221,w235],[w40,w103,w119,w150,w179,w209,w221,w238],[w7,w40,w103,w119,w150,w179,w209,w221],[w103,w112,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w228],[w56,w103,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_1 : LevelN true n108_T 8 n108_d8_1 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0xe04000100801,0x100013058100404,0x140800090280802,0x100a04000542a04,0x10000902014280d,0x41c00020001c00,0x80202008040000,0x40801020040a01,0x200008180005,0x40001000040001,0xe00000000200,0x84202028080e00,0x406000140409,0x180c00028140a05,0x100200030180000,0x80800060100004,0x1004040004c1604,0x2a0402000240a,0x3c0804000340804,0x300800048100800,0x40801000100001,0x41804008080202,0x100204020040804,0x10000102018000c,0x40001000040001,0x8000200,0x8a20206000000c,0x180051011440451,0x22c528a9480002,0xc06000000c06,0x10020c020100201,0x40801020040801,0x408020081c0801,0x100211020b40802,0x40801038100204,0x40401088100204,0x100204168100202,0x40801020041a04,0x300204020041804,0x45a01168040401,0x4182900830020c,0x8aa0216808180c,0x400429011540455,0xa45a10168b05a2c,0x40210148a4202d,0x100204008300804,0x80202008580801,0x41804008100801,0x1008040081c0804,0x40804008300801,0x1c0801008100204,0x40802008100401,0x1008018c45c0804,0x40801038100804,0x1c02020081c0204,0x4b001038040e01,0x1580407038040e07,0x160045a03808ac02,0x1cb056011580407,0x160b22914964b007,0x582c2d1681cb007,0xca60d040341a08,0x3c0a530694c0653,0xc30040c0000a0f,0x30300c0200c000f,0x582c2d26c54a64d,0x1c2c2d298b42c2d,0x28020a020600207,0x600001000042218,0x2cb818011743018,0x602c2c098601602,0x1800180c0582c16,0x302c040000c0006,0x10001604858060c,0x1c142d05010022d,0x2c0401000000201,0x2c160c058040b,0x582c2d168000c06,0xc060d040341a08,0x1789a050b0580a0d,0xb45a160b0b49b16,0x58be0703960b02d,0x185a2d0b0b02c16,0xc0c08030340c06,0x180a06300181a03,0x180806000180c06,0x180c04018001803,0xb45a2d148185a0c,0x18140103004c029,0x180400008000206,0x402606058080c5c,0x182c00000000c00,0x180e06030183006,0x1880c61030840c06,0x18120607818c406,0x180806000180c06,0x180c04030001e06,0xa4c4060b0180c0e,0x40c04030040e07,0x206030440c0a,0xb01602030080001,0xc000b18c0c06,0x100006030180000,0x181206030300c06,0x40206050040800,0x4c1606010040000,0x1a32062e0080c06,0x580c0603000002c,0x18c206108180c06,0x140c16031940c05,0x580c06030180c06,0x180c582c0a42c06,0x240805000580c00,0x282c0902810120a,0x28140a0501c2c16,0x240a0a028142c0a,0x58141604814120a,0x240a07048100a0a,0x141609048140e09,0x600a09028281209,0x241205068141205,0x241205070241205,0x140e0a0582c140e,0x1c1209048140e05,0x1e340e0381c0e05,0x2c0a050501c0e07,0x2812050482c1205,0x140a090282c140b,0x140a0e028380a18,0x28220a038240a09,0x44141105028140a,0x28220a0b0282c0a,0x1c140b058281411,0x580e070b0300e0c,0x28180c038301807,0x2c140b0502c140b,0x60301605828160a,0x602c10080402016,0x683423118683016,0xa0461a0d08c3413,0x683a230d08c461a,0x68351b1188e341d,0x7434230d08c341a,0x68461a118683a1a,0x68361a0d868361a,0x4c361a0dc70341b,0xb8502e0e860301d,0x180e8603a28]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_2 : List (List Nat) := [[w19,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w165,w179,w209,w221],[w103,w119,w150,w179,w183,w209,w221],[w103,w119,w150,w162,w179,w209,w221],[w103,w119,w150,w196,w209,w220,w221],[w103,w119,w150,w179,w191,w209,w221],[w103,w119,w122,w150,w179,w209,w221],[w103,w119,w153,w179,w209,w221],[w103,w119,w150,w179,w188,w209,w221],[w103,w119,w150,w179,w209,w221,w224],[w15,w119,w150,w179,w209,w221,w232],[w4,w15,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_2 : LevelN true n108_T 8 n108_d8_2 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x81403050080803,0x30060d1681c0604,0x2c1a020500c0e2d,0xc140d010100613,0xc1a050480c140a,0x349a0e018240a0f,0x81402069342003,0xc040201008042d,0x8140205028060a,0x2c044d010280405,0x300603068b4042d,0x305a051683c5a2d,0xc1a02061345a0c,0x2c040d05820060b,0x81602028b0040d,0x580605018580a4d,0x141e0501934064d,0x8040a01028044d,0x81402020080402,0x280405010240404,0x81205010281202,0x8160b01028040a,0x80e09038241202,0x240a07028140e09,0x1c0e070381c0a09,0x4c120b010240407,0x1a80404010241402,0x2c12021082c0405,0x2c0409028240409,0x81e05048081602,0x81209028340a09,0x3c12090103c1209,0x340a0d028140a05,0x285a09028240a05,0x101004050205a04,0x10080a0200c0604,0x14140a0200c1403,0x134080a26814080a,0x4c062d040b4142d,0x280607168345a03,0xb41e2d068b41403,0x4c9a2d0984c5a05,0x201408018280608,0x28100a01828060a,0x201408028201408,0x3c060502010064d,0x1344e032680c1a05,0x14140304814060d,0x28060d26824060d,0x141e050500c1a4d,0x28080a02028084d,0x101409020141404,0x280a05020240a04,0x100a04020240805,0x28140a05028080a,0x140e09038241205,0x240a07028140e09,0x1c0e070381c0a09,0x28120a048240a07,0x141405028281205,0x281409028241409,0x141e0504814140a,0x140804028340a09,0x3c12090283c1209,0x340a0d028140a05,0xdc5a09028240a05,0xdc6e081694c2c16,0x586e050b0586e08,0x1006030a0102c05,0xcc2c161b9342c37,0xc5a08168e05a4d,0xb40a2d0b0b45a03,0xb4a653168b40603,0x20100301820a64d,0x501038028207038,0x2070080a0200603,0x580a03048580a4d,0xc2a140b00c1203,0x134064d0480c0803,0x142c05160580a03,0x282c032680c9a4d,0x28140a0501c2c16,0x581405028502c0a,0x140809050240805,0x240a09050240a09,0x28140e0b0581416,0x1c0a0503828160b,0x140e09038241205,0x240a09038240a09,0x280e070381c0e07,0x2c12090282c0a05,0x142409050242609,0x240a09058240a09,0x14120505828160a,0x14120d028541215,0x240a090a0140a04,0x140a0e028381205,0x141c09048141209,0x141209028381209,0x100000020041c09,0x10000a000100201,0x4d601358041401,0x1ac026b009ac022d,0x100800000040c00,0xb00001000040001,0x200008001801,0x30011e8e8300000,0x41600050041800,0x28000700828000b,0x1201068002201,0x3800090003c020f,0xb01c00130005800,0x1545855161545a2d,0xb05a2c000180c00,0x180000030b4002d,0x101604058100006,0x2c080b0202c080b,0x101604058101604,0x4c1a130582cda0b,0x1b4420f078841a6d,0x2c1a13371b42613,0x1b8162105884160d,0x841a0f0682c260b,0x841e21370344e0d,0x580e040b058080f,0x1458040b0102c04,0x281204028582c05,0x240805048140804,0x102c16020140804,0x1c0e070381c2c0e,0x1c12090281c0a05,0x241205048140e09,0x1c0e070381c0e05,0x241205108140a21,0x240a0902828120b,0x144221108840a09,0x240a0d028440a09,0x381205028b00a05,0x140804028141c05,0x381209028381209,0x180c04048141205,0x134086f021bc0867,0x134de0437810de4d,0x109a4d020180c04,0x19c144d020181406,0x189a0633818ce06,0x980c060319c0c67,0xb00c07030400c06,0x1349a2c8f8180e06,0x189a70161c05870,0x181606051349a06,0x134584d1602c9a0a,0x134204d030b00c4d,0x449a0d030280c0d,0x18124d268180c4d,0x100c0f268240c0f,0x2c9a0c268309a04,0x28144d160289a2c,0x1342c16268b02c4d,0xb0520e269349a0e,0x134180a0582c1411,0x1342c0c06058184d,0x28220c268a41829,0x1349a0a060441411,0x2c9a0b0502c140b,0x58140a050289a0a,0x1349a4d26934584d,0x1349a0d051341a11,0x58140a0b1342c29,0x100801008100804,0x40204008100210,0x40401008100210,0x100204268100202,0x100801020041a04,0x40201008042204,0x109a04010040802,0x380801020100211,0x109a01021340801,0x1340202009c0020e,0x64001388045801,0x1340410268064229,0x8e00238008e002,0x134584d161340429,0xa4524d269349a4d,77]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_3 : List (List Nat) := [[w15,w103,w119,w150,w175,w179,w209,w221],[w15,w47,w103,w119,w150,w179,w209,w221],[w15,w103,w119,w150,w179,w209,w221,w234],[w15,w103,w119,w150,w179,w209,w234],[w15,w50,w103,w119,w150,w179,w209],[w15,w30,w103,w119,w150,w179,w209,w221],[w7,w15,w103,w119,w150,w179,w209,w221],[w103,w119,w136,w150,w179,w209,w221],[w90,w103,w119,w167,w179,w209,w221],[w103,w119,w167,w179,w209,w221],[w64,w90,w103,w119,w179,w209,w221],[w90,w103,w119,w150,w179,w194,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_3 : LevelN true n108_T 8 n108_d8_3 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x280e000001c160d,0x90142c0582c160b,0xc1600058101603,0x281424058b00800,0x180c000383c1e07,0x28020a008301600,0x4e00b05828140d,0x1c01802010080202,0x2c1a01008301922,0x2c062c0682c580b,0x14280b0282e4603,0x100003268a4164d,0x140805018600a05,0x50b0141200,0x140a21108140a07,0x140a05028143e24,0x280200030180005,0x141602060140205,0x402050180c0a02,0x141816268145205,0x1403200b0142c05,0x301925920300a01,0x23a001481c5229,0x4c2629148300e29,0x1c4629090905229,0xa420000081c5218,0x5226030044c06,0xb00029020a40610,0xa45829148100003,0xa45229148a4200c,0xa4020c148a4020c,0x42229050045321,0x1349a0c380280829,0x134180126806480c,0x405229081349a10,0xa41602058b05202,0xa41a2d148b42126,0x424e2901834062c,0x500a29028405229,0x1c020c3c0040201,0x418018f0305c01,0x1e0aa24008300e0c,0x90f02e098042613,0xb80e011188c5a12,0x1e00207170600218,0x65029130044c29,0x41801820304601,0x1e002230088c0223,0x8c020c1188c462d,0x4a4020c148044601,0x301801910300229,0x45a0c008945a01,0x30192506004180c,0x1545c55168b45c10,0x1545229950b8aa2e,0x945c2d170b45d2b,0xa4532d960b4522d,0x400210268380220,0x1c020c418041c4d,0x40e01060041801,0x4c021309a0caa24,0x2150a2d090910684,0x21030010c2100e01,0x40024d062140207,0x409a1026830200c,0x134204d268b45a4d,0x41801060040210,0xb50601428050a01,0x50a01062150a85,0xb4020c008300285,0x2101801060045a01,0x1550855421545a2d,0x100a0316a105a84,0x140805019840a05,0x14aa05058141205,0x140a0b058140a07,0x240a0202814c20a,0x1c00a05078140405,0x40205050041c05,0xc0a0b028040a55,0x145205010080a03,0x14140502954164d,0x14aa553802c0402,0x201005010140405,0x189005028100606,0x280204018141205,0x80205970040205,0xb0040502cbc1605,0x140a050280c0605,0x1c0c06028580a29,0x1840a05108840a05,0x140a05028140a48,0x145216070180c05,0x4052290b0142c05,0x801268140a05,0x280004008040800,0x42c01050040800,0x580216008580216,0x1030001201,0x40001000040804,0x40009008000200,0x4c66007000001200,0x1401038000e00,0x1c020a0002c020b,0x41a00038066400,0x2400070081c0009,0xe00130000e00,0x1c122144085120e,0x240006030001207,0xc06000240e07,0x100801000180c00,0x40801038040801,0x100212108100407,0x1408019a4cc0805,0x4120402cd41a04,0x380804008380804,0x40204008580201,0x40a04008080202,0x100209020102c04,0x100216020040805,0x1402020082c0204,0x40a01048040e01,0x140407038040e07,0x14040b048081602,0x140a0b0102c0409,0x140a0e028380a05,0x2c080b020240a09,0x101604058101604,0x2c08090202c080b,0x1c260b0581c1604,0x240e07048340e13,0x34260e0384c2607,0x24420b0482c1a0b,0x341e090584c160e,0x3c120e0689c1a09,0x42604108081e09,0x40407008040402,0x841202108080a02,0x840421010240a02,0x1c0204008100801,0x140801038040801,0x100a0400cde6c04,0x10020902016702c,0x41c04020041c04,0x100201020042c01,0x2408040b0100205,0x580801020140801,0x1c0205008100801,0x1c0e01028041201,0x140a050281c0e01,0x141205028380a0e,0xb40a07168100a09,0x200a05998840a08,0x100601020140336,0x141a05028500a05,0x102c4d028380a05,0x140801028100a01,0x100205020140216,0x580a05028102c05,0x140207008140204,0x80a020381c0e01,0x14420b010140421,0x380a05028140201,0x140a05028141c05,0x28380a0e]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_4 : List (List Nat) := [[w90,w103,w119,w150,w194,w209,w221],[w103,w119,w150,w179,w194,w209,w221],[w103,w119,w150,w194,w209,w221],[w67,w90,w103,w119,w150,w209,w221],[w103,w119,w150,w179,w209,w221,w230],[w3,w103,w119,w150,w179,w209,w221],[w90,w119,w150,w179,w209,w221,w232],[w4,w90,w119,w150,w179,w209,w221],[w90,w103,w119,w150,w179,w198,w209,w221],[w90,w103,w119,w150,w179,w209,w221,w234],[w90,w103,w119,w150,w179,w209,w234],[w50,w90,w103,w119,w150,w179,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_4 : LevelN true n108_T 8 n108_d8_4 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x1c0204008100801,0x80801038040801,0x10040400cd04204,0x142814020166e21,0x41c04020041204,0x42c01008380804,0x40401010040204,0x100816020040a04,0x100204028100209,0x40e01020100216,0x240207008140202,0x1c0207038040a01,0x240421010140407,0x84202048140421,0x141c05028140a21,0xb41205048140a0e,0x58102d8b8120a16,0x580615020101004,0x102a150b0580803,0x10060a018542a04,0x140816028541416,0xb49b3a024e42c4d,0x4ec0607168205a21,0xc0e2d0a0b40e03,0x1c5b3c1681c0732,0x1345b3e9e8b40a2d,0x264062101850113f,0xc1603050204208,0x2028210402c100a,0xc9a08108228005,0x142803048140804,0x504060e268240614,0xc12050700c284d,0x389a09018340a0f,0x141c03131344c03,0x120c16021340a0e,0x102c040b0102d18,0x5808150b0102c15,0x50c09420b0101204,0x5100e99038840e16,0x1c1207038268a07,0x8533480701e8f46,0x244349108244299,0x5012214c8841d4a,0x241d4ca58381214,0x54081402838120e,0x40216020140801,0x84205010040e05,0x380a0e028140a05,0x40801020100205,0x100207008100207,0x808019a8340802,0x4120402ce04204,0x380804008380804,0x40204008580201,0x41204020080202,0x42c04008100a04,0x40401038040804,0x40e07008140209,0x140421048080e07,0x240a21010840409,0x102c06030101205,0x580816020580816,0x180804048102c04,0x280c04020580806,0x1c0c07050580806,0x181206038180e06,0x180c26030180c07,0x1c0c260301c0c0e,0x244248109201c06,0x840c06070244221,0x84140605818140e,0x181c0907038120b,0x184c06068381c06,0x180c09048381c0d,0x181e06048241c09,0x408040303c1c09,0x40e01020040804,0x1004040081c0204,0x28080202004260b,0x542a04028100212,0x14280d020140801,0x4020e020181204,0x40401010040201,0x140204008100205,0x40c01020040c01,0x180206008180202,0x180207030040c01,0x240421010140407,0x144202030080a02,0x140c06070140a05,0x102c04048180c05,0x5814040b02c0816,0x5809429c8582c04,0x58080a052302c16,0x582c16070580816,0x22c188b0502c160a,0x39168c0b059180c,0x58141607039160c,0x2c140b050302c0a,0x28168c0502c168c,0x28140a0502c140b,0x381c0e460582c8c,0x582c0a050502c0e,0x58148c0b2302c8c,0x40804020582c8c,0x40801080100801,0x40801080040204,0x100801010040401,0x3c0804008400801,0x580804020100801,0x100401008040201,0x4e80804008100401,0x100804020100343,0x10020402010020e,0x40401468041c04,0x23c0254009c4034d,0x81c0e00d381c01,0x94e8d01234048d,0x23d1a02468081c8f,0x381c0e0723c1c0e,0xb430050723c1c8f,0x4c1a05040b40000,0xc0a05548200a05,0x14021402814073b,0x1006019900c0a04,0x180005028a00a05,0x40a050381c0006,0x580a0a008140805,0x69a0c028140aaa,0x53c0e05038140205,0x2c04050101c0f50,0x140a05008040a5a,0xa40e05148141c05,0x1c0e00980000e07,0x1c0e130981c0e0c,0x1e8d3d0381c2424,0x207038944007,0x1c0c01130180e07,0x1c0807008400007,0xa40e04000044c00,0xa43a070801c3b51,0x7402070381c520c,0x43b4e07004180e,0x28082900858520a,0x4321903d3c0e1e,0x380e0e0701c0207,0x83c290f0380e5a,0x84520b0102d5029,0xa40a2c070a4520e,0x1c0a070c81c3205,0x42829038140e09,0x40e010c01c0201,0x1c020700cc40e07,0x4c0e07038041807,0x4848070381c0213,0x68f3e0381c0e01,0x1c32251001c0e07,0x1c02260381c0207,0x41c0e1d00806a407,0x43a010e8040e01,0x303a010e880021d,0x1c32070081c461d,0x43b53008303a01,0x1c0207038043c07,0x1c32010381c0350,0x801c07038643201,0x1cb4070c879501e,0x78521eaa2a00e19,0xa440190381c3355,0x1c320703866ac29,0x380e0e0381c0357,0x5260e498040e01,0x2592c0e038380e0e,0x1d300e070381c0e,0x1c0218038053007,0x40e01038040e01,0x1c02130981c0e07,0x1c0e01090900e07,0x1c0e0700d227e07,0x4020703a6168b3,0x526010081c0207,0x31260149acc0293,0x1d30070081d0a93,0x40e01038040e01,0x25890980081c0207,0x2600e5a03a612c48,0x980381d3007]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_5 : List (List Nat) := [[w90,w103,w119,w150,w179,w214,w221],[w30,w90,w103,w119,w150,w179,w221],[w90,w103,w119,w150,w179,w209,w221,w235],[w103,w119,w121,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w221,w222],[w10,w103,w119,w150,w179,w209,w221,w234],[w10,w103,w119,w150,w179,w209,w234],[w10,w50,w103,w119,w150,w179,w209],[w10,w30,w103,w119,w150,w179,w221],[w103,w119,w150,w179,w189,w209,w221],[w103,w119,w150,w179,w209,w220,w221,w232],[w22,w103,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_5 : LevelN true n108_T 8 n108_d8_5 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x1c04070102c4202,0x840402058081402,0x524282110808240a,0x28140a10a684202,0x2c1402108084202,0x8160201028b402,0x28040a4d0081602,0x28140205028040b,0x814a70102c1402,0x1680e5a0102c160b,0x1c160b0582d3407,0x2c045a0701cb45a,0x24120905850040b,0x2c160b0102c1c02,0x3934a74d02c160b,0x240a020582c160b,0x81202048142209,0x240409028281209,0x2c1209048141205,0x141205028140a05,0x81202058240409,0x80409010240409,0x52a8009028081409,0x81202048141202,0x280e02058280409,0x153402010080402,0x8160a0102c1402,0x1c040b05808140e,0x1c0e070381c0a05,0x2c04050a0080e07,0x15340b0102c040b,0x180c2d148140a9a,0x140a2706814102d,0xe8203028155608,0x180a05028500a05,0xc0a04028049a06,0x2ac0a050200c0226,0x140a29028145210,0x140805008381c05,0x41c290b0141401,0x14040553d600205,0x144205058080aa8,0x140a05028140a0e,0x382805028140a09,0x40800000100205,0x40800050000801,0x58021600858020a,0x5802160b0042c01,0x100000008180016,0x200008000204,0x580216000040001,0x2b5590c0000000,0x2c000a008600018,0x1a01050001601,0x240216000600216,0x12000b0041400,0x58001800058000e,0x582c16079841e61,0x582c00030180016,0x6030002c16,0x580c06020000c06,0x102c040b0102c04,0x582c040b0580816,0x102c04030180804,0x282c04030280c04,0x19c0c670303c0c67,0x180c060b0182c06,0x180e06080180c26,0x3cc248030580c16,0x382c160b0581e61,0x2c0c0a0b03c0c06,0x582c16058581406,0x342c0e030181c16,0x5890160b0182c06,0x242c160b0182c06,0x182c16048181406,0x3a070381c0804,0x4c520c038740159,0xa44029100a44829,0x980c1d0c0000218,0x420000e8600c01,0x216000580829,0x1c3a1d0b0a42c04,0x74021d0081c5229,0x80e472050041401,0x60020e008743a18,0x1f56c1807038200e,0x2cc229011c85272,0xa45210078a41602,0x1c83a20148a45810,0x241e1614824e41d,0x1c02010083c520f,0x568301d0081c0207,0x418070e8043001,0x903a180084c3a24,0x743001100743001,0x7430010c0603a20,0x4035b0e8600226,0x43a010e804021d,0x1c021d00874021d,0x74020711874301d,0x1c80272390043a01,0x60300110060027d,0x603a1d0081c3a01,0x74e47d391f42018,0x570fab60e9c83072,0x1c8e41dae9c85272,0x5783a20148a4401d,0x24c1c010c1c83a72,0x1c020e498600210,0x6002180081c0207,0x42693120040e01,0x2cd2618008912618,0x60309359a4c3001,0x60201800a4d2601,0x38200e5c2e9740e,0x402935d2e92610,0x52601498040201,0x61260700a4c0293,0x2e002ba0081d0a93,0x40e010c0043001,0x2e926ba5c2e97093,0x2e974935b24d7418,0x241202050281493,0x814020b0082c02,0x82c16010280402,0x82c020b0082c0f,0x2c12025e024140a,0x2c120b0582c1609,0x81609058241609,0x8040201028040a,0x81402050081402,0x2d80e020582c040a,0x380eb65b01d7a07,0x2c16020598404b6,0x2f57cbd058081602,0xb41811088285a0e,0xc5811040281408,0x10221105028060a,0x28140401828062c,0x1340a16050142211,0x2c5a4d08044220a,0xb45a03018b4102d,0x305a07018300607,0x30182d028b40e2d,0x200603040309a2d,0xc1603090b01408,0x2c10131602c100a,0xc9a08058200a08,0xc0a03048141209,0x240a032680c9a09,0x1340803068141e03,0x38061026840060e,0x589a37268141c05,0x57c90040b0586e4d,0x1342c0a0b028080a,0x19c0c67269349a16,0x14c5a161694ca606,0x28160a240287038,0x3410160402c900b,0x342c160b1202c16,0x580a480b00c2c03,0x1201c06030382c05,0x182c0a0300ec016,0xc2c3307858060a,0x10220a018281404,0xb41803060b40e03,0x2c060b040280607,0x24060a0500c1408,0xc12050780c1e05,0x349a04018409a0e,0x28140816844142d,0x2814030500c2208,0x44144d028581405,0x305a081682c5a4d,0xb4182d168300603,0x309a2d060305a05,0x2016080400c0608,0xc0a4d0402c1005,0x409a10019340605,0x4d028400a03]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_6 : List (List Nat) := [[w103,w119,w150,w179,w206,w209,w221],[w4,w103,w119,w150,w179,w198,w209,w221],[w4,w103,w119,w150,w179,w209,w213,w221],[w4,w47,w103,w119,w150,w179,w209,w221],[w4,w103,w119,w150,w179,w209,w234],[w4,w103,w119,w150,w179,w209,w220,w221],[w4,w21,w103,w119,w150,w179,w209,w221],[w86,w103,w119,w150,w179,w209,w221],[w103,w150,w175,w179,w209,w234],[w20,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w172,w179,w209,w221],[w103,w119,w150,w159,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_6 : LevelN true n108_T 8 n108_d8_6 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x28140a050581416,0x100a0a028142c0a,0x141205020241409,0x282c09028241409,0x1c140b058281416,0x1c12090281c0a05,0x241205048140e09,0x1c0e07038140e09,0x141605028280e07,0x240a0a0482c1209,0x2812050482c1205,0x5840a090282c140b,0x141205048141a05,0x141c05070145805,0x381209028241205,0x381205078240805,0x5a00000241205,0x181006068185a00,0x180806008340603,0x180c04018042003,0x180c05030600c10,0x5341401030049a4d,0x30020055018000c,0x5880c06030180c01,0x41602030080c06,0x180c06240182c01,0x6000000c06,0x3000c24030840c06,0x41206078198006,0x20f000180806,0x300c06038180c04,0x18080600950a871,0x580c00088181401,0x180c06008580200,0xb01602030080c06,0x180c01009c40c06,0x180c04000040c06,0x240006020180218,0x180c00000180000,0x3040c05030900c21,0x40c06028182c06,0x2c0406030040c0a,0x45806b18180406,0x4802c06030180c01,0x40016030011e8f,0x1ac806030580206,0x40e01060400206,0x30020c008401810,0x42010120041807,0x402026008902013,0x400e01080404c01,0x1c0207080600218,0x440c0c0088c1406,0x4022300804220c,0x8c02230088c0223,0x8e9c0111c84020c,0x280c26008304601,0x9c0c01060285201,0x6c406008181801,0x180206060040c0c,0x48a2c3080300d64,0x984c51091442451,0x30ecac3131440c06,0x184c26030184d66,0x454662d269344c06,0xcc1a0806834102d,0x14660d1980c6603,0x400848008141e0f,0xcc2004018041e03,0x134664d0b0582c10,0x280848008381c16,0x582c4d088cc1401,0xceca0600818024d,0x81612240098ac5,0x5890161609c900b,0x180c0e243182c16,0x402c100200c020e,0x13412030b0102c01,0x34102d8b3105a4d,0x141a0301834100d,0x49a160b0142c16,0x4020e051341404,0x8160b010040c06,0x180c160b0586616,0x589a8f479349a0e,0x582cc7075989a16,0x40804008585816,0x2802040082c0204,0x80801058080801,0x10020b02010020a,0x41604020041604,0x2c0804008240804,0x2c0201058100801,0x41602008040801,0x40801020040404,0x41604008100204,0x40401058040804,0x84020f008340224,0x84824008905201,0x2c040b0102c040b,0x341e0d058081602,0x3c42c8068a41a21,0x6c361b0d86c1e21,0x6c9c230d86c461b,0x59c36720d8783722,0x138180c0d86ed01b,0x6c3c130d93836cb,0x6c24240d8483c13,0x138261b2704c3624,0x6c3c1bb50783769,0x4036240d8884813,0x13ad64e0f138e44e,0x1006720f1c83d6c,0xc080d0500c140b,0x1c5a0a018345a07,0xc180b068201403,0x2c160305034100b,0x141e03068141203,0x90060d268380609,0x205a24058b41a4d,0xc060d06820160b,0x1340a0f058141723,0x205a0b169344e0b,0xb41a2d01890062d,0x9c4824168145a0f,0x341024268905b69,0x201a0b0400c1603,0x2c1005120201a0b,0x340a0f018149a08,0xc1a4d1380c9a03,0x581616268141e05,0x100a0b0582c160b,0x581205020241409,0x1412090282c0a05,0x2c1607058581616,0x1c1207048240a07,0x140e050281c1205,0x1c0e09028240e09,0x1c0e0703da81c07,0x241809058241205,0x14480d04814120a,0x241609028841605,0x841621048141209,0x240a0f028240a0b,0x240a09048141a05,0x141e09048141e09,0x141a05068140a05,0x581616048141205,0x100a0b0582c160b,0x581205020241409,0x1412090282c0a05,0x2c1607058581616,0x1c1207048240a07,0x140e050281c1205,0x1c0e05038241209,0x1c0e0703db41c07,0x141409058241205,0x240a0b028141a09,0x84162104814120b,0x240a0f028240a0b,0x240a09048141a05,0x141e09048141e09,0x141a05068140a05,0x48141205]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_7 : List (List Nat) := [[w103,w119,w150,w179,w209,w226],[w27,w103,w150,w179,w209,w234],[w103,w150,w179,w198,w209,w221,w234],[w103,w150,w179,w198,w209,w234],[w14,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w221,w237],[w7,w103,w119,w150,w179,w198,w209,w221],[w103,w119,w155,w179,w209,w221],[w103,w119,w150,w179,w185,w209,w221],[w103,w119,w150,w179,w209,w221,w225],[w103,w119,w150,w179,w209,w225],[w16,w103,w150,w179,w209,w221,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_7 : LevelN true n108_T 8 n108_d8_7 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x2c160b058301607,0x2c0e0b0602c1a0b,0x1c160c05830160f,0x340e0c03890160b,0x3018070381c0e07,0x2c1a0b068301807,0x2c4e24058841607,0x1c1a0f0384c1624,0x1c1e07138344e0d,0x6c461b1186c360f,0x6c504e0d84c181b,0x1c36070606c9c0c,0x6c361b09030196d,0x6c0e1b0606c9c1b,0x138360c0d8303672,0x6c3c1b0386c9c1b,0x1c261b1206c2424,0xa09c282701c9c72,0x4c18ab3901ce407,0x500c26934400c,0x80194f118300023,0x5880c0c03340000c,0x801800005b81800,0x26005584c9a4d,0x262009aac2613,0x4c00a90304c0cd0,0x136de130000152ab,0x9a2026880180c,0x3400020030940c20,0x1341a00000941a20,0x380020000385170,0xa0002500039a000,0x40280008039a000,0x1c00068000010,0x800171030800cd0,0x301800100000172,0x9418200604c18a9,0x8c182811830500c,0x5d01973060801950,0x4c50131284c400c,0x8026a90984c5013,0x5d826a909dd55213,0x80402010030180c,0xa2ee25100944a20,0x884b78140804028,0x5e84179083404025,0x24060a048100620,0x240607048000809,0xc14080480c1608,0x240609048143009,0xb41c000480c1c00,0x202c16040b40000,0x2412050b00c0616,0x5a00030180005,0xb40003018b4002d,0x380e00000005a00,0xc10070001c0178,0xa08048201003,0xc0a03028000c06,0x180c00018180600,0x180102d000005a00,0x14c003018a41029,0xc06000145260,0xa408030500c0829,0xc5a00168005a0a,0x2d000b40003,0x2ac00d0000004c00,0x2d410080180c1026,0x200006030000a08,0x28060b018484c0a,0x140605098981608,0xc4c06018800003,0xc06000988603,0x1412030780c1205,0x19540613098000f,0x180c2d000005b7b,0x19520803018260d,0x181206030140603,0x180c09018189003,0x185206030000048,0x180c06028182c06,0x1840c06b88180c06,0x180a06028840c06,0xc06030180c05,0x2c180b038000a06,0x30160d0582c160b,0x2c180b0782c0e0b,0x1c480b0581c160c,0x1c0e07038340e0c,0x300f7c138301807,0x1c160d05834180c,0x2c480b1202c420b,0x344e0d038341e07,0x582c0f0383c0e27,0x582c160b0582c16,0x281204028580a05,0x241205048140809,0x582c160b0142c09,0x140a070381c0e07,0x1c1207048240a07,0x1c1209048141205,0x1efa0e0381c0e05,0x840a051081c0e07,0x141409058241205,0x844205048240a09,0x143005048144221,0x143005028240a0d,0x140a0e028381205,0x141c09048141209,0x240a09028381209,0xa41829038180c07,0x600e0c269345224,0x181806061340e29,0x280c04268309a0c,0x1c0c07051340806,0x180e06268180e06,0x181806038180c07,0x300c07030300c07,0x1349a24070180e06,0x909a07120600e13,0x134264d120182606,0x2c9a0a0302c0c0a,0x18404d268609a07,0x349a43268980c26,0x134864d068184c06,0x609a07030600c07,0x134120607818124d,0x3018070381c0c0f,0x301824060304807,0x300e180c01c180c,0x900e2403830180c,0x1c0e070601c1807,0x301807060300e07,0x903007098902624,0x600e131204c4807,0x1c4a26130800e18,0x134460c268600e18,0x9c260c121341823,0x340184d06090184d,0x1341c072681c1c4d,0x1340e4d061341c07,0x91560c338401c0c,0x309a4d06090180c,0x19c184d038603007,0x19c180c26830ce0c,0x1c264d268901867,0x4cce242681c4818,0x19d6224099344867,0x134304d0384c2667,0x134404d12934404d,0x1341a67268344043,0x1340e070c19c0e4d,0x1c0e180399c0e18,7]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_8 : List (List Nat) := [[w16,w103,w150,w179,w209,w234],[w103,w119,w174,w179,w209,w221],[w103,w119,w150,w179,w209,w221,w233],[w103,w119,w150,w179,w209,w233],[w103,w118,w150,w179,w209,w221,w234],[w103,w118,w150,w179,w209,w234],[w93,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w213,w221,w234],[w103,w119,w150,w179,w209,w213,w234],[w50,w103,w119,w150,w179,w209,w213],[w8,w103,w119,w150,w179,w209,w221],[w104,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_8 : LevelN true n108_T 8 n108_d8_8 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x1c18230388c1807,0x901807be04c1824,0x1c180712830180c,0x92fc0c065f40e07,0x30180c06090180c,0x30180c038603007,0x600e131204c480c,0x4c4813bf8900e24,0x9440070c0600e13,0x1c30070c01c4a20,0x2c160b0582c180b,0x58160905830160d,0x2c0e0b0602c1c09,0x241a070601c480b,0x9c180c038240e07,0x2c1a0c070300f80,0x38122105824160d,0x241a0f0482c480b,0x241e09070344e0d,0x585216030180e0f,0x242c290b0a42c21,0x580c0e070242c16,0x18080e0b0581806,0x180e0a0b0100c0a,0x240c070301c0c07,0x300c07030180e06,0x180e06070180e06,0x84480e0301c0c0c,0x381221108244224,0x844224030840c0e,0x84140605818140e,0x381c0907038120b,0x381c0e130184c06,0x381c0d030980c0d,0x381206070181209,0x240c0f03024120e,0x580e09048181e0e,0x302c210b0902c0c,0x242c16048581816,0x1c42070b0302c0e,0x1c120c038300e24,0x380e0c0601c1207,0x84122112084480c,0x244224108381221,0x384c26070243018,0x8c3a19070241c09,0x743c1d12038321d,0x743a190e8303a0c,0x301c1d0e8381c19,0x643a670e8303a1d,0x781c191384c1c1e,0x381c1914038320e,0x381c190c8381c19,0x401c0e07064320e,0x78481e121201c0e,0x781c0e0c8783c19,0x208481e0f0901c1e,0x381c1909878ce1e,0x801c28070381c19,0x645067338801c0e,0x381c190c8381c19,0x1c1e0e0c83c1c19,0x643a230e8640e07,0x74181d0f0744823,0x30321d0e8643a0c,0x4c181e0c874181d,0x30320c0f0303380,0x40c1819060303228,0x78481e12604180c,0x7b04240c8783c19,0x6430180c84c3c24,0x643019140805020,0x40801020100218,0x10020a008100207,0x41402020041602,0x340804008540804,0x100801038100801,0x100226020100209,0x100207008041c04,0x100202008080201,0x1c0801060100204,0x41804008100801,0x40401038040804,0x5802070081c0207,0x80e070081c0e01,0x5804070103c040f,0x1c0e16078081e02,0x1c2cc0148a58016,0x7038000e16,0x1800030180007,0xe00038002c00,0x1c00000000007,0x48000000000,0x180c00038000007,0x840000308004800,0xe000001c1e00,0x8000000a0000c06,0x240006030000007,0x3c0007000000e00,0x30000001c0000,0x18000000e00,0x240000078000007,0xe000003c0000,0x1c8e4240381c000c,0x1c0e0c060301824,0x30000381c0e07,0x3000000601c0e18,0x1c0007039c80007,0x1c0e000381c4000,0x1c00070001c0e07,0x1c84848038020607,0x1c0e070381ce424,0x1c0e24000600007,0x1c2672000030624,0x6000070381c0e07,0x200381c3000,0xe070381c0e20,0x600007000600e00,0x18000c0000e00,0x1740003920000c,0x1c0048001200024,0xe000381c0018,0xe07000380018,0x3048ba5d0900e00,0x1c0e0703830180c,0x1c30000c0000e07,0xe00038000e07,0x1c0e070381c0007,0x2e84807038000e00,0x1c0e070381d7424,0x1c0e24000600007,0xe070381c0e07,0x1c0e07038600018,0x280c0a000100c07,0xe00038000800,0x2c000a0301c0009,0xe06050001606,0x240c0d0001c0c48,0x1200038180e00,0xa40e000001c1e07,0x1945265149841e0f,0x180c000381c0e07,0xe00038000e00,0xe000381c0007,0x1c0000038000007,0x1c0e07079841e61,0x1c0e00030180007,0x6030000e07,0x280e07000180e06,0x44140a050281411,0x282c0a0b028220a,0x2c160a050441411,0x1c2c0c038300e0a,0x300e0c0601c2c07,0x2c140b0502c140c,0x58160a05828160a,0x402010080581e0f,0x78581e16]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_9 : List (List Nat) := [[w92,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w221,w223],[w103,w119,w150,w179,w209,w223],[w77,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w186,w209,w221],[w103,w119,w150,w179,w209,w221,w227],[w2,w103,w119,w150,w179,w209,w221],[w47,w103,w119,w150,w179,w209,w221,w234],[w47,w103,w119,w150,w179,w209,w234],[w47,w103,w150,w179,w209,w221,w234],[w47,w103,w150,w179,w209,w234],[w5,w47,w103,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_9 : LevelN true n108_T 8 n108_d8_9 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x101e04038101804,0x3c080c020300824,0x1c1804060100e04,0x300e0c038900e0f,0x3018070381c0e07,0x3c480f120301807,0x901e240383c1e07,0x5090070783c0e0f,0x1c1e070781c9014,0x901e0f1481c0c06,0x3c1e07060a41829,0x300c0c030301c07,0x181406020a4180e,0x180e06038285204,0x181c070301c0c07,0x300c07030380c07,0x180e06060180e06,0x3c480e030240c0c,0x380e0f0781c1e24,0x3c1e240303c0c24,0x181606091201424,0x3c0e130982c1e0a,0x184c06240380e0f,0x980c0d241201c26,0x180e07241201a06,0x240e0f0781c0c0f,0x181e0f048181e06,0x900e0c0601c0e07,0x30180c060901e0f,0x30180c0383c1e07,0x300e240383c0e0c,0x1c0e070601c1807,0x301807060300e14,0x3c1e07078901e24,0x4c1e2407e104807,0x984c480383c1e07,0x10020f0383c0e48,0x100216008100204,0x41602020041401,0x580804008280404,0x1008010b0100801,0x10020902010020a,0x42c04020042c04,0x80201020042c01,0x40801020040401,0x100209020040804,0x40401108040801,0x240216008600218,0x8300e008605201,0x240416010840421,0x582c09108084202,0x58120e148a41c09,0x205a180b0b42c09,0xc2c030a0204216,0xc1403020602c16,0x142c16028282c04,0xb4422d26d8c2c4d,0x605a030c00c5a08,0xb40e030780c0e2d,0x605a051681c5a18,0x609a1816e1b0a18,0x2010dd0180c2808,0x28060b01848300a,0x204208098601608,0x24064d040841005,0x240605018240a09,0x141c032680c1c4d,0x24060d0283c0609,0xc4c4d0c00c1c4d,0xe4d028380a0e,0xa42c210b0a42c00,0x242c16048585216,0x180800000180c00,0xe0a000100c0a,0x2400070001c0007,0x3000000000e00,0x1e00038001c00,0x849021240380007,0x180c00048844209,0x280c0b030280000,0x120e070241600,0x600c0d000000c06,0x181200070001a06,0x3c0c09000001206,0x241200078001206,0x241200050240800,0x241200038240004,0x2412090004c1609,0x61c120504800240a,0x501a09028240188,0x581c09000241205,0x582c160b0580000,0x2412050b0140a16,0xe00030180005,0x1400050001c0007,0xe00000001200,0x144205028840e00,0xc06000141209,0x180c00028140a05,0x240006048180000,0x148003000,0x600018000900018,0x7000000e00,0x600000038000018,0x1e00000240000,0xe18000001200,0x300006030003a00,0xe00038580000,0x3832000001c0007,0xe000001c0000,0xe000000e00,0x7c0024000180c00,0x180021000840000,0xa00000500006,0x1200028000c06,0xc0000e00,0x603a07000603a07,0x600e070001c0e00,0x1c0e001201c0e00,0x1c32180381c0018,0x1c00180001c0007,0x3a000381c3000,0x743c1d120743a0c,0x743a190e8303a0c,0x1c0e1d000001819,0x1c26000381c3c00,0x800007038a00007,0x1c0e00060640e19,0x78480e038000e07,0x903207038643c24,0x1c32130f0000189,0x645000000803207,0x740018038000007,0x4c3c000e8380023,0x30a0e000781c00,0x64000e070641c0e,0x320007000200e,0x1e00070001c0e,0x783a48080401c00,0x74321d92074401d,0x183a0607000321d,0x740000c50740164,0x783c190f1203c48,0x7c0c1e030380019,0x7800000f9203c00,0x38001907038338b,0x801c001001b1806,0x380c19006340000,0x1c19070003206,0x1c018e07838000f,0x744619118743207,0x643c130c84c3c19,0x303218bc0670c18,0x8830190c040320c,0x4943a200e8783a1f,0x771e190e874321d,0x643c1f0f0803b90,0x7c3d910f8643c1e,0x8032180c067241e,0x6431950ce504193,0xc07038032c18,0x180006000180006,0x180e00030000c00,0x2060e038000007,0x1c00e20380030e2,0x600e000381c0018,0xe077181c0e00,0x388480e000000007,0x38dc40c71031c4e4,0xc060038dc4e2,0x1c0ee372091c824,0x1dc6000301800e3,0x603001c607,0xc06]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_10 : List (List Nat) := [[w47,w50,w103,w119,w150,w179,w209],[w47,w103,w119,w150,w179,w209,w221,w235],[w97,w103,w119,w150,w179,w209,w221,w234],[w97,w103,w119,w150,w179,w209,w221],[w34,w103,w119,w179,w209,w221,w234],[w34,w103,w119,w179,w209,w221],[w103,w119,w150,w179,w209,w220,w221,w234],[w21,w103,w119,w150,w179,w209,w221,w234],[w103,w119,w150,w179,w209,w234,w235],[w23,w103,w119,w150,w179,w209,w221,w234],[w23,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w234,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_10 : LevelN true n108_T 8 n108_d8_10 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0xe00070000e00,0x1c00184981c000e,0x1c0007038003093,0x4807038003007,0x600e07000600e07,0x3800930001c0e98,0x12c008181c1c00,0x1c000e00038000e,0x703a60000e,0x24c18934b24c4893,0x1d309349a61260c,0xe00038000e00,0x1c0e07038000e98,0x1c0e984b0912c24,0x3940c980381d3098,0x181a06030185206,0xb45a050180c0c08,0x240c00030180c06,0x181203000600606,0xb42c060365c3006,0x1b1806030145a06,0x184800030000c06,0x144206108180c1f,0x180a00000000c00,0x1c0000030180a06,0x8c0e29000400029,0xa73029120a42629,0x207148600e20,0x1c0c0106018520c,0xa414291488c0029,0x185201148002000,0x522913018020c,0x31d02902000020c,0x45201c5030196e,0xa4202906040520c,0x85268148082029,0x4052290866452e9,0xa45210cd0a452d6,0x4039c148a73610,0x100204008100801,0x28080102004200c,0x80801058080801,0x10021502010020a,0x41e04020041a04,0x100804008240804,0x28080402004180c,0x40801060100201,0x100202008080204,0x40801020040801,0x100804008300804,0x41801010041801,0xa4020c00830020c,0x9d20206030020c,0xa404e9013a404e9,0x433cd6ceb582002,0x405229080405229,0x2667149dcee29,0x4c26130999da400,0x1826000984c2613,0x4c2613001dc0c13,0x19c00d2000a49626,0x1dc5277149dc52d2,0x18ee0613800ee29,0x2c0199149dc0026,0x5bc0067058a44c00,0x19c0013338002667,0x1dc00d23b8031600,0x349a40013b482600,0x184e00d02033e80,0x344c27000980c26,0x34226068004c00,0x9c0026030980c27,0x984200078004226,0x2c160b3b9dc000f,0x3416770584c160b,0x2c420b1082c1a0b,0x2cee136902c2613,0x841726058341677,0x2da40b6902c1e0b,0x3c1e21069dc260d,0x4da4770984cee21,0x344e0d108341e0d,0x60660f1083c42d2,0xa431a20c0a4a653,0x14eca53240303023,0x134e4720b4542d9d,0x1818038381c4d,0xb49a2dd18600007,0x174304d269209a18,0x6026240c0483024,0x12010723e9c8fa13,0x801f9f068201a61,0xb490070381c3007,0x340614100345a20,0x1c80e180c6974803,0x141fa7d3014e407,0xb420000c03c300f,0x5a26030603006,0x3c0003d4ea03018,0xb41e18018980018,0x1c9a290388c0e2d,0x1c0e0e00134000e,0x1c0e18038900e13,0xb44c060381c002d,0x1c06100001c0e06,0x240003130000e09,0x741c1d0e8504007,0x782d160b6783b66,0x1345a190c9349a07,0x17c9a4d071340e2d,0x3b4101e768781c07,0x1c43a0068201aed,0xb4402d0701c4007,0x640e1901834060d,0x1c0a070481c0a07,0x400c2d168b42820,0x1805260148405a06,0xa4c029300b45a29,0x6a85229030185260,0xb44629130b4462d,0xb45a06138b44e06,0x18502d168945a25,0xb42010036300c2d,0xb40e2d130b44c07,0x2d45a2d106ac4c28,0x184c265a8816aab,0x484c24130996a06,0x9826b5120b4262d,0x344c2d100b44013,0xb44c2d068185a26,0x984c06030982010,0x604c07168605a07,0xb44c2d060981806,0x8c4629068980c07,0x9a000601c9a29,0x4813098900e0e,0x5a070c0600e00,0x1c0c2d060184c10,0x3bc1a26100400020,0x3604cd8218a452ef,0x8a456c099b19a,0xb71a2800136e04d,0x1349a432690c5a4d,0x2c44c08580996043,0x9749a1132c010b0,0x980c26130185a20,0x4c260000c402d,0x980a20130988626,0x3600803168b44005,0x1c0604d6028060a,0xc0e2d0700c202d,0x28100b0182c100a,0x3c0a09018984c03,0x1341c03048141e03,0x809a07018301825,0x360102d6c3605a0d,0x49c06031288010b0,0x3609a05103600ad8,0xb4102d580b49aef,0x805a251680c5003,0x1345a25130b40a2d,0x2c010080180c1043,0x149a08580200a08,0x809a03128174a03,0x140626101344c03,0x182006039340a26,0xa4fa72390a43007,0x1ce472039885262,0x1b5a0e148180c29,0x180e23070600c18,0x800c07031c80e72,0x1c0c0e038183007,0x1c0c0e070181c06,0x180e060c018180e,0x1c8fa723eeb81c18,0x184c7d039c8e407,0x600c2439098e406,0x1c8e407099c84806,0x801c26030184c07,0x1c400e0c0183006,0x60e409030184c09,0x301c0c030603072,0x240e06038183006]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_11 : List (List Nat) := [[w7,w103,w119,w150,w179,w209,w234],[w103,w119,w150,w179,w207,w209,w221,w234],[w103,w119,w150,w179,w207,w209,w221],[w13,w103,w119,w150,w179,w209,w221,w234],[w97,w103,w119,w150,w179,w209,w234],[w1,w103,w119,w150,w179,w209,w234],[w103,w119,w149,w179,w209,w234],[w34,w103,w119,w179,w209,w234],[w103,w119,w150,w179,w209,w220,w234],[w21,w103,w119,w150,w179,w209,w234],[w103,w119,w150,w179,w209,w234,w237],[w23,w103,w119,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_11 : LevelN true n108_T 8 n108_d8_11 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x740e06118740e06,0x6c00e070301c0daf,0x1c0c07038180e06,0x1c0e060984c0e07,0x6c40e07030484807,0x1c0e191001c0e06,0x1c0c18038180e06,0x740c07060300e06,0x743c1d148743a06,0x743a190e8a43a29,0x180e1d030185219,0x5c40c070301c0e1e,0x1c0c190c8180e07,0x78900e038183206,0x1203207038643c48,0x1c32260f0180c26,0x644c06030983207,0x980e070301c0c07,0x1c0e291181c3a1d,0x5b361d130741c29,0x1c0f72038782c26,0x383200038001c19,0x1c0e0e0c8000019,0x1c1c07070380e07,0x784c1e0701c4813,0x98424810a084c48,0x1f4c07106c80e21,0x980a20070984c0e,0x1c0e000c8000005,0xe07030641806,0x180e19078600e18,0xe07038183226,0x1c0e07048000a26,0x582c160b0582c16,0x100a16028142c16,0x141205020241409,0x582c050b0241209,0x1c0e070381c2c16,0x1c12090281c0a05,0x1c1205048140e09,0x1c0e07038240a09,0x144205028840e07,0x240a0a0482c1209,0x844221028241205,0x340bb3028240a21,0x140ba7028141205,0x240a05070141c09,0x301c09048240a09,0x240a0f048241205,0xa41209048141c09,0x6d052180c0304618,0x1c1c00080003007,0x8030240c04c480e,0x600072000004018,0x1c0e06038300c18,0x61e0090381c0e00,0x6716426591205229,0x604072392c84cb2,0x380f8e07000000e,0x1f41c0e240383007,0x3cc248309c8fa72,0x1204018078981e61,0x804c260a1204c26,0x980c070c018e407,0xe0f0003c0e72,0x418260081c0e26,0x300222066d40207,0x3a448011181c4601,0x8002243404c0213,0x440d63c0076fb6,0x1f7218008637007,0x3046010088c4629,0x8c0223008300308,0x44601118044601,0x418231488c0223,0x6ce0c0088c5226,0x30037306004180c,0x63c180106030020c,0x3a4d0e96b040180c,0xa77468749a1d268,0x6f5adbc6b6edd229,0xa453bfdf0a452d6,0x3020000609803c0,0x4c2626288900010,0x2424130982600,0x804c26007044c26,0x9830000c0980e00,0x8c00011188c0007,0x8c02230088c0200,0x44729008304601,0x98020c118044753,0x20c118a44600,0x5d00001000300368,0x4000c008001801,0x144f410060032000,0x98a25c28970a25c,0x708f426288000026,0x984c000009b867a,0x1fa167e120980000,0x2bc48123f0923824,0x1fab87eaa1fa547e,0x4848243f098fdba,0x92eaad120902424,0x6244983c10915f7f,0x9024242592c9791,0x4c26121204848af,0x995fc557f115e13,0x4f90261371f8c26,0x4c26133b84cee77,0x4c26130984cee13,0x1dc24130984c2613,0x1dd00133b9de1877,0x6ecef5d3bd54ef2b,0x1deec133b9dc4c77,0x4cee13099dc2613,0x20392801384c2792,0x9b99cb1309901ca,0xb4310d0c0b79a26,0xb4407d391c8fa18,0x1c8e4072994c5a53,0x605bcf0c7383007,0x6f0181811860302d,0xb4e4721694f8453,0x605a20168b4fa72,0x600e2d038605a2d,0xb4302d060600e2d,0x6031d00c0605a07,0x1c80e72168b4fa48,0x6048722e81ce418,0x4ce424168605a12,0x1c8fa72e21f42618,0xb43072038800fc9,0xb440200381c5a07,0x1c3018397445a20,0x74c30183901ce5d2,0xb4302d13060302d,0x803a071688c3a07,0xb40e2d0601c322d,0x1c5a0716de00e19,0xb44807038b42607,0x1c5a07038643007,0xb44007038b44c07,0x75da1d1681c3a1d,0x643a2d168803a1e,0x77861dde8643a1d,0xb40e07168780e2d,0x645a2d038b4402d,0x380e070c8645a07,0x17c0e190f0b45a20,0x3b43dc57681c3207,0x1c0e2d03867941e,0x645a20168800e20,0x5a20038640e07,0xa4c029140b4010e,0x1805260168b45260,0xa45200000a4c029,0x8c52260008c01d4,0xb4002816dac002d,0xa05a00128b44a00,0x99a000c98005a00,0xb45a20d58985000,0x984cb5102d552b5,0x984826132d40000,0x4d6a240004c0012,0x985a20168802626,0xb44c2d130004c20,0x984c00000984c25,0x604c07000600007,0x8db078168984c00,0x1c4a2deb754462d,0x402043168885a0c,0xb426b0120b40e2d,0xb44c26168916213,0x1fae18168604007,0x3621ed8168804020,0x81b0b06c2c4502d,0x362acd8960b45a25,0xb5b0266c6f9b020,0xb45ab0140b6d8b0,0x945a2516ddc4a28,0x10f282816880502d,0x2c5602d168808643,0x9961c658ac040b0,0x9441d11688396b0,0x804c2616880402d,0x201309bb026]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_12 : List (List Nat) := [[w103,w119,w150,w179,w207,w209,w234],[w103,w119,w150,w179,w209,w234,w239],[w2,w103,w119,w150,w179,w209,w234],[w13,w103,w119,w150,w179,w209,w234],[w103,w119,w150,w179,w205,w209,w221],[w50,w103,w119,w150,w179,w209,w220],[w21,w50,w103,w119,w150,w179,w209],[w89,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w203,w209,w221],[w94,w103,w119,w150,w179,w209,w221],[w82,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w184,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_12 : LevelN true n108_T 8 n108_d8_12 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x2083a1d038743a07,0x765a1d100743c1d,0x67b21d118740e19,0x66bc1d0e81c3207,0x780e070e8983bbf,0x1ef2070381c0e07,0x1c1819038640e07,0x4032070c81c0e07,0x1c32070381c3219,0x78400e0381f2a19,0x1c2607038643c82,0x640e070c81c3224,0x67981e1307b8e82,0x1c322003f680e07,0x800e1903f480e19,0x1c0e070cf604c26,0x1c32260381c3007,0x1c01100001c0e07,0x188527d391c85218,0xa40e723901cc429,0x6001db148a40000,0x1c80007118a43000,0x1c400003800e407,0xe000c01c0018,0x603000240600018,0x1c80e723e9c8fbae,0x1c80000131f40e72,0x6000120c090e426,0x1c2618099c84800,0x9800001301ce472,0x6030000c0004018,0x1c80e001301c0e20,0x1c0e000c060e418,0x740e00118740e00,0x1c01b00381c01dc,0x1c0e000984c0e07,0x1c0e07000484807,0x800e0703803bddd,0x600e000381c3225,0xa43a1d000740007,0x74521d148743c1d,0x290c8743a19,0xe070f0000e1d,0x64000703de80007,0x1c00190001c0019,0x1c321e0f878400e,0x780000130983207,0x4c190381c3226,0x1c0e00038644c00,0x8c30180c1c84c07,0x783be180c060e40c,0x1c844180c0600e07,0x90e40c038600e18,0x1c848720c1c82672,0x803018390803018,0x1c0e07038603072,0x1c8fa18038622218,0x1d642059080fa72,0x2cb80070c1c8e557,0x1c80e723901d6426,0x603007100600e7d,0x600e070c01c3007,0x1c8fa480c0632c18,0x1f40e723901ce47d,0x1c80fcd391f4e5c8,0x984c201001ce418,0x1c0e183901c0e20,0x582c16000002c26,0x2c05028582c16,0x240004048281204,0x582c00028241205,0xe00038000e00,0xe00048000005,0x240009028240007,0x7000000007,0x240021028144207,0x141200050241609,0x4221000141209,0x1a050c0141200,0x140005028140a09,0x24000904814000e,0x1e00048001c00,0x14c9a00048141c09,0x2e89a1824060664d,0x1349a2d16935704d,0x605a0e2681c9aba,0x60302d241341c2d,0xb566b85d2e9702d,0x2e974072994c5a53,0x605be20c7843007,0xb4181842860302d,0xb45a2d16ae05aba,0xb40e2d038b40e2d,0xb570181681c5a18,0x1d74185d01d742d,0x605a120c091745d,0x1c261809ae8482d,0xb40e2d0c2e80eb3,0x1c5a180c2e80e07,0xb41c4d038b41c4d,0x2cd260716a152607,0xb40e2d038b40e2d,0x1c5a130381c5a07,0x1d3018038b44807,0x380e0e26a4c9a07,0xb49a0e26a589a07,0xb5304d039349a2d,0x24d2c93240b40e93,0x24d2698498b45ab3,0xb45a071681c5a98,0x121302d038b45a2d,0x1cbe074c2585a2d,0x1c0e2d03a600e98,0x100204020040eb3,0x41601020041601,0x2804040082c0404,0x100801058100801,0x10020b02010020a,0x41604020041204,0x402010082c0804,0x404040082c0401,0x100204020041604,0x40801058100204,0x4c02020082c0204,0x44201078041a01,0x2c04137c0042629,0x81602058081602,0x841a0f0682c040b,0x841e217c034520d,0x2c160b0b02c2c0f,0x14160502858160b,0x240a04048281204,0x581616028241205,0x140e070582c0e0b,0x240e09048140e05,0x141209028240a07,0x340e070381c0e07,0x240a21058140a2c,0x241409098241609,0x24120b048141205,0x2c420b108240a09,0x141a05078141205,0x240a05078140a09,0x241205028340a0d,0x241205078241205,0x100209028240a0f,0x10020b008100204,0x2c0802020041601,0x41404010100213,0x2c08040082c0804,0x100801058100801,0x10020b020100209,0x10020b008041604,0x10020b020080201,0x100204020040802,0x10080105810020b,0x408040082c0801,0x34021300808020b,0x4c52010b0041e01,0x2c040b0104d0e01,0x81602058081602,0xa41a160683c2c0b,0x41e16078590e0d,0x41601020040804,0x2c04040082c0204,0x100801050080801,0x10020b02010020b,0x41204020041404,0x2c08040082c0804,0x2c0401008040201,0x100204008080801,0x41204008100801,0x8020b008100204,0x42c01068042601,0x4c1c01098a40209,0x81602058081602,0x58120b0102c0409,0x241c0d148341216,0xb4260b168581216,0x2c060d0402c1608,0x2806040682c1603,0x5816050502c0803,0x2c5a4d1382c9a05,0x1c0603038b4102d,0x1c06610181c5a2d,0xb40a2d038b41a2d,0x341013268b42613,0x201a0b0400c1603,0x2014030580c1a0a,0x201a0b0404c1a0b,0xc9a08058200a61,0xc0a03048141209,0x240a032680c9a09,0x1341203068141e03,0x38060d26984060d,0x268141e05]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_13 : List (List Nat) := [[w30,w103,w119,w150,w179,w220,w221],[w21,w30,w103,w119,w150,w179,w221],[w95,w103,w119,w150,w179,w209,w221],[w95,w119,w150,w179,w209,w221],[w71,w119,w150,w179,w209,w221],[w49,w103,w119,w150,w179,w209,w221],[w32,w103,w119,w179,w209,w221],[w9,w103,w119,w150,w179,w209,w221],[w0,w103,w119,w150,w179,w209,w221],[w99,w103,w119,w150,w179,w209,w221],[w53,w103,w119,w150,w179,w209,w221],[w35,w103,w119,w179,w209,w221,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_13 : LevelN true n108_T 8 n108_d8_13 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x140e051c0147005,0x201a05068347007,0x141e0d028340a08,0xe0ba38038340a0d,0xe0100d040e07008,0x7901fe3078e07008,0xe01c0f1c03c1008,0x1c10381c02070c5,0x3c1008038341008,0x20ba0e03974ba07,0x28100d04020100d,0x34100a04021f40f,0x2412081c0207008,0x3c100f04034100d,0x202809048141008,0x201209040240a09,0x201208048202c09,0x281208040241009,0x241009040341208,0x141205048141205,0x201205068241209,0x240a0d048141009,0x21f6167d8581205,0x3ec10080b021f6fb,0x3edf6087d859f616,0x1c0e07040200e08,0x201a080381c0e07,0x3ec10fb040341008,0x10080104034100d,0x40801f28040801,0x10020b010100207,0x540804020041402,0x41404020100215,0x2408040083c0804,0x100801130100801,0x10031300810020e,0x41e02020043001,0x100804009840404,0x542a04020100215,0x100801078100801,0x10035f020100214,0x40401078049004,0x58020f008b00214,0xbc23300f385201,0x8280f0103c040f,0x581e020780bc616,0xcc5229198581e0f,0x13cc04078581e16,0x5408610203c0818,0x101e040a8540815,0x3cc2480279c0814,0x6028180a060c20f,0x639fa20c0601e0f,0x3c1e6107987c448,0x3cc3e40783c280f,0x120280f078501e61,0x3c900f241202814,0x28140a0c028220a,0x58141105044140a,0x28220a088282c0a,0x30300c0c028160b,0x3018180b03c1e16,0x2c140b050301818,0x28160a05828160a,0x4020160783c2c0b,0x1e16078582010,0x105a0a000285a04,0x2c5a0a0003c1e00,0xb41a00050b41600,0x240007168240018,0x122d068001e2d,0x38002600060000e,0x3c1e6116800002d,0x3c0e53168b42861,0xb40006030000e0f,0xb42800168005a00,0x3c5a0f000b40018,0x3a1a30c0000000,0x3c5a2d308600018,0x180c000383c1e07,0xb4002d078b40e00,0x2c0006030000006,0x18416610582c160b,0x2c420b0682c1a0b,0x2c3061059841621,0x841614058341613,0x2c4e0b1382c1e0b,0x3c1e2106860260d,0x4c26180984c3021,0x344e0d108341e0d,0x100c0f1083c4227,0x18084d05018144d,0x1c0c26031200c07,0x1341606059341406,0x240c48268340c0a,0x181e4d048181a4d,0xa41e0f030249a0d,0x1841e0f1499c0c06,0x3c1e0e199349a29,0x18ce4d030189a0e,0x380c4d0319c0c0f,0x184c06030181e06,0x3c1e4d269849006,0x1340c062683c1e0f,0x980c4d2683c9a0e,0x181e06269209a06,0xc14090200c1e4d,0x1c5a09018101209,0x201203038b41203,0x2410090184c1609,0x240a480480c240a,0x180c2d070240c09,0xc2c080b058102d,0x1340a09048142c03,0x185a06169340c06,0xb40c2d1680c062d,0x1c0c2d038185a06,0x2012080400c0608,0xc0a4d030181005,0x140606019340605,0x40804009340c06,0x1c020400fa00204,0x80801058080801,0x10021002010020a,0x41e04020041404,0x400804008240804,0x40201050100801,0x100202008080201,0x100801020100210,0x42004008400801,0x40401770040804,0x65c02ff008b002ab,0x8201000ea85201,0x3b804ee013b804ee,0xb1fe2c080085202,0xa42010148a420ff,0x142d020002029,0x4c26000105a0a,0x285a0b0002c5a0a,0xb41c00080b41a00,0x3c000f168240007,0x180e55800122d,0xb40e0006acc0026,0x1816a60558b40000,0x2ccc158300b45ab3,0x5a00030180060,0x2ac5aab000b4002d,0x168005a00,0x2ac0026006ac4c28,0x2cd6aab5a8b45ab3,0xb566000301800b5,0x2cc0c2d598005ab3,0x201a00030180000,0x205a06030b4100d,0x201a08028200603,0x984e08040180c4d,0xc1a2d030185b00,0x1340a29370141a03,0x2c06ab149340c06,0xc062d058a44c03,0x185a06168185a2d,0xc262d138185a26,0xc0aab1684c0626,0x340c6e069340605,0x180a6e3700cdc03,0xc1e03108149a06,0x1a0d0303c0a21]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8_14 : List (List Nat) := [[w35,w103,w119,w179,w209,w221],[w103,w119,w150,w179,w208,w209,w221],[w101,w103,w119,w150,w179,w209,w221],[w54,w103,w119,w150,w179,w209,w221],[w96,w103,w119,w150,w179,w209,w221],[w103,w119,w120,w150,w179,w209,w221],[w7,w103,w119,w151,w179,w209,w221],[w103,w119,w151,w179,w209,w221],[w103,w119,w150,w179,w182,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_14 : LevelN true n108_T 8 n108_d8_14 :=
  levelStep_fast (nl := 232) (nx := n108_x7) (hintWords 512 7 [0x2c260b0582c160b,0x84160d058341613,0x4cdc0b0982c420b,0x2e020b0682c260b,0x1b8166e0583c1621,0x3c420d0984c1a0b,0x1b82613099b8420f,0x9c1a210683c1a13,0x581e2107884dc0d,0x582c160b0582c16,0x2408050b0140a16,0x240a0902810120a,0x582c16028581209,0x140e070381c0e16,0x240e09048140e05,0x141209028240a07,0x840e070381c0e07,0x2c1209028840a05,0x241205048141409,0x240a21108844205,0x141205068142005,0x141c09028142805,0x240a09048140a0e,0x141e09048141c09,0x100209048141c09,0x1003e9008100204,0x41602020040e01,0x540804008280404,0x100801068100801,0x10020902010020f,0x41404020041c04,0x80201020042001,0x100204020040401,0x100801078100210,0x40804008380801,0x50021400808020f,0x6b41c010b0041e01,0x3c040f010381c01,0x81e020b0081e02,0x381c160783c2c0f,0x1e16078581c0e,0x101c0a000281c04,0x2c1e0a0003c1e00,0x381a00050381600,0x24000d070380018,0x1207078001e0f,0x1c000e000301c0e,0x1c00000381c0009,0x50c4143083c1e61,0x1800070783c0e62,0x1c00070001c0006,0x1c1e00038000e00,0x6b81c1800000000f,0x1841e61070001c00,0x1800070783c0e0f,0xe0f0781c0006,0x180c07000000c06,0x100204020040007,0x42c01020042c01,0x2804040082c0404,0x1008010b0100801,0x10020a020100216,0x42c04020041204,0x40201008280804,0x40801010040401,0x240801020100204,0x40804008580801,0x3fc037b008080221,0x6bc5201048042c01,0x840421010401c01,0x84202048082c02,0xa41c090b0581221,0x1c2c090b0241c29,0x280004038580000,0x842c48050580800,0x581216970596616,0x6030001216,0x1c00070001c1209,0x1c0009048000e00,0x6c09007000001200,0x1407038000e00,0x1c0e0a0002c0e0b,0x241a000381c9000,0x2400070381c0009,0x1c000f038000e00,0x1204248060380e00,0x1800090381c1221,0x1207038240006,0x180e06000000c06,0x181609048180e00,0x1c0c09030581209,0x841209038181206,0x240c48028240d02,0x240c09048141a05,0x582c16030182c0f,0x142c05028582c16,0x580c060b0141209,0x140c070301c0c07,0x180c06048180a06,0x140a21038180c07,0x184205048240a21,0x380a05028144206,0x240c09028140c06,0x2c260b038381209,0x4bc160d0582c160b,0x2c1c090b02c120b,0x1c260b0581c1687,0x240e07048340e13,0x34260e0384c2607,0x24420b0482c1a0b,0x341e090584c160e,0x3c120e0689c1a09,0x205b190b0b41e09,0xc2c030a0204216,0xc1403021202c16,0x142c16028282c04,0xb4422d268cc2c4d,0xb40e030181c5a08,0xb40e032400c0e2d,0x1205a051681c5bea,0xc0608241345bb1,0x28060b018281008,0x200a08108201608,0x141209019341021,0xc9a09018140609,0xc1205019209a48,0x349a09018340a0f,0x141c03241341e03,0x1340a0e]) n108_cfg n108_l7 n108_len7 rfl (by decide +kernel)
def n108_d8 : List (List Nat) := (((n108_d8_0 ++ (n108_d8_1 ++ n108_d8_2)) ++ ((n108_d8_3 ++ n108_d8_4) ++ (n108_d8_5 ++ n108_d8_6))) ++ (((n108_d8_7 ++ n108_d8_8) ++ (n108_d8_9 ++ n108_d8_10)) ++ ((n108_d8_11 ++ n108_d8_12) ++ (n108_d8_13 ++ n108_d8_14))))
theorem n108_l8 : LevelN true n108_T 8 n108_d8 := (LevelN_append (LevelN_append (LevelN_append n108_l8_0 (LevelN_append n108_l8_1 n108_l8_2)) (LevelN_append (LevelN_append n108_l8_3 n108_l8_4) (LevelN_append n108_l8_5 n108_l8_6))) (LevelN_append (LevelN_append (LevelN_append n108_l8_7 n108_l8_8) (LevelN_append n108_l8_9 n108_l8_10)) (LevelN_append (LevelN_append n108_l8_11 n108_l8_12) (LevelN_append n108_l8_13 n108_l8_14))))
def n108_x8 := toC16 n108_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len8 : 177 = n108_d8.length := by decide +kernel
def n108_d9_0 : List (List Nat) := [[w76,w103,w119,w150,w179,w209,w221],[w103,w119,w143,w150,w179,w209,w221],[w40,w103,w119,w150,w179,w209,w221],[w56,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w169,w179,w209,w221],[w25,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w196,w209,w221],[w15,w103,w119,w150,w179,w209,w221],[w90,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w212,w221],[w10,w103,w119,w150,w179,w209,w221],[w69,w103,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l9_0 : LevelN true n108_T 9 n108_d9_0 :=
  levelStep_fast (nl := 177) (nx := n108_x8) (hintWords 512 7 [0x102211038301804,0x4c480c0204c480c,0x301804140301804,0x300814038300814,0x41c180c060120c07,0x88200c060300908,0x440e0c020302211,0x102204120102204,0x440807020600811,0x1c48071201c2204,0x1c0e07038300e0c,0x90180c038301807,0x1c48180384c4813,0x603007080902624,0x600e10158a02007,0x44220c088443007,0x28141108828220a,0x424221105044140a,0x441416054282c0a,0x441811050441411,0x30180c0502c160a,0x301816060302c0c,0x30180c0642c200c,0x28260a08828240a,0x4302211050502211,0x58220a86858220a,0x441410088441414,0x28160a088282011,0x2c140b0502c140b,0x402c2c87058160a,0x402c100b0402010,0x102211088301804,0x301813020301812,0x302a04060302804,0x50080c0643c080c,0x10180c08010180c,0x44220c020301910,0x440811020302211,0x102311020302204,0x44080c088102312,0x30180c060302204,0x30180c06030180c,0x16c180c06030180c,0x4cb8132e04cb813,0x16e265b081702610,0x45820102dc542114,0x440e11088282117,0x44141305044140c,0x28501108828260a,0x502c11050502211,0x44220a8c058220a,0x442211054642011,0x44220a0881c4410,0x44140a050281811,0x282c0a0b028220a,0x2c160a050441411,0x1c2c0c038300e0a,0x468200c0601c2c07,0x28160a060301807,0x2c140b0502c140b,0x402c180c058160a,0x602c180b0402010,0x4c220a050441411,0x44220a08828220a,0x58141605044140d,0x2c140a08828220a,0x28220a06044140b,0x34180c068302211,0x30180c0b03c1e16,0x28221305030180c,0x2c1413058281669,0x28160a058481413,0x46c1a11050501a0b,0x58220a8e058220a,0x441410088441414,0x341e16088282011,0x3c2c10068401a16,0x300812098101e16,0x28180a09810260a,0x123a0a098102211,0x501413020501413,0x2820048f0282604,0x2808100504c0827,0x28220a098101404,0x101404050102611,0x28080a02028080a,0x30260d0502c160a,0x4c18210783c420d,0x28160a098401813,0x2c140b0502c140b,0x34420d07834160a,0x3c420f108401a27,0x28140c088441411,0x44281108828140a,0x582211050441411,0x44220a088282c0a,0x30140b058281410,0x44140c08830180c,0x30181606044220a,0x30180c060301816,0x28240a05828160a,0x2c1413050441411,0x44160a05828160a,0x5c591f0a0582215,0x4802c10080402016,0x44220a0a058220a,0x441410088441410,0x502a04080582016,0x302a04908b01804,0x488261516054080c,0x4424120a8b02604,0x10282c0a8102211,0x49058100248c5815,0x4242204080402a04,0x440811020462204,0x542211088442a04,0x4942204088102204,0xb01927060464c04,0x30280c160302e0c,0x4ac200c954a41928,0xb0282c160b0582c,0x50581016218212c,0x40202c0b840282c,0x102814020425a14,0x300f0f024b80e0c,0x126013978842404,0x500812094c44213,0x502a049acd26732,0x1022110485c2936,0x401d38024dc1c10,0x102d12024282c04,0x102c14020580816,0x500814088582816,0x4e809390b0102209,0x4ec0ea8038840e16,0x1c1207038242807,0x84293e0701e7b3c,0x24433f1082442a8,0x501221540841d40,0x241c14a08381214,0x28220a0c038120e,0x44141105028140a,0x2822160a0442c0a,0x441411088441411,0x30300a0582c140a,0x602c0f078581818,0x30301105044140c,0x28180c0c0301818,0x2c140b0502c140b,0x28220a08828240a,0x3c2c0b0502c1413,0x28220a0a0442c0f,0x402010080502211,0x3c2c0f0b0442816,0x282011088282011,0x581804818500811,0x50080c0b0500942,0x102416098102616,0x502c15020502c14,0x50c2c10020442216,0x102c04080582804,0x580816020580816,0x5822160a0102c04,0x1842c040b0102811,0x5030140c1841e0f,0x51688180b03c1e16,0x3cc20f30d182018,0x1868e16078501e16,0x581e0f0b03cc20f,0x581e16080502810,0x1c220908844140f,0x44120c03844120c,0x24240a08824260a,0x50221104d202211,0x401c1104c0c2209,0x441407080382209,0x28140a050281811,0x24220a088282811,0x3828110b0441411,0x2c140a08044220a,0x2418070601c140b,0x1c180c038240e07,0x24160a05828180e,0x2c140b05024140b,0x40200e048b02809,0xe04838120e]) n108_cfg n108_l8 n108_len8 rfl (by decide +kernel)
def n108_d9_1 : List (List Nat) := [[w103,w119,w150,w179,w209,w221,w232],[w4,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w175,w179,w209,w221],[w27,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w198,w209,w221],[w16,w103,w119,w150,w179,w209,w221],[w103,w118,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w213,w221],[w12,w103,w119,w150,w179,w209,w221],[w47,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w221,w234],[w103,w119,w150,w179,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l9_1 : LevelN true n108_T 9 n108_d9_1 :=
  levelStep_fast (nl := 177) (nx := n108_x8) (hintWords 512 7 [0x28140a050441411,0x2a4a1108828220a,0x44220a0b02a7216,0x28220a088442011,0x30140b058282211,0x58180c0b030180c,0x44180c06030180c,0x30221105044140c,0x28160a05828160a,0x48140b0502c140b,0x58260a08828220a,0x402010080585949,0x44220a088282811,0x52c2c100b0402d4a,0x44281608828220a,0x300810080102210,0x10180c880102010,0x402013020402012,0x402a04080402804,0x500810084e00810,0x440811088442010,0x102204088102204,0x4e80811930102011,0x442004080440811,0x304e0c080442211,0x53418bf065301812,0x40194f080329c0c,0x9c24270909d7e10,0x2fc2010080404e12,0x402010085457f50,0x301624080402010,0x548160b0582c160b,0x34220b0982c220b,0x2c1e0b1082e4e0b,0x4c18240589c1627,0x4c262409890180b,0x3c1e2106890260d,0x92a6270984c4821,0x34180c0584c2613,0x2c42130583416cf,0x901624058484213,0x5501a13058501a0b,0x84260baa884260b,0x4c16101204c1614,0x341e0d0802c4e24,0x3c42270689c1a21,0x2c220b0602c1e21,0x2c180c038301611,0x2c500d0602c260c,0x500e0c058501a0c,0x30180bab01c180b,0x30180c05d5c4e0c,0x2c160c0581c4410,0x2c180b0682c160b,0x30160c0583c1607,0x30480c058300e0b,0x1c0e0d038300e13,0x5604e0c0601c0e07,0x34160d060301807,0x9c480b1082c0e0b,0x341e070982c480b,0x3c0e270689c1a07,0x2a4180c060301e07,0x302e0c0a030260c,0x302a28088305028,0x31a00c0a0327611,0x30260c09830194c,0x50281406030280c,0x30500c0a0302814,0x340500cad5645028,0xa050130b84c2828,0x2a42613090a02613,0x4d52136804c2813,0x5028140a030180c,0x505028680502e14,0x41a15b140502814,0x34020d0140a2b828,0x44180c03852ba14,0x301807060302207,0x1ebc13060901807,0x30181209830480c,0x300e14038300e17,0x580180c0601ebe07,0x88200c060300f61,0x301824038301807,0x600e0c060301824,0x1c180c060300e18,0x30180c038900e24,0x1c0e0703850180c,0x300f63b10301807,0x1c262409890180c,0x4c48131201c4818,0x502e14038603007,0x301218038600e43,0x1c2209060582216,0x584216120581816,0x582c090b0302c0c,0x300e16060581c09,0x590260c10830120c,0x242413060841809,0x50180c048a0180c,0x301c0c04c101809,0x40180e06026cd65,0x300e24038840e22,0x300e140601c1807,0x5a2ce0c0601c1809,0x904224060381807,0x841c09108841221,0x3812180c0244224,0x38120e048382828,0x3c1e61038301807,0x3c0e0c0a0302861,0x3c220fb481c0e0f,0x329a0c240440e14,0x1c28073081c1e07,0x1c18070a0300e14,0x5aed4070a4100e14,0x3cc20f30db09007,0x3c24070383c1e07,0x3cc213038501e13,0x1c0e0f0781c1e61,0x500e14078501e14,0x301807240502848,0x3c20070781c1e07,0x300e1007db40e14,0x302207b7044180c,0x1c180c03dbc180c,0x4c1e0c0384c1e0c,0x3018070a0301807,0x3018070a0300e14,0x30180c03dc6e00c,0x900e0c0601c4410,0x30180c060901e0f,0x30180c0383c1e07,0x300e240383c0e0c,0x1c18070601c1807,0x300e0c0601c280c,0x3c0e0f1203c480c,0x1c1e24078900e0f,0x12028142401c1e0f,0x5a1e090781c1e07,0x500f720b0441211,0x4c1213108481214,0x26e6180a0242421,0x24180c04850315b,0x401d7504dd01c10,0x842c1f0b0302c07,0x581216940582816,0x1c2d4e0b0381216,0x500e280384c0e21,0x5018070a01c1809,0x5e80f79bc5deec07,0x24421f10852f60e,0x843e21070244221,0x52f80e048603009,0x30180e04838120e,0x4c1812080301810,0x32780c948304a0c,0x40180c110401944,0x44197ebe830194f,0x9c260c088322026,0x32b2280604c4e0c,0x5d8196ab38304b62,0x40180c080301978,0x942010080882022,0x4c24130904c2413,0x4024270984c4410,0x4c2612090482413,0x97017f0984c2426,0x60c4c22086084b81,0x982825110404a26,0x882185c20504d5c,0x6204410c389b0c26,0x531575130504d89,0x32160c06030180c,0x9418130604a340c,0x328a0c9e832540c,0x54c260c06630198b,0x32b4280604eb00c,0x5dc196bb40304b63,0x482625110884579,0x63424130904c2413,0x971e25c704c2413,0x653279212e444b90,0x32d95]) n108_cfg n108_l8 n108_len8 rfl (by decide +kernel)
def n108_d9_2 : List (List Nat) := [[w5,w103,w119,w150,w179,w209,w221],[w50,w103,w119,w150,w179,w209],[w103,w119,w150,w179,w204,w209,w221],[w103,w119,w150,w179,w209,w214,w221],[w30,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w220,w221],[w21,w103,w119,w150,w179,w209,w221],[w103,w119,w150,w179,w209,w221,w235],[w103,w119,w150,w179,w209,w221,w238],[w7,w103,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l9_2 : LevelN true n108_T 9 n108_d9_2 :=
  levelStep_fast (nl := 177) (nx := n108_x8) (hintWords 512 7 [0x302207088301807,0x901807060300e0c,0x300e13120300e13,0x1c280c0601c500c,0x65c0e0c038500e0c,0x30180782888180c,0x90180c120300e0c,0x60300706030180c,0x900e0c060301807,0xa01807120300e13,0x1c0e0c038301807,0x30180c0601ef407,0x1c262409890200c,0x4048131201c4818,0x984c10038603007,0x302018038600e10,0x4c210511088200c,0x404410110404e10,0x30180c060882022,0x4ac18b40604c1812,0x4c180ca30327c0c,0x31680c14030260c,0x4c24135a5ec196c,0x2d330b4098482612,0x2c160b0982c2799,0x2c162c05834160b,0x44161305844179a,0x9c16270583c1621,0x4c1a130582c260b,0x2c260b0604c1a13,0x841e0f1084c260c,0x3426130984c2613,0x2c260b098342813,0x504213058842613,0x5c1a0b0982c260b,0x9c1a210683c1a13,0x84260bcd8844e0d,0x4c16100984c1614,0x841e210802c4e13,0x2c160b0982c300f,0x50160d0902c1613,0x2c280f05cfc420b,0x2c260b0882f380b,0x2cc20b1382c4e11,0x60260d099841613,0x3030210783c420d,0x6026180602c260b,0x2c1a13098602613,0x502621058501a13,0x4c260b0982c2621,0x34260b3082c4e61,0x501a1410834280f,0x34280d0982c260b,0x8426141089c1a27,0x4c16100983c420f,0x2c26090802c4e13,0x30139d058441211,0x2c1807098242607,0x273c0d098242613,0x242413048501a13,0x401c130489c1c10,0x2c160b0584c1607,0x500120b9602c1a0b,0x9c160e04d1c2c0b,0x4c0e610582c0e0b,0x1c1207038241a07,0x501a130701c2613,0x2c26090982c1a0b,0x184160e0a04c4213,0x680120dcf83c120b,0x241e09070344e0d,0x3cc21889c38300f,0x50291f0a050c20f,0x68428140783c2814,0x502a0f0883f4414,0x122a1492468c2811,0x6028183083c1e61,0x3030180783c3014,0x6348180603c280f,0x3cc398240631f81,0x3c1e140783c1e61,0x4c1e120a0481f9f,0x1874a140983c280f,0x3c28140a03cc20f,0x12028140a0502814,0x1202814079202814,0x501e102403c900f,0x582a090803f4c48,0x3012140b0441211,0x241807ad8242807,0x5042130484c4212,0x242814048502814,0x401da7048501c10,0x842ced0b4502c07,0x5812160a0582816,0x1c2d510b0381216,0x500e1403bb40e21,0x64304070481c0e09,0x8428210a6641c07,0x3b4009108504209,0x50281404885da21,0x382814070502814,0x4542028070241c09,0x402810138415610,0x402014085042017,0x4421a8558402010,0x9c4eab088402a26,0x5050140b85c28ab,0x404d8313042f814,0x304d5c130315622,0x2ac4eab1385352ab,0x404e270809c2827,0x9826270904824ab,0x5029abd504c4e12,0x504c100a0402814,0x982010080402010,0x982826d62ac2026,0x6028141305029a7,0x1841e0f308622c10,0x3c1e0e080502014,0x6b41c0e080401c0e,0x184220e0a03c220f,0x5030140c1841e0f,0x6184c0e0703c1e0e,0x501e0c070881c18,0x1841e61d7038180f,0x3c1c0f0783c1e0f,0x3c260f0903c1e61,0x381e0f0704c1e14,0x3c280e070984c0e,0x501c14070501e14,0x401e10078501c10,0x5a70090a0881c10,0x3013af0b0441211,0x241807ba8276007,0x4c13b209ec44212,0x1202809090482421,0x4012142469c13b3,0x45c2c070a0501c10,0x582816108589016,0x3812160b0242d2d,0x1200e21038582016,0x1c0e090a01eba07,0x881c07c38980e09,0x844209109204248,0x1201221138841c09,0x241c26130381248,0x2014070501c10]) n108_cfg n108_l8 n108_len8 rfl (by decide +kernel)
def n108_d9 : List (List Nat) := (n108_d9_0 ++ (n108_d9_1 ++ n108_d9_2))
theorem n108_l9 : LevelN true n108_T 9 n108_d9 := (LevelN_append n108_l9_0 (LevelN_append n108_l9_1 n108_l9_2))
def n108_x9 := toC16 n108_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len9 : 34 = n108_d9.length := by decide +kernel
def n108_d10_0 : List (List Nat) := [[w103,w119,w150,w179,w209,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l10_0 : LevelN true n108_T 10 n108_d10_0 :=
  levelStep_fast (nl := 34) (nx := n108_x9) (hintWords 512 7 [0x4220e12834160903,0x4321617854242e12,0x4845108788a1d0d,0x5e29130b84a2511,0x46a32228c45e2d15,0x5c251d0bc70451b,0x4824228f84a3c12,0x48845210bc802e22,0x4524918884417]) n108_cfg n108_l9 n108_len9 rfl (by decide +kernel)
def n108_d10 : List (List Nat) := n108_d10_0
theorem n108_l10 : LevelN true n108_T 10 n108_d10 := n108_l10_0
def n108_x10 := toC16 n108_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len10 : 1 = n108_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_L : LowN true n108_R n108_T 11 :=
  lowSearch n108_B n108_l10 (by decide +kernel)


def raw : Nat := 18423082587197657395
def wit : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n108_T) (V := 13) (p0 := 0) (p1 := 32) (p2 := 48) (p3 := 50)
    (by decide +kernel) (by decide +kernel) n108_B n108_L h hlt

end PEqualNP.Outside.V_meta_127796__k13

theorem PEqualNP.Outside.V_meta_127796__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423082587197657395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423082587197657395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127796__k13.upper, PEqualNP.Outside.V_meta_127796__k13.lower⟩
