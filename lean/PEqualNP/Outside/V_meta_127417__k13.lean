import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127417__k13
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
def w0:=0xff00ff00ff00ff00
def w1:=0xaaaaaaaaaaaaaaaa
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xcccccccccccccccc
def w4:=0xffff0000ffff0000
def w5:=0xffffffff00000000
def w6:=0xff000000ff00
def w7:=0xc0c0c0c0c0c0c0c0
def w8:=0x3030303030303030
def w9:=0xaaaaaaaa00000000
def w10:=0xf0f0f0f000000000
def w11:=0xa0a0a0a0a0a0a0a0
def w12:=0xf000f000f000f000
def w13:=0xf000f000f000f0
def w14:=0x2a2a2a2a2a2a2a2a
def w15:=0xcccccccc00000000
def w16:=0xaaaaaaaa
def w17:=0xc0f0c0f0c0f0c0f0
def w18:=0xff00ff0000000000
def w19:=0x2222222222222222
def w20:=0x3300330033003300
def w21:=0xf0f0f0f0
def w22:=0xf0f00000f0f00000
def w23:=0xffccffccffccffcc
def w24:=0x30303030f0f0f0f0
def w25:=0xff00ff00000000
def w26:=0xaaaa0000aaaa0000
def w27:=0xcccccccc
def w28:=0xaa00aa00aa00aa
def w29:=0xff000000ff000000
def w30:=0xff00ff00
def w31:=0x8888888888888888
def w32:=0xaa00aa00aa00aa00
def w33:=0xaaaaaaaa22222222
def w34:=0xaa00aa00aaaaaaaa
def w35:=0xcc00cc00cc00cc
def w36:=0x3333333300000000
def w37:=0x3f003f003f003f00
def w38:=0xcc00cc00cc00cc00
def w39:=0xaaaaaaaa00aa00aa
def w40:=0xf0f0f0f050505050
def w41:=0xffff00f0ffff00f0
def w42:=0xffff00ffffff0000
def w43:=0xffcc0000ffcc
def w44:=0xf000f0f0f0f0f0
def w45:=0xd5d5d5d500000000
def w46:=0xffccffcc00000000
def w47:=0xccffccff00000000
def w48:=0xffff00aaffff00aa
def w49:=0xffffffffff00ff00
def w50:=0xaaaa0000aaaa
def w51:=0xf0f0f000f0f0f0
def w52:=0xf000f00ff00ff00
def w53:=0x3030303000000000
def w54:=0xecececececececec
def w55:=0xaaa0aaa0aaa0aaa
def w56:=0x3f3f3f3f00000000
def w57:=0x4c4c4c4c4c4c4c4c
def w58:=0x5f005f005f005f00
def w59:=0xaa22aa22aa22aa22
def w60:=0xc0c0c0c000000000
def w61:=0xcfcfcfcf00000000
def w62:=0xeaeaeaeaeaeaeaea
def w63:=0xf0f0f0f0c0c0c0c0
def w64:=0xa0a0a0a0a0a0a0a
def w65:=0x55005500ff00ff00
def w66:=0xd0d0d0d0d0d0d0d0
def w67:=0xdddddddd00000000
def w68:=0xf050f050f050f050
def w69:=0xf0f000f0f0f000f0
def w70:=0xf0f0f0f000f000f0
def w71:=0xfcfcfcfccccccccc
def w72:=0xffffffffcccccccc
def w73:=0xffff0000ff00
def w74:=0xa0a0a0aaaaaaaaa
def w75:=0xc0c0c0c0c0c0c0c
def w76:=0x50505050f0f0f0f0
def w77:=0xa0a0a0a000000000
def w78:=0xaaaa00aaaaaa00aa
def w79:=0xc0c0c0c0f0f0f0f0
def w80:=0xc0f0c0f000000000
def w81:=0xeeeeeeeeeeeeeeee
def w82:=0xff30ff30ff30ff30
def w83:=0xffc0ffc0ffc0ffc0
def w84:=0xfff0fff0ff00ff00
def w85:=0xffff00ccffff00cc
def w86:=0xffffffff2a2a2a2a
def w87:=0xffffffffc0c0c0c0
def w88:=0xaa000000aa00
def w89:=0xf0000000f000
def w90:=0xf00ff000f00ff00
def w91:=0xfff0fff00000000
def w92:=0xc0c0c0c0eaeaeaea
def w93:=0xeaeaeaeac0c0c0c0
def w94:=0xeeeeeeeecccccccc
def w95:=0xff33ff3300000000
def w96:=0xff55ff5500000000
def w97:=0xffccffcccccccccc
def w98:=0xfff0ff00fff0ff00
def w99:=0xf0f00000f0f0
def w100:=0x30003000300030
def w101:=0xff000000ff0000
def w102:=0xc0c0c0ccccccccc
def w103:=0x5050505050505050
def w104:=0x5f5f00005f5f0000
def w105:=0xaaaaaaaa0a0a0a0a
def w106:=0xcfffcfff00000000
def w107:=0xf0f05050f0f05050
def w108:=0xf0f0f0f030303030
def w109:=0xf3f0f3f0f3f0f3f0
def w110:=0xf5550000f5550000
def w111:=0xfcccfcccfcccfccc
def w112:=0xffff2222ffff2222
def w113:=0xfff00000ff00
def w114:=0xf000f000000000
def w115:=0xccc0ccc0ccc0ccc
def w116:=0xfff00000fff0000
def w117:=0x2020202020202020
def w118:=0x20202020f0f0f0f0
def w119:=0x2a0a2a0aaaaaaaaa
def w120:=0x3000300030003000
def w121:=0x33003300ff00ff00
def w122:=0x3333333333003300
def w123:=0x3c3c3c3ccccccccc
def w124:=0x3f3f3f3f3f003f00
def w125:=0x5555000055550000
def w126:=0xaa88aa88aa88aa88
def w127:=0xbbaabbaa33003300
def w128:=0xc0c0c0c0ffc0ffc0
def w129:=0xc0f0c0f040504050
def w130:=0xcccc0000cccc0000
def w131:=0xcceecceecceeccee
def w132:=0xccffccffcccccccc
def w133:=0xcf00cf00cf00cf00
def w134:=0xf000f00000000000
def w135:=0xf000f000f0f0f0f0
def w136:=0xf030f030f030f030
def w137:=0xf0c0f0c0f0c0f0c0
def w138:=0xfafafafafafafafa
def w139:=0xffaaffaaff00ff00
def w140:=0xffc0ffc0c0c0c0c0
def w141:=0xffffa0a0ffffa0a0
def w142:=0xffffffff30303030
def w143:=0xffffffff33003300
def w144:=0xc0f0c0f0
def w145:=0xffccffcc
def w146:=0xff0000000000
def w147:=0xff2a0000ff2a
def w148:=0xff300000ff30
def w149:=0xffaa0000ff00
def w150:=0xffc00000ffc0
def w151:=0x300030f0f0f0f0
def w152:=0xf0000000f00000
def w153:=0xff00ffff00ff00
def w154:=0xa0aaaaa0a0aaaaa
def w155:=0x22222222aaaaaaaa
def w156:=0x22222222f2f2f2f2
def w157:=0x2a2a2a2aaaaaaaaa
def w158:=0x2a2a2a2aff2aff2a
def w159:=0x2aff2aff2a2a2a2a
def w160:=0x30003000f0f0f0f0
def w161:=0x33003300bbaabbaa
def w162:=0x3f003f00bfaabfaa
def w163:=0x4444444444444444
def w164:=0x44444444cccccccc
def w165:=0x50f050f050f050f0
def w166:=0x5500550055005500
def w167:=0x55005500dd00dd00
def w168:=0x5544554455445544
def w169:=0x5f005f00dfccdfcc
def w170:=0x7777777700000000
def w171:=0x80a080a080a080a0
def w172:=0x88aa88aa88aa88aa
def w173:=0x8a8a8a8a8a8a8a8a
def w174:=0xa0a00000a0a00000
def w175:=0xa0a0ffa0a0a0ffa0
def w176:=0xaa0aaa0aaaaaaaaa
def w177:=0xaa20aa20aa20aa20
def w178:=0xaaaaaaaa00220022
def w179:=0xaaaaaaaa20202020
def w180:=0xaaffaaffaaaaaaaa
def w181:=0xc0e0c0e0c0e0c0e0
def w182:=0xc0f0c0f0c0c0c0c0
def w183:=0xc0ffc0ff00000000
def w184:=0xc0ffc0ffc0c0c0c0
def w185:=0xcccc00cccccc00cc
def w186:=0xcccccccceeeeeeee
def w187:=0xccccccccffccffcc
def w188:=0xccccffccccccffcc
def w189:=0xd0d0d0d000000000
def w190:=0xd500d500d500d500
def w191:=0xdfccdfcc5f005f00
def w192:=0xdfdfdfdf00000000
def w193:=0xe0e0e0e0c0c0c0c0
def w194:=0xeecceecceecceecc
def w195:=0xf0000000f0000000
def w196:=0xf000f0f0f000f0f0
def w197:=0xf0f0f000f0f0f000
def w198:=0xf0f0f0f0f000f000
def w199:=0xf2f2f2f222222222
def w200:=0xfcfcfcfcfcfcfcfc
def w201:=0xff00ff000f000f00
def w202:=0xff00ff0055005500
def w203:=0xff0f0000ff0f0000
def w204:=0xff22ff22ff22ff22
def w205:=0xff2aff2aff2aff2a
def w206:=0xff30ff3000000000
def w207:=0xff33ff33ff00ff00
def w208:=0xff550000ff550000
def w209:=0xff88ff88ff88ff88
def w210:=0xffa0ffa0ffa0ffa0
def w211:=0xffc0ffc000000000
def w212:=0xffccffccff00ff00
def w213:=0xffcfffcf00000000
def w214:=0xffff0030ffff0030
def w215:=0xffff00f0ffff0000
def w216:=0xffff2020ffff2020
def w217:=0xfffff000fffff000
def w218:=0xffffff00ffffff00
def w219:=0xff00
def w220:=0x30303030
def w221:=0x330000003300
def w222:=0x55000000dd00
def w223:=0xaa00aaaaaaaa
def w224:=0xcc000000cc00
def w225:=0xcccc0000cccc
def w226:=0xdd000000dd00
def w227:=0xfccc0000fccc
def w228:=0xff000000ffaa
def w229:=0xff000000ffcc
def w230:=0xff000000fff0
def w231:=0xff220000ff22
def w232:=0xff330000ff00
def w233:=0xff880000ff88
def w234:=0xffa00000ffa0
def w235:=0xffaa0000ff22
def w236:=0xffcc0000ff00
def w237:=0x22002200220022
def w238:=0x33003300000000
def w239:=0xa000a000a000a0
def w240:=0xa000a0f0f0f0f0
def w241:=0xa0f0f000a0f0f0
def w242:=0xaa00aa00000000
def w243:=0xaa00aaaaaaaaaa
def w244:=0xaaaaaa00aaaaaa
def w245:=0xaaf0fa00aaf0fa
def w246:=0xc000c0f0f0f0f0
def w247:=0xcc00ccaaeeaaee
def w248:=0xcc00cccccccccc
def w249:=0xcc00ccf0fcf0fc
def w250:=0xcc00ccffccffcc
def w251:=0xff00ff00cc00cc
def w252:=0x202020202020202
def w253:=0xaaaaaaa0aaaaaaa
def w254:=0xf000f003f003f00
def w255:=0xf0c0f0cffccffcc
def w256:=0xff00ff0ff00ff00
def w257:=0xff0ff000ff0ff00
def w258:=0x20f020f020f020f0
def w259:=0x2200220022002200
def w260:=0x2222222200000000
def w261:=0x22222222ff22ff22
def w262:=0x2222aa222222aa22
def w263:=0x2222ff222222ff22
def w264:=0x22aa22aa22aa22aa
def w265:=0x30003000b0a0b0a0
def w266:=0x30303030ff00ff00
def w267:=0x30f030f030f030f0
def w268:=0x3232323232323232
def w269:=0x3300330000000000
def w270:=0x33003300f3f0f3f0
def w271:=0x3330333033003300
def w272:=0x3333000033330000
def w273:=0x3333222233332222
def w274:=0x3333ff3300000000
def w275:=0x33cc33cc33cc33cc
def w276:=0x33ff33ff00000000
def w277:=0x3b0a3b0abbaabbaa
def w278:=0x3f303f30ff00ff00
def w279:=0x40504050c0f0c0f0
def w280:=0x4c4cff4c4c4cff4c
def w281:=0x5050f0f05050f0f0
def w282:=0x5454545454545454
def w283:=0x55445544ffccffcc
def w284:=0x55ff55ff00000000
def w285:=0x5f5f5f5f00000000
def w286:=0x7070707070707070
def w287:=0x7700770077007700
def w288:=0x7f5f7f5f00000000
def w289:=0x80808080f0f0f0f0
def w290:=0x80a080a000000000
def w291:=0x80f080f080f080f0
def w292:=0x88888888aaaaaaaa
def w293:=0x8888aaaa8888aaaa
def w294:=0x88ff88ff00000000
def w295:=0xa000a000a000a000
def w296:=0xa0ffa0ff00000000
def w297:=0xaa00aa0000000000
def w298:=0xaa00aa0000aa00aa
def w299:=0xaa00aa00aa22aa22
def w300:=0xaa00aa00aaa0aaa0
def w301:=0xaa0aaa0aaa0aaa0a
def w302:=0xaa22aa2222222222
def w303:=0xaa88aa88aaaaaaaa
def w304:=0xaaaa00a0aaaa00a0
def w305:=0xaaaa0a0aaaaa0a0a
def w306:=0xaaaa2222aaaa2222
def w307:=0xaaaaaaaa2a0a2a0a
def w308:=0xaaaaaaaa88888888
def w309:=0xaaaaaaaaaa00aa00
def w310:=0xaaaaaaaaaaaa00aa
def w311:=0xaaeeaaee00cc00cc
def w312:=0xb0a0b0a030003000
def w313:=0xb3a0b3a033003300
def w314:=0xbfaabfaa3f003f00
def w315:=0xc000c000f0f0f0f0
def w316:=0xc0c0c0c0c0f0c0f0
def w317:=0xc0c0c0c0e0e0e0e0
def w318:=0xc0c0c0c0f0c0f0c0
def w319:=0xc0c0c0c0ff00ff00
def w320:=0xc0eac0eac0eac0ea
def w321:=0xc0f0c0f0f0f0f0f0
def w322:=0xcc00cc00ff00ff00
def w323:=0xcccc4444cccc4444
def w324:=0xccccccccfcfcfcfc
def w325:=0xcccceeeecccceeee
def w326:=0xccccffcc00000000
def w327:=0xcceeccee00000000
def w328:=0xccfcccfc00000000
def w329:=0xccfcccfcccfcccfc
def w330:=0xccff0000ccff0000
def w331:=0xcfcccfccffccffcc
def w332:=0xd0f0d0f0d0f0d0f0
def w333:=0xdcdcdcdcdcdcdcdc
def w334:=0xdd00dd00dd00dd00
def w335:=0xddccddccddccddcc
def w336:=0xddffddff00000000
def w337:=0xe0e0e0e0e0e0e0e0
def w338:=0xeaeaeaea00ea00ea
def w339:=0xeaeaeaeac0eac0ea
def w340:=0xeafaeafaaaaaaaaa
def w341:=0xecececec00000000
def w342:=0xeecceecc00000000
def w343:=0xf030f03000000000
def w344:=0xf0500000f0500000
def w345:=0xf0c0f0c000000000
def w346:=0xf0c0f0c0c0c0c0c0
def w347:=0xf0f03030f0f03030
def w348:=0xf0f0c0f0f0f0c0f0
def w349:=0xf0fa00aaf0fa00aa
def w350:=0xf0fcf0fc00cc00cc
def w351:=0xf300f300f300f300
def w352:=0xf3f0f3f033003300
def w353:=0xf3f3f3f3c0c0c0c0
def w354:=0xfaaaf000faaaf000
def w355:=0xfaaafaaafaaafaaa
def w356:=0xfcccfccc00000000
def w357:=0xff002200ff002200
def w358:=0xff005500ff005500
def w359:=0xff00ff0033003300
def w360:=0xff00ff00cc00cc00
def w361:=0xff00ff00ffaaffaa
def w362:=0xff00ff00ffccffcc
def w363:=0xff00ff00fff0fff0
def w364:=0xff0a0a0aff0a0a0a
def w365:=0xff0fff0f00000000
def w366:=0xff22ff2200000000
def w367:=0xff22ff2222222222
def w368:=0xff330000ff330000
def w369:=0xff5fff5f00000000
def w370:=0xff88ff8800000000
def w371:=0xffa0a0a0ffa0a0a0
def w372:=0xffa0ffa000000000
def w373:=0xffaaffaaff22ff22
def w374:=0xffaaffaaffaaffaa
def w375:=0xffcc0000ffcc0000
def w376:=0xffccffcc00cc00cc
def w377:=0xffccffcc0f0c0f0c
def w378:=0xffccffcc55445544
def w379:=0xffddffdd00000000
def w380:=0xffff0022ffff0022
def w381:=0xffff0033ffff0000
def w382:=0xffff00a0ffff00a0
def w383:=0xffff00aaffff0000
def w384:=0xffff00ff00000000
def w385:=0xffff00ffffff00cc
def w386:=0xffff0fffffff0000
def w387:=0xffff2200ffff2200
def w388:=0xffff2222ffff0000
def w389:=0xffff22aaffff22aa
def w390:=0xffffaaaaffffaaaa
def w391:=0xffffccccffffcccc
def w392:=0xffffccff00000000
def w393:=0xffffffff0000ff00
def w394:=0xffffffff22222222
def w395:=0xffffffff30003000

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2:=[[w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 182961526633267850
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,128,512]
def s1_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 4095 4 12 4096 68736258049 281474976710655 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2:=[[w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 628261734531467448
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,128,2048]
def s3_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_3:=[[w13,w1,w3,w2],[w31,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [0x2103]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 16918593107414149834
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s4_QM : List Nat := [1,4,16,32,256,1024,4096]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9851774511022115000
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,128,2048,32768]
def s5_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9851897656324454584
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(17361641481138401520,5,[4,3,1,0],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,7,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,6,8,9,10,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,128,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s6_QM : List Nat := [1,2,4,64,256,512,1024,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x5e0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 2893606913523066920
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32]
def s7_QM : List Nat := [1,2,4,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w64,w19],[w31,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w64,w1,w3],[w19,w1,w2],[w31,w1,w2],[w11,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x1100]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [786]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 7668058320836127338
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64]
def s8_QM : List Nat := [1,4,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_1:=[[w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2:=[[w75,w1,w3],[w8,w1,w2],[w1,w7],[w1,w7,w3],[w1,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 2 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 5 = s8_d_2.length := rfl
def s8_d_3:=[[w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 5) (nx := s8_x_2) (decHints s8_P 5 [0x10243]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 13744632839234567870
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,128]
def s9_QM : List Nat := [1,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 6 2 4 1365 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w163,w138],[w103,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w163,w1,w2],[w103,w1,w3],[w1,w3,w138],[w1,w81,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [0x1010]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x1203]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 13758143844278255342
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,15],[0,4,8,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,32768]
def s10_QM : List Nat := [1,16,256,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x8e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3182967604875373612
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32]
def s11_QM : List Nat := [1,2,16,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1:=[[w3,w337],[w333,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2:=[[w19,w3,w2],[w103,w3,w2],[w11,w3,w2],[w3,w81,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [1]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3:=[[w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x1203]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3233633873789201632
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[(0,1,2)]),(0,[(0,0,2)]),(1,[]),(3,[]),(0,[(0,0,1)]),(0,[(0,0,2),(0,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,128,1024,2048,8192]
def s12_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,8,9,4,5,10,6,7]]
def s12_d_3:=[[w8,w1,w38,w2],[w1,w7,w38,w2],[w1,w3,w133,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 3 [0xa22]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4:=[[w8,w1,w3,w2,w0],[w1,w7,w3,w2,w0],[w1,w38,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 21 [0x230e232590248120,0x451123]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 16 [0x8147751e065e0600,0x5e1]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 12604078830129950442
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,9,10,11,13,15],[0,2,4,8,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,32768]
def s13_QM : List Nat := [1,4,16,256,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 10374200039378030584
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s9_B s9_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,6,7,8,9,10,11,15],[0,1,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,32768]
def s14_QM : List Nat := [1,2,4,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [736]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 10014469530089851642
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s15_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16918030148870662856
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s16_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 10013906571546364664
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,6,7,9,11,15],[0,1,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,64,128,512,2048,32768]
def s17_QM : List Nat := [1,2,4,256,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 10014029235812366984
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (281470681808895,4,[0,3,2,1],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s18_B s11_B s11_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(1229782938247303441,4,[2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(281470681808895,4,[0,3,2,1],false),(11574427654092267680,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(12297641735351828480,4,[1,2,3],false),(3689292520605548544,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(7,[]),(0,[]),(6,[]),(1,[]),(8,[]),(4,[]),(5,[]),(9,[]),(10,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,21,22,23,25,27,31],[0,1,2,4,5,6,8,10,16,17,18,24,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728,2147483648]
def s18_QM : List Nat := [1,2,4,16,32,64,256,1024,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 11 11 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[2,0,1,4,3,6,5,9,7,8,11,12,14,15,13,16],[17,10,18]]
def s18_d_4:=[[w90,w1,w3,w12,w22],[w1,w3,w12,w22,w98]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [5]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 2 = s18_d_4.length := rfl
def s18_d_5:=[[w51,w1,w3,w2,w0,w4],[w90,w1,w3,w22,w2,w0],[w90,w1,w3,w2,w0,w4],[w1,w3,w12,w22,w0],[w1,w3,w12,w22,w0,w4],[w1,w3,w196,w2,w0,w4],[w1,w3,w22,w2,w0,w98]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 2) (nx := s18_x_4) (decHints s18_P 30 [0x3e03146a3126b531,0xb33122a0b112255,18]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 7 = s18_d_5.length := rfl
def s18_d_6:=[[w99,w1,w3,w2,w0],[w13,w1,w3,w2,w0,w4],[w101,w1,w3,w2,w0,w4],[w19,w1,w2,w0,w4],[w1,w3,w12,w2,w0,w4],[w1,w3,w22,w2,w0],[w1,w3,w22,w2,w0,w4],[w1,w3,w2,w29,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 7) (nx := s18_x_5) (decHints s18_P 176 [0x1e13e01e21215e2,0x641e01e11e51e11e,0x9551e032230e1946,0x4b113436480032e1,0xe0400e2323772322,0x45e01e704fe05e62,0x91132230e1955646,0xe02e17e0111b2b11,0xb31211e51e135532,0x13e01e11b10b35,0x3931232233464022,0x32231221e12b113b,0x231a133464080377,0x31e230e]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 8 = s18_d_6.length := rfl
def s18_d_7:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 8) (nx := s18_x_6) (decHints s18_P 40 [0x80808011001b4044,0xb12b4223e4114022,0x3b227b1a214b5b10]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 17213583384201326306
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s19_QM : List Nat := [1,4,8,16,256,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9849522676848167088
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,128,2048,32768]
def s20_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3]]
def s20_d_3:=[[w13,w1,w3,w0],[w31,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 4 [0x2103]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 166072770328658510
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,64,512]
def s21_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3]]
def s21_d_3:=[[w35,w1,w3,w2],[w64,w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 4 [0x2130]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 16918040010115576768
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,5,[0,4,3,1],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (18374966859414961920,5,[1,4,2,0],true) := mkSlice (w := 8) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (12297829382473034410,4,[3,1,2,4],false) := mkSlice (w := 1) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (723401728380766730,3,[4,3,1],false) := mkSlice (w := 1) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (1080880403494997760,3,[1,4,0],true) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,5,[0,4,3,1],false),(18374966859414961920,5,[1,4,2,0],true),(6148914691236517205,4,[2,1,3,4],false),(12297829382473034410,4,[3,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(93823560602965,3,[2,3,1],false),(723401728380766730,3,[4,3,1],false),(6124988953138320640,3,[4,1,2],true),(1080880403494997760,3,[1,4,0],true)]
set_option maxHeartbeats 0 in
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,2,3)]),(1,[(2,0,2)]),(6,[]),(7,[]),(8,[]),(0,[(0,0,1)]),(1,[(2,1,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[6,7,8,9,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,10,11,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,128,256,512,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s22_QM : List Nat := [1,2,4,8,16,32,1024,2048,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 13 13 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4,5,13,14,15,6,7,16,17,18,8,9],[10,11,12,19]]
def s22_d_4:=[[w75,w20,w1,w3,w4],[w75,w125,w3,w0,w4],[w75,w26,w3,w0,w4],[w75,w1,w3,w351,w4],[w20,w125,w3,w2,w4],[w20,w26,w3,w2,w4],[w20,w1,w3,w109,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [91]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 7 = s22_d_4.length := rfl
def s22_d_5:=[[w75,w1,w3,w0,w4],[w20,w1,w3,w2,w4],[w125,w3,w2,w0,w4],[w26,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 7) (nx := s22_x_4) (decHints s22_P 39 [0x2b98b116a780ba00,0x51b7b73b2233691b,0x542b4b86b30e2544,69]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 4 = s22_d_5.length := rfl
def s22_d_6:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 4) (nx := s22_x_5) (decHints s22_P 29 [0x3230b21e11e03232,0xe0544572e1061e08,0x1e15]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 12608582498477846266
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,32768]
def s23_QM : List Nat := [1,4,256,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 644024573749102832
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s24_B s11_B s11_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,64,128,2048]
def s24_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0xae0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 12948046500200494
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32]
def s25_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 4095 4 12 4096 68736258049 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 772942080207620794
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,128,512,2048]
def s26_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 10995706271387654296
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,16,128]
def s27_QM : List Nat := [1,2,4,32,64]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1:=[[w268,w1],[w282,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2:=[[w8,w1,w3],[w103,w1,w3],[w1,w3,w138],[w1,w3,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 2 [16]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3:=[[w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [786]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 11076772301649779128
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (3689348814741910323,3,[2,3,0],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[3,1,0],true),(3689348814741910323,3,[2,3,0],false),(71777214294589695,3,[0,2,1],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(1,1,2),(3,0,3)]),(1,[(1,1,0),(0,2,3)]),(0,[(1,0,2)]),(1,[(3,0,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,128,256,2048,4096,32768]
def s28_QM : List Nat := [1,2,4,64,512,1024,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,8,9,14,15],[16]]
def s28_d_3:=[[w168,w3,w2,w0],[w168,w3,w2,w23],[w126,w3,w2,w0],[w126,w3,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 4 [0x7766]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 4 = s28_d_3.length := rfl
def s28_d_4:=[[w28,w1,w3,w2,w0],[w19,w1,w3,w2,w0],[w20,w1,w3,w2],[w1,w3,w81,w2,w0],[w1,w3,w2,w0,w374],[w1,w3,w2,w0,w23],[w1,w3,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 4) (nx := s28_x_3) (decHints s28_P 22 [0x34528a1b1122122b,0x4520e190b0]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 7 = s28_d_4.length := rfl
def s28_d_5:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 7) (nx := s28_x_4) (decHints s28_P 26 [0x300283b21e0190b1,0xe0300a215b4b10e0,0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 42784849305010328
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s29_B s9_B s9_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,4,7],[0,1,2,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,16,128]
def s29_QM : List Nat := [1,2,4,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8191 3 13 8192 67117057 549755813887 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x7e0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 42955273607355288
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,5,[2,3,0,4],false) := mkSlice (w := 0) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (6148914691236517205,4,[2,3,4,1],false) := mkSlice (w := 0) s30_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (17294086455919964160,4,[4,1,0],true) := mkSlice (w := 12) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (17361376567555522560,4,[3,1,0],true) := mkSlice (w := 20) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (56294136361779,3,[3,2,0],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(281470681808895,6,[0,1,3,2],false),(3689348814741910323,5,[2,3,0,4],false),(1085102592571150095,5,[0,1,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[2,3,4,1],false),(1095216660735,4,[0,1,2],false),(17294086455919964160,4,[4,1,0],true),(17361376567555522560,4,[3,1,0],true),(1229782938247303441,3,[2,3,4],false),(723401728380766730,3,[1,3,4],false),(56294136361779,3,[3,2,0],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(6,[]),(0,[]),(2,[]),(3,[]),(7,[]),(5,[]),(4,[]),(8,[]),(9,[]),(1,[(2,1,3)]),(10,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,1,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,4,7,8,9,11,12,15,19,20,23],[0,1,2,5,6,10,13,14,16,17,18,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,16,128,256,512,2048,4096,32768,524288,1048576,8388608]
def s30_QM : List Nat := [1,2,4,32,64,1024,8192,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 15 15 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[1,0,3,2,4,5,6,7,15,16,17,8,9,10,11,12],[13,14,18,19]]
def s30_d_5:=[[w6,w19,w1,w3,w2,w0],[w6,w8,w1,w3,w0],[w6,w1,w3,w81,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 5 [0xe0560]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 3 = s30_d_5.length := rfl
def s30_d_6:=[[w6,w1,w3,w2,w0],[w19,w1,w3,w2,w0,w4],[w8,w1,w3,w0,w4],[w1,w3,w81,w2,w0,w4],[w1,w3,w200,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 3) (nx := s30_x_5) (decHints s30_P 100 [0xe02b8a2b032e05e4,0x6200217115e09a,0x1e285b1e17134436,0xb1e12e2002101,0x6b3b5e11b550b1b,0x20021171e1711095,0xe01e1a4b34436006,0xbe05e10111e57]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 5 = s30_d_6.length := rfl
def s30_d_7:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 5) (nx := s30_x_6) (decHints s30_P 40 [0x1e360062002197b1,0x31316101a218b01,0x8303303031e]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 766186577685777058
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s31_B s27_B s27_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,32,128,512,2048]
def s31_QM : List Nat := [1,4,8,16,64,256,1024,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x7e0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 3080509149960743616
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[3,2,1],false) := mkSlice (w := 1) s32_B s8_B s8_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[3,2,1],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [64,128,512,2048,8192]
def s32_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4:=[[w1,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x4e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 628516099674664976
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (17361641481138401520,6,[4,3,1,0],true) := mkSlice (w := 4) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (71777214294589695,5,[4,0,2,1],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (9838263505978427528,4,[4,3,2],false) := mkSlice (w := 3) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (3472328296227680304,4,[3,4,0],true) := mkSlice (w := 4) s33_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SliceProp true s33_R s33_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_13 : SliceProp true s33_R s33_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_14 : SliceProp true s33_R s33_T (5787213827046133840,3,[4,1,3],true) := mkSlice (w := 4) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_15 : SliceProp true s33_R s33_T (67555025218437360,3,[1,0,4],true) := mkSlice (w := 4) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_16 : SliceProp true s33_R s33_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_17 : SliceProp true s33_R s33_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s33_B s0_B s0_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,6,[1,2,4,3],false),(17361641481138401520,6,[4,3,1,0],true),(3689348814741910323,5,[2,0,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,5,[4,0,2,1],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[2,3,1,4],false),(2459565876494606882,4,[2,3,4],false),(9838263505978427528,4,[4,3,2],false),(3472328296227680304,4,[3,4,0],true),(13889313184910721216,4,[0,3,4],false),(12249977906276641280,4,[1,2,4],false),(14699973487531969536,4,[0,2,4],false),(5787213827046133840,3,[4,1,3],true),(67555025218437360,3,[1,0,4],true),(12297641735351828480,3,[1,2,3],false),(71776119077928960,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_17
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(6,[]),(1,[]),(3,[]),(5,[]),(0,[]),(10,[]),(7,[]),(12,[]),(14,[]),(8,[]),(11,[]),(9,[]),(17,[]),(13,[]),(15,[]),(16,[]),(0,[(0,1,3)]),(0,[(0,1,2)]),(4,[(0,0,1)]),(9,[(0,1,2)]),(1,[(3,1,3)]),(13,[(0,0,2)]),(4,[(2,2,3)]),(1,[(2,0,1)]),(1,[(1,0,1)]),(9,[(0,0,2)]),(1,[(2,0,3)]),(8,[(0,0,1)]),(1,[(1,1,3)]),(10,[(3,0,2)]),(6,[(2,2,3)]),(11,[(2,0,1)]),(12,[(0,1,2)]),(8,[(0,0,2)]),(9,[(2,0,2)]),(9,[(3,1,2)]),(11,[(3,1,2)]),(12,[(2,0,1)]),(12,[(3,1,2)]),(6,[(0,0,1)]),(11,[(0,1,2)]),(11,[(1,1,2)]),(0,[(0,1,2),(0,1,3)]),(1,[(1,0,3)]),(11,[(2,1,2)]),(13,[(0,1,2)]),(13,[(2,0,1)]),(13,[(3,1,2)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,1,3),(3,4,2)]),(11,[(2,1,2),(3,3,0)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,12,13,14,19,20,21,23,27],[3,5,6,8,11,16,17,22,25,26,28,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,4096,8192,16384,524288,1048576,2097152,8388608,134217728]
def s33_QM : List Nat := [8,32,64,256,2048,65536,131072,4194304,33554432,67108864,268435456,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 53 53 4095 9 12 4096 (ofL [281543712968705,68736258049]) (ofL [1152921504606846975,281474976710655]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,2,1,7,5,3,4,9,10,6,8,12,11,14,13,15],[16,21,18,17,19,20,23,22,54,25,28,26,27,53,55,56],[71,24,57,66,31,34,59,61,62,63,64,65,67,72,76,77],[33,58,60,70,73,74,75,78,79,80,91,92,29,32,36,38],[39,40,44,68,69,82,83,84,85,86,87,88,89,90,93,97],[102,35,41,42,43,81,94,95,96,98,103,104,105,108,109,110],[111,112,113,114,119,120,121,126,128,132,30,37,45,46,47,48],[49,50,51,52,99,100,101,106,107,115,116,117,118,122,123,124],[125,127,129,130,131,133,134,135,136,137,138,139,140,141,142,143],[144,145,146,147,148,149]]
def s33_d_4:=[[w51,w57,w1,w0,w4],[w51,w11,w26,w3,w0],[w257,w1,w3,w2,w4],[w280,w1,w2,w0,w4],[w175,w26,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [59]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 5 = s33_d_4.length := rfl
def s33_d_5:=[[w50,w51,w1,w3,w2,w0],[w50,w31,w3,w2,w29,w0],[w6,w57,w1,w2,w0,w4],[w6,w11,w26,w3,w2,w0],[w241,w1,w3,w2,w0,w4],[w245,w1,w3,w2,w0,w4],[w152,w90,w1,w3,w2,w4],[w13,w304,w3,w2,w4],[w13,w78,w3,w2,w4],[w13,w1,w3,w107,w4],[w51,w11,w1,w3,w0,w4],[w51,w26,w1,w3,w2,w0],[w51,w1,w7,w3,w0,w4],[w51,w1,w3,w22,w0,w4],[w55,w8,w3,w12,w4],[w55,w3,w12,w2,w110,w4],[w55,w3,w2,w110,w0,w4],[w253,w3,w22,w2,w0,w4],[w115,w26,w1,w12,w2,w4],[w116,w8,w1,w3,w12,w4],[w8,w1,w3,w12,w4,w217],[w57,w58,w1,w2,w0,w4],[w57,w104,w1,w2,w0,w4],[w57,w1,w2,w29,w0,w4],[w57,w1,w2,w0,w4,w141],[w58,w1,w54,w2,w0,w4],[w104,w1,w54,w2,w0,w4],[w11,w26,w3,w2,w29,w0],[w175,w1,w3,w2,w0,w4],[w26,w1,w3,w69,w2,w0],[w26,w1,w12,w2,w111,w4],[w26,w54,w2,w0,w4],[w78,w7,w3,w2,w0,w4],[w1,w3,w195,w2,w98,w4],[w1,w3,w12,w22,w98,w4],[w1,w3,w12,w107,w4],[w1,w3,w12,w2,w110,w4],[w1,w3,w12,w2,w354,w4],[w1,w3,w12,w2,w208,w4],[w1,w3,w344,w2,w0,w4],[w1,w3,w68,w22,w0,w4],[w1,w3,w2,w349,w0,w4],[w1,w3,w2,w110,w0,w4],[w1,w3,w2,w0,w371,w4],[w1,w54,w2,w0,w4,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 5) (nx := s33_x_4) (decHints s33_P 96 [0x3cbb3b7ca1b24c2b,0xac20f1e088bbbb87,0x88081f0abdbdb2c0,0xb9c6c6b76c886b6b,0x2c30b391f40f0b36,0xab97c260dbbba1b3,0xbbb1e83b3b1ba3ba,0xb882b70f83c83f1b,0xf07ab080440b80e2,0x1b3a501870]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 45 = s33_d_5.length := rfl
def s33_d_6:=[[w50,w13,w1,w3,w2,w4],[w50,w31,w3,w2,w0,w4],[w50,w1,w3,w12,w2,w4],[w50,w1,w3,w22,w2,w0],[w50,w1,w3,w2,w29,w0],[w99,w28,w1,w3,w2,w0,w4],[w99,w26,w1,w3,w2,w0],[w6,w13,w1,w3,w2,w4],[w6,w31,w1,w3,w2,w0,w4],[w6,w11,w1,w3,w2,w0,w4],[w6,w26,w1,w3,w2,w0],[w6,w1,w7,w3,w2,w0,w4],[w28,w26,w3,w2,w0,w4],[w28,w1,w3,w12,w2,w4],[w28,w1,w3,w22,w2,w0,w4],[w244,w1,w3,w2,w0,w4],[w152,w1,w3,w22,w2,w0,w4],[w13,w26,w1,w3,w2,w4],[w13,w1,w3,w12,w4],[w13,w1,w3,w2,w29,w4],[w13,w1,w3,w2,w203,w4],[w13,w1,w3,w2,w4,w41],[w51,w1,w3,w2,w0,w4],[w101,w1,w3,w12,w2,w4],[w101,w1,w3,w22,w2,w0,w4],[w154,w1,w3,w22,w2,w0,w4],[w154,w1,w3,w2,w0,w4],[w55,w1,w3,w12,w2,w4],[w55,w1,w3,w2,w0,w4],[w55,w3,w12,w2,w4],[w55,w3,w2,w0,w4],[w115,w1,w12,w2,w4],[w115,w1,w2,w0,w4],[w90,w1,w3,w22,w2,w0,w4],[w116,w1,w3,w12,w2,w4],[w116,w1,w3,w2,w0,w4],[w19,w26,w3,w2,w0,w4],[w8,w1,w3,w12,w4],[w8,w1,w3,w22,w0,w4],[w57,w11,w1,w2,w0,w4],[w57,w1,w2,w0,w4],[w281,w1,w3,w2,w0,w4],[w58,w11,w1,w3,w2,w0,w4],[w104,w11,w1,w3,w2,w0,w4],[w104,w1,w3,w2,w0,w4],[w31,w1,w3,w2,w29,w0,w4],[w293,w3,w2,w0,w4],[w172,w3,w2,w0,w4],[w174,w1,w3,w22,w2,w0,w4],[w174,w1,w3,w2,w0,w4],[w11,w32,w3,w2,w0,w4],[w11,w26,w3,w2,w0,w4],[w11,w1,w3,w2,w29,w0,w4],[w11,w1,w3,w2,w0,w4,w141],[w11,w1,w54,w2,w0,w4],[w32,w1,w3,w22,w2,w0,w4],[w26,w1,w3,w12,w2,w0,w4],[w26,w1,w3,w12,w2,w4],[w26,w1,w3,w22,w2,w0],[w26,w1,w3,w22,w2,w0,w4],[w26,w1,w3,w2,w29,w0],[w26,w1,w3,w2,w29,w0,w4],[w78,w1,w3,w2,w0,w4],[w78,w3,w2,w0,w4],[w305,w1,w3,w2,w0,w4],[w306,w3,w2,w0,w4],[w1,w7,w3,w2,w29,w0,w4],[w1,w130,w3,w2,w29,w0,w4],[w1,w130,w2,w0,w23,w4],[w1,w185,w2,w0,w4],[w1,w323,w2,w0,w4],[w1,w3,w330,w2,w0,w4],[w1,w3,w195,w22,w2,w0,w4],[w1,w3,w12,w22,w0,w4],[w1,w3,w12,w2,w4,w217],[w1,w3,w12,w2,w4,w218],[w1,w3,w196,w2,w0,w4],[w1,w3,w136,w0,w4],[w1,w3,w68,w2,w0,w4],[w1,w3,w22,w2,w29,w0,w4],[w1,w3,w22,w2,w0,w98,w4],[w1,w3,w69,w2,w0,w4],[w1,w3,w347,w0,w4],[w1,w3,w107,w2,w0,w4],[w1,w3,w107,w0,w4],[w1,w3,w197,w2,w0,w4],[w1,w3,w197,w0,w4],[w1,w3,w2,w0,w203,w4],[w1,w3,w2,w0,w368,w4],[w1,w3,w2,w0,w208,w4],[w1,w3,w2,w0,w375,w4],[w1,w325,w2,w0,w4],[w1,w188,w2,w0,w4],[w1,w54,w2,w0,w4],[w1,w12,w2,w111,w4],[w1,w2,w111,w0,w4],[w3,w12,w2,w355,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 45) (nx := s33_x_5) (decHints s33_P 2253 [0x33880b0b83784774,0x87780e7dc880e588,0xe6a8803f20f0e787,0xa1e9a781ea0e6aa0,0xb1e81b1b77883b0e,0x33880b0b838871fd,0x701f880e588082b0,0xb80e2b77882b7b87,0x181882b2b776b2b6,0x9b81155113f1330e,0x882b2b113b3b8899,0xb3b997db1472e171,0x9416d0e172b2c2b3,0x18113b11918182ba,0x88b0e88b553311ab,0xb00cc7007700400e,0x405b05033000b0,0x1f26a9203b0775b4,0x3c4b30ba9a0a1f07,0xe13b3b0e1991714c,0x74cbb7441171a0f0,0x6200b0d0f1b7ab0e,0x98aa3b0101023f12,0x900aa0a81baa11a9,0xb4007788783b3b9,0x78fd42b485540434,0x404b800788700909,0x9ba931f500f4b1f4,0x141e0855a2662008,0xb2b0707a00a77a41,0x3787781e7474bc45,0xe7880e78558380b,0xe40b3e488bbbb78,0x1e73e037731e4050,0x11043e00b30b33e0,0x5b50030b0770770,0x3e7445b45b45b440,0xb55b504b4b0b30b3,0x5b45b0e42b0e45b5,0xb34b4b2e77d5b0e7,0x50e5b0b4b0b30b35,0xb2e02662a99a4450,0x2cfc5bec41140505,0xf5b8c05b0e05b0d,0x55404340b4747402,0x50401404b4b3e02b,0x9b9ba15159042b50,0x4011a55a12662aa8,0xa9b80ea9ba511504,0x7380b300881c89ba,0x87b811f82b885540,0x82b2e80e07b0707b,0x4266200706b8007b,0x7ac1f11a2e0a0455,0x7a1e07b0a07a7a7a,0x7b09c85d8706b87a,0x8cb3e080f82b2e80,0x5d2b2b9c1dcb8cb,0xa5da82b8cb1e0cb0,0x2ba0e07b008a7a9c,0x43fcb8cb8cb90fa,0xcb1e05d2b2b9c1e,0x30301e31e082b8cb,0xf2b2b5c1e33e07e,0x2007e21e31e03001,0x1e1b1e01e31e20e0,0xc05141e01e3031e0,0x2b30b0b387782bb,0xb0073f2b1e02b554,0x2b0eb040f2b2de,0x41142662a99a2beb,0x53feb60f2b4e02b0,0x2b02bebeb040f2b,0xa11aa78a99212120,0xe81b1b7788992aa2,0x341e30e51e3bbbb1,0x32e6b1d1e6b30b6e,0x2d6c9d6c0b5e30b3,0x11330b21212550b3,0x6c6c0e320b21c1c3,0xda50fa3a3e36a355,0xba1baa0e3bda4daa,0xba1ba1e300fe2331,0xc50f3d7e31ba1ba1,0x40aa2662155150f3,0x95488b88aa911904,0x8bbddd951aa0adcd,0x9119266251150ea,0x30ffbaa8b8baa044,0x23b060f60f1efb0e,0x8a3b2e626dba9040,0xb63ba1ba3ba3ba8a,0xb80b0b2e64b5e60,0x1e61e4b80b80b80b,0x1e63ba3ba1e08a8a,0xb80b00b1e01e63e0,0xa9bfb8b930b1e080,0x4408a22a0e6a20e,0xa54545881c8aafba,0xa99a55a33a44a99a,0x99aac0f3ba50e157,0x95baa55a33a11aa7,0x3d4b4ced1e83b3b9,0x41fec5ed9a0ad1f0,0xa8a21e395afb1a4d,0x3a3adda41facda4b,0x70881b83ba3baa3,0x904400a8b09bac57,0xabab71ab1b3b87ba,0x5580821f0380b388,0x782b70e87b87b778,0xabab770e6b85cb0f,0xb855890e59331188,0xb3b89b1e8989b989,0x8b5955a88abab113,0x78b44790e492e1a9,0x3b3b779ab797edbb,0x9040440117abfcab,0x1e0855a26620011a,0xe11e07a7a7a7a1e1,0x1e08a8a8ba8ba701,0x1e11e0bb88d0f1e1,0x62111e01e10cc1e0,0xa8b1e10440855a26,0xa1e31e28811a8b8a,0x313e3be21e11ba1b,0xd581f1020b05e1,0x231b61b212604026,0x11223360e3626200,0x1e21e11e01e31e2,0x1e01e1031e01e21e,0x21e11ba1ba1e31e2,0x3b9a9a5e1313e3be,0xb550b660062623b,0x30b8d9b000e0b4e0,0xf0e2b8b0e0feb8c4,0x142e0b2b2b0b2b70,0x44f0f2b112b5540e,0x863f2b002b2b552b,0xb391f2b9d0c00787,0xc2b02b0e00c00b30,0x74471e05450c2b0,0x2b0400b4434b4b0,0xa005454540c2b2b4,0x2b444b4b62629a9,0x2b1e42b011001410,0x1e41e3271e22b42b,0x1e4344bbe23221e7,0xa5080750781e41e3,0x86262787b47448a7,0x1100f00e4008444b,0x5040450831f1e488,0x9a9a51f0f04e0f8c,0x3f5b62621a0f8b5b,0xb0e01e10505b2e03,0x1e1b1e31e2101105,0xa9b85e11e39e21e1,0x61f6262118a8a5a5,0x2b81e10440111c88,0x8ba1e18dcac8801f,0x1e12ba8ba8a8a8ba,0x12bac1c2b1c8861f,0x79a9a5e18ac82b1e,0xc111e4b62621e,0x3e13e40c100100e4,0x1e41e4b1e11e45e7,0x2779a9a5e11e41e1,0x10100e45b4b4b626,0x5b4455b054505b5b,0x30e2020779a9a0e4,0x224460603353534,0x500f4fd6262aa101,0x2779a9a2e404057c,0xb50b50b40b66020,0xa8a8a5e64420200b,0xb1e15e63e11ba1b,0xb1e65e180b0b80b,0xe01e61e13b11e01e,0x1e01e100b1e01e11,0xfa1ba1ba833a3e6,0x30b0b9e63b1ba1bc,0x1e4b30b30b30b0b,0xb2bb0f2e0b330b3e,0x30b1e03000b006b2,0x32e0b30b30b30e0b,0x1e61e3b1e01e60b3,0x61e030b30b00b1e0,0x5b6b5b10f7e01e60,0xb2b10f7b777b6b6b,0x77b1e07b007006b2,0x7b7b5b2b2bf2f5b7,0x77b2b7]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 97 = s33_d_6.length := rfl
def s33_d_7:=[[w50,w1,w3,w2,w0,w4],[w225,w1,w3,w2,w0,w4],[w99,w1,w3,w2,w0,w4],[w6,w1,w3,w2,w0,w4],[w28,w1,w3,w2,w0,w4],[w35,w1,w3,w2,w0,w4],[w13,w1,w3,w2,w0,w4],[w13,w1,w3,w2,w4],[w101,w1,w3,w2,w0,w4],[w19,w1,w3,w2,w0,w4],[w8,w1,w3,w2,w0,w4],[w20,w1,w3,w2,w0,w4],[w272,w1,w3,w2,w0,w4],[w31,w1,w3,w2,w0,w4],[w11,w1,w3,w2,w0,w4],[w32,w1,w3,w2,w0,w4],[w26,w1,w3,w2,w0,w4],[w1,w7,w3,w2,w0,w4],[w1,w38,w3,w2,w0,w4],[w1,w130,w3,w2,w0,w4],[w1,w3,w12,w2,w0,w4],[w1,w3,w12,w2,w4],[w1,w3,w22,w2,w0,w4],[w1,w3,w2,w29,w0,w4],[w1,w3,w2,w0,w23,w4],[w1,w3,w2,w0,w4,w391],[w1,w3,w2,w0,w4,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 97) (nx := s33_x_6) (decHints s33_P 1591 [0xf21e155f61121911,0xe4fd4f1e1551e134,0xe9db90e100e14101,0x771b3b881b192e19,0x82c773c2b3b2e13b,0x991e21e17c2e14c1,0x1e2554e214f1b1e2,0x212200e24202c4f3,0x1be21e11e1b1e31e,0x104f0e198e1313e3,0xe1410151120e1612,0x2b1e530b0b30e100,0x31e51e1bc12b6d8b,0x2e13e51e1310b30b,0xfe3f1e0991e02e15,0x24f21e065f61e0f3,0xcc12e0b4f0e050e0,0xec11e075b7dc74b7,0xe11e04b5b4bfc1e1,0xe013e01e107d1e01,0x45450e4246464240,0x4b935f41413e494f,0xd9909044009cb5e9,0x1b04403b881b1e90,0x81d00e48c03b1b3b,0x70e290e2404086d,0x2284f31e2551e20e,0x271e225f0e210e26,0xe23221e704401e3,0xe4304b2e20202200,0x70e491e40401e300,0xe40e50e024646424,0x1e5377315f41410,0x1e4301e52e701e47,0x555c0500b30b30b0,0xe47d0442d01e5050,0xad455c5340b47470,0x2c78d1e530b739d4,0xe41e50b30b31e57,0xe42464642470e49,0x5e70e00e174f4545,0x4401e4b71170440,0x14d00e43d04b114b,0x3e60e21001100eb1,0xe600e646061b6565,0xe929266221b61610,0x6266261b21e911f6,0xb730b0b62626726,0xe674b74b30b30b3,0x646060e20e530e69,0xe632361610e600e,0xb1b3b1b3b1e53b52,0x6252255221b3b1b3,0x521f4b5566263262,0x991e01e4b1e5fd3e,0x50e0600a3f3b1e0,0x6244f0e013e00b0e,0x73b73b1e07330b26,0x1e06262022e06262,0x91e61e030b30b00b,0x50e60e193f3b1e69,0x1e200e646060b656,0x1b3b1b330b3b20e6,0xb21b3b113b3b1b3b,0x112264b266266260,0x10b30b0b30b0b122,0x3e26224b114b3313,0xe200e2420230e25,0x5e9392e2923b0e21,0x272232e29db2e94b,0x30e57cc7e1f7e34e,0xf36a75f6d3f0b2,0xc1f4a470a59531f2,0x1fd1f1a1c3f51fa0,0xe9f1f993e51e9394,0xb3733b2e51e902f2,0xdc712f7e50b30b30,0x50e020e060e04007,0xf2e970e013e070e0,0x81b1e92e0901e9f1,0xe03b1b3b1b1e03b8,0xe11e082b822f071,0x5851fa21b6a63b2a,0x908b4a470ab1f85a,0x90d5e902f9911f4e,0x71b3b881b990e191,0x32f3b3b13b11b3b7,0x1152f62f88d7742f,0xe27ec1172f82f8bc,0x1b1e521b3e21b290,0xe200e2420252e25e,0xe25220b0b1e20b11,0x4bfc4b92f7e50ba,0xe01e31e2001b090e,0xe050e020071b71b1,0x201e24b0e013e030,0xe01e3031e01e22e0,0xe21b1e21b290e21,0x253e21b112e1b1e3,0xe262200e2420230e,0xe31e212e2b2f2232,0xb734b11a2f33115,0xb0f0a1f09090e03,0x2f008c07b0e01e50,0x2095f060e072b73,0xb0e04b2e500d0f,0x13e05000b30b3003,0x5c05005001f0e0,0xe0d2f0e01e5c2f5,0xeda5f7b030b0b33d,0x7b3c7b42f1e50a0f,0x1f2e50c0f385f0b0,0x64f055c50b30b32,0xfb3f30b0b31e5f0f,0xb2e599bddcd99b51,0x52f62f9b1d9b22f9,0x60b2360b239b4c11,0x311330b30b3fd2e5,0x90f4a4f054f0e10b,0x512e5c2f2e50e0f4,0x7e1f4d11e2f550e1,0xf090e075b712f74b,0x77c1172f82f3e080,0x2060e04b5b4b92f,0xbd050e04b11a2f3e,0x2e05b11e2f02d3e0,0x33720e6721e01004,0x621e792e67604407,0x2f22e02202060b26,0x60b600e40b06626b,0x400e230b30b50e65,0x266266161645f640,0xb11b3b1b3b1b330b,0x62626292e13b2e13,0xb0b160e12212262,0x2e10b132e130b0b3,0xe70e24100e102e15,0xe4b92e172e104405,0x6120e122e104401,0x5f1f4f2e100e4d2f,0x40e1001005152e10,0xe01]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 27 = s33_d_7.length := rfl
def s33_d_8:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 27) (nx := s33_x_7) (decHints s33_P 42 [0xc980f9551d9dc98c,0xcec558d92c990f97,0xd0ddbcd2dfc6d4d5,0xd53c5bd57dbc5ad9,0xcc4cdd3]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 12317044464864390830
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s34_B s31_B s31_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,7,9,10,11,13,14,15,17,18,19,21,22,23,25,27,29,31],[0,4,6,8,12,16,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s34_QM : List Nat := [1,16,64,256,4096,65536,1048576,16777216,67108864,268435456,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0xfe0]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 16915778357646387914
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,6,7,9,11,13,14,15,22,23,25,27,29,30,31],[0,2,4,5,8,10,12,16,17,18,19,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s35_QM : List Nat := [1,4,16,32,256,1024,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := []
def s35_d_4:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 9847399485534698920
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s36_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (18374966859414961920,4,[4,2,0,1],true) := mkSlice (w := 8) s36_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (281470681808895,4,[3,0,2,1],false) := mkSlice (w := 0) s36_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (56294136361779,3,[2,3,0],false) := mkSlice (w := 0) s36_B s0_B s0_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,5,[2,0,3,4],false),(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[4,2,0,1],true),(281470681808895,4,[3,0,2,1],false),(3472328296227680304,3,[0,3,4],false),(1080880403494997760,3,[4,0,1],true),(56294136361779,3,[2,3,0],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[]),(6,[]),(5,[]),(0,[(0,0,1)]),(0,[(2,2,3)]),(7,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,5,7,8,10,11,12,13,14,15,19,21,23,27,31],[0,1,2,4,6,9,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8,32,128,256,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,2147483648]
def s36_QM : List Nat := [1,2,4,16,64,512,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 10 10 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,3,2,4,5,10,6,7,8,11,12,14,15,17,18],[9,13,16,19,20,21,22]]
def s36_d_3:=[[w1,w3,w0,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 1 = s36_d_3.length := rfl
def s36_d_4:=[[w6,w64,w1,w3,w0],[w6,w19,w1,w2,w0],[w6,w32,w1,w3,w2],[w252,w19,w1,w0,w4],[w64,w19,w1,w0,w4],[w64,w1,w3,w29,w0],[w117,w19,w1,w0,w4],[w19,w11,w1,w0,w4],[w19,w1,w2,w29,w0],[w273,w1,w2,w0,w4],[w166,w1,w3,w2,w29],[w1,w3,w2,w358,w4],[w1,w335,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 1) (nx := s36_x_3) (decHints s36_P 3 [0x768]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 13 = s36_d_4.length := rfl
def s36_d_5:=[[w50,w1,w3,w2,w0,w4],[w6,w1,w3,w2,w0],[w6,w1,w3,w2,w0,w4],[w64,w1,w3,w0,w4],[w19,w1,w2,w0,w4],[w166,w1,w3,w2,w0,w4],[w11,w1,w3,w0,w4],[w32,w1,w3,w2,w0,w4],[w1,w3,w2,w29,w0],[w1,w3,w2,w0,w4,w390]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 13) (nx := s36_x_4) (decHints s36_P 63 [0x925920b65a924ab2,0x62b1b72e1731425,0x10bba4b1b3b6b7b0,0x5b0b553b838119b3,0x20e455b9b22b54b,0x138b]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 10 = s36_d_5.length := rfl
def s36_d_6:=[[w1,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 10) (nx := s36_x_5) (decHints s36_P 34 [0x3b36b117b301b1e0,0x1313be0468b42b22,0x2a0b24b41313]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def stop_T : Nat := 18388243668492402896
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12),(4,8,24),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[0,3,2,1,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[5,1,0,3,4],true) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,4,2,5,1],false) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,7,[5,3,4,2,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446744069414584320,7,[3,4,0,2,1],false) := mkSlice (w := 32) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,6,[4,3,2,1,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,6,[3,2,0,1,5],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (187647121205930,6,[3,2,5,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (264913582878960,6,[5,1,3,0],true) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1095216660735,5,[2,0,1,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4294967295,5,[2,4,3,1,0],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (9838263505978427528,5,[3,4,2,5],false) := mkSlice (w := 3) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (11574427654092267680,5,[3,4,1,5],false) := mkSlice (w := 5) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12249977906276641280,5,[4,5,1,2],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,0,2,5],false) := mkSlice (w := 10) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (17294086455919964160,5,[4,0,1,5],false) := mkSlice (w := 12) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12297641735351828480,5,[3,2,1,5],false) := mkSlice (w := 17) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (225176545447116,5,[0,3,2,5],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,5,0,3],true) := mkSlice (w := 20) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (280375465148160,5,[0,1,2,5],false) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (71776119077928960,5,[2,0,1,5],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (5787213827046133840,5,[5,1,3,4],true) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3472328296227680304,5,[0,3,5,4],true) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (56294136361779,5,[5,0,2,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (281470681743360,5,[0,3,2,1],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (2459565876494606882,4,[3,5,2,4],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (93823560602965,4,[2,1,3,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1431655765,4,[2,4,3,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (6148914689804861440,4,[4,3,2,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (12297829379609722880,4,[3,4,2,1],false) := mkSlice (w := 33) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (858993459,4,[4,3,2,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3689348813882916864,4,[2,3,0,4],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4042322160,4,[0,3,4,1],true) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17361641477096079360,4,[1,0,3,4],true) := mkSlice (w := 36) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (730144440490,4,[2,1,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1030792151280,4,[1,5,0],true) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (9799982325021313024,4,[4,2,5],false) := mkSlice (w := 11) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (11529390970613309440,4,[4,1,5],false) := mkSlice (w := 13) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (150117696964744,4,[3,2,5],false) := mkSlice (w := 3) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (11574251045037015040,4,[3,1,5],false) := mkSlice (w := 21) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (186916976765440,4,[5,2,1],false) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (47850746051952640,4,[2,1,5],false) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (224300372118528,4,[0,2,5],false) := mkSlice (w := 10) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (263882790727680,4,[0,1,5],false) := mkSlice (w := 12) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (67553994426286080,4,[1,5,0],true) := mkSlice (w := 20) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (286331153,3,[4,2,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (88304527626320,3,[5,3,1],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (52982716575792,3,[3,0,5],true) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (1229782937960972288,3,[4,2,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (5787213825698693120,3,[1,3,4],true) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (808464432,3,[0,3,4],true) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (187647121162240,3,[3,2,1],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (56294136348672,3,[0,2,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[0,3,2,1,5],false),(17361641481138401520,8,[5,1,0,3,4],true),(12297829382473034410,8,[3,4,2,5,1],false),(3689348814741910323,7,[5,3,4,2,0],false),(18446744069414584320,7,[3,4,0,2,1],false),(6148914691236517205,6,[4,3,2,1,5],false),(18446462603027742720,6,[3,2,0,1,5],false),(187647121205930,6,[3,2,5,1],false),(264913582878960,6,[5,1,3,0],true),(1095216660735,5,[2,0,1,5],false),(4294967295,5,[2,4,3,1,0],false),(9838263505978427528,5,[3,4,2,5],false),(11574427654092267680,5,[3,4,1,5],false),(12249977906276641280,5,[4,5,1,2],false),(14699973487531969536,5,[4,0,2,5],false),(17294086455919964160,5,[4,0,1,5],false),(12297641735351828480,5,[3,2,1,5],false),(225176545447116,5,[0,3,2,5],false),(17361376567555522560,5,[1,5,0,3],true),(280375465148160,5,[0,1,2,5],false),(71776119077928960,5,[2,0,1,5],false),(5787213827046133840,5,[5,1,3,4],true),(3472328296227680304,5,[0,3,5,4],true),(56294136361779,5,[5,0,2,3],false),(281470681743360,5,[0,3,2,1],false),(2459565876494606882,4,[3,5,2,4],false),(93823560602965,4,[2,1,3,5],false),(1431655765,4,[2,4,3,1],false),(6148914689804861440,4,[4,3,2,1],false),(12297829379609722880,4,[3,4,2,1],false),(858993459,4,[4,3,2,0],false),(3689348813882916864,4,[2,3,0,4],false),(4042322160,4,[0,3,4,1],true),(17361641477096079360,4,[1,0,3,4],true),(730144440490,4,[2,1,5],false),(1030792151280,4,[1,5,0],true),(9799982325021313024,4,[4,2,5],false),(11529390970613309440,4,[4,1,5],false),(150117696964744,4,[3,2,5],false),(11574251045037015040,4,[3,1,5],false),(186916976765440,4,[5,2,1],false),(47850746051952640,4,[2,1,5],false),(224300372118528,4,[0,2,5],false),(263882790727680,4,[0,1,5],false),(67553994426286080,4,[1,5,0],true),(286331153,3,[4,2,3],false),(88304527626320,3,[5,3,1],true),(52982716575792,3,[3,0,5],true),(1229782937960972288,3,[4,2,3],false),(5787213825698693120,3,[1,3,4],true),(808464432,3,[0,3,4],true),(187647121162240,3,[3,2,1],false),(56294136348672,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(9,[]),(5,[]),(15,[]),(11,[]),(3,[]),(4,[]),(21,[]),(13,[]),(10,[]),(35,[]),(1,[]),(6,[]),(36,[]),(12,[]),(2,[]),(8,[]),(30,[]),(17,[]),(22,[]),(37,[]),(7,[]),(18,[]),(27,[]),(19,[]),(0,[]),(23,[]),(31,[]),(34,[]),(16,[]),(28,[]),(32,[]),(25,[]),(20,[]),(39,[]),(24,[]),(42,[]),(33,[]),(45,[]),(43,[]),(38,[]),(3,[(2,1,2)]),(4,[(2,0,1)]),(29,[]),(40,[]),(49,[]),(52,[]),(26,[]),(21,[(2,2,3)]),(3,[(3,1,3)]),(4,[(2,3,4)]),(1,[(2,3,4)]),(2,[(0,2,4)]),(22,[(2,1,3)]),(50,[]),(35,[(3,0,2)]),(1,[(2,0,1)]),(46,[]),(48,[]),(2,[(0,2,3)]),(1,[(1,0,1)]),(2,[(2,0,1)]),(4,[(0,3,4)]),(2,[(0,3,4)]),(3,[(0,0,4)]),(2,[(2,2,4)]),(30,[(3,0,1)]),(0,[(0,2,3)]),(3,[(3,0,4)]),(4,[(1,0,4)]),(4,[(2,0,4)]),(4,[(3,4,0),(3,5,3)]),(1,[(3,1,2)]),(3,[(2,1,2),(0,0,4)]),(0,[(2,2,3)]),(8,[(3,1,3)]),(21,[(0,0,1)]),(28,[(3,0,1)]),(15,[(0,2,3)]),(0,[(0,2,4)]),(45,[(3,0,2)]),(1,[(2,3,4),(2,0,1)]),(0,[(3,1,4)]),(0,[(0,3,2),(2,0,5)]),(0,[(0,0,4)]),(35,[(3,1,2)]),(42,[(0,0,2)]),(0,[(1,1,3)]),(2,[(3,3,4)]),(3,[(3,0,4),(2,1,2)]),(41,[]),(44,[]),(2,[(2,2,3)]),(0,[(0,3,4)]),(0,[(2,2,4)]),(4,[(0,0,2)]),(42,[(2,0,1)]),(1,[(2,3,4),(3,1,2)]),(4,[(2,0,1),(0,3,4)]),(47,[]),(0,[(2,0,4)]),(0,[(2,3,4)]),(4,[(0,0,3)]),(1,[(1,0,1),(2,3,4)]),(4,[(1,4,0),(2,5,1)]),(0,[(0,1,4)]),(0,[(2,0,3)]),(0,[(3,3,4)]),(0,[(0,3,2),(3,5,4)]),(0,[(2,1,3)]),(4,[(2,0,2)]),(0,[(2,3,4),(3,5,0)]),(2,[(0,4,3),(3,5,2)]),(51,[]),(0,[(0,0,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(38,[(0,1,2)]),(0,[(0,3,4),(0,0,4)]),(0,[(0,3,4),(3,5,2)]),(2,[(0,2,3),(0,2,4)]),(0,[(2,0,1)]),(15,[(2,2,3)]),(43,[(2,0,1)]),(4,[(3,0,3),(0,3,4)]),(0,[(0,0,2)]),(0,[(1,1,4)]),(0,[(1,3,4)]),(1,[(1,1,2)]),(34,[(0,0,1)]),(37,[(2,1,2)]),(40,[(0,1,2)]),(43,[(0,1,2)]),(48,[(3,0,2)]),(0,[(0,2,4),(0,2,3)]),(0,[(0,3,2),(1,5,4)]),(0,[(1,3,4),(0,2,5)]),(0,[(2,0,4),(0,3,4)]),(0,[(2,3,4),(3,5,2)]),(2,[(0,4,2),(3,5,3)]),(0,[(0,3,2),(2,0,5),(3,6,4)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(2,1,4)]),(8,[(1,0,1)]),(8,[(2,0,1)]),(24,[(0,1,2)]),(34,[(0,0,2)]),(38,[(2,1,2)]),(44,[(3,0,2)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,2,4),(0,3,5)]),(0,[(0,2,4),(3,3,5)]),(0,[(1,3,1),(0,5,4)]),(0,[(2,2,3),(0,2,3)]),(0,[(2,3,1),(3,5,0)]),(0,[(2,3,4),(0,0,4)]),(0,[(2,3,4),(0,1,2)]),(0,[(3,1,4),(3,5,0)]),(2,[(2,4,3),(3,5,2)]),(3,[(3,0,4),(3,1,3)]),(3,[(3,1,3),(0,0,4)]),(0,[(0,3,4),(3,5,2),(0,2,1)]),(0,[(2,3,4),(3,5,0),(0,2,1)]),(7,[(0,1,3)]),(37,[(0,1,2)]),(37,[(3,1,2)]),(0,[(0,1,4),(0,3,4)]),(0,[(0,2,3),(0,0,4)]),(0,[(0,2,4),(0,0,4)]),(0,[(0,2,4),(0,3,4)]),(0,[(0,2,4),(2,0,5)]),(0,[(0,2,4),(3,3,4)]),(0,[(0,3,2),(1,5,1)]),(0,[(0,3,2),(3,5,1)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(2,0,5)]),(0,[(2,0,3),(0,0,4)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,0,4),(0,0,1)]),(0,[(2,0,4),(3,5,2)]),(0,[(2,3,4),(0,0,2)]),(0,[(3,1,2),(0,2,3)]),(0,[(3,3,2),(3,5,4)]),(2,[(0,4,2),(1,5,3)]),(3,[(2,1,2),(3,1,3)]),(3,[(2,1,2),(3,5,3)]),(3,[(2,3,1),(1,5,2)]),(4,[(2,0,1),(0,0,2)]),(4,[(2,0,1),(0,5,2)]),(0,[(0,0,2),(0,3,4),(3,6,2)]),(0,[(0,0,4),(0,3,4),(3,6,2)]),(0,[(0,3,2),(1,5,4),(2,2,1)]),(0,[(0,3,2),(2,0,5),(2,2,1)]),(0,[(0,3,2),(3,5,4),(2,2,1)]),(0,[(0,3,4),(3,5,2),(0,2,4)]),(0,[(2,0,3),(3,5,4),(3,6,2)]),(0,[(2,0,4),(0,3,4),(3,6,2)]),(4,[(3,0,3)]),(43,[(2,1,2)]),(0,[(0,0,2),(0,0,3)]),(0,[(0,0,2),(0,5,4)]),(0,[(0,0,2),(1,5,1)]),(0,[(0,0,2),(3,5,1)]),(0,[(0,0,4),(0,0,2)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,2,3),(0,0,2)]),(0,[(0,2,4),(0,0,3)]),(0,[(0,2,4),(0,0,5)]),(0,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(2,0,3)]),(0,[(0,2,4),(2,1,3)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,3,2),(1,0,5)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,3,4),(3,5,1)]),(0,[(1,1,3),(0,1,4)]),(0,[(1,1,3),(0,2,3)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,3,4),(0,2,3)]),(0,[(2,0,1),(0,0,4)]),(0,[(2,0,3),(0,2,3)]),(0,[(2,0,3),(3,5,2)]),(0,[(2,0,4),(0,2,3)]),(0,[(2,0,4),(0,2,4)]),(0,[(2,0,4),(1,5,1)]),(0,[(2,0,4),(2,2,3)]),(0,[(2,0,4),(3,5,1)]),(0,[(2,1,4),(1,1,3)]),(0,[(2,1,4),(3,5,0)]),(0,[(2,2,3),(0,0,4)]),(0,[(2,2,3),(0,3,4)]),(0,[(2,2,4),(0,0,2)]),(0,[(2,2,4),(0,0,4)]),(0,[(2,2,4),(1,1,3)]),(0,[(2,2,4),(2,0,3)]),(0,[(2,2,4),(2,1,3)]),(0,[(2,2,4),(3,5,0)]),(0,[(2,3,1),(3,5,4)]),(0,[(2,3,4),(1,5,1)]),(0,[(2,3,4),(2,2,3)]),(0,[(2,3,4),(3,5,1)]),(0,[(3,3,1),(3,5,2)]),(0,[(3,3,1),(3,5,4)]),(0,[(3,3,2),(1,5,4)]),(0,[(3,3,4),(0,2,3)]),(0,[(3,3,4),(3,5,2)]),(4,[(0,0,3),(2,3,4)]),(4,[(2,0,1),(2,3,4)]),(43,[(2,1,2),(3,3,0)]),(0,[(0,0,2),(1,5,1),(0,0,4)]),(0,[(0,0,2),(3,5,1),(0,3,4)]),(0,[(0,0,2),(3,5,1),(2,3,4)]),(0,[(0,0,4),(0,3,2),(1,5,6)]),(0,[(0,0,4),(0,3,2),(3,6,1)]),(0,[(0,0,4),(2,3,4),(3,6,2)]),(0,[(0,2,4),(0,3,5),(1,3,5)]),(0,[(0,2,4),(0,3,5),(2,0,6)]),(0,[(0,2,4),(2,3,5),(3,3,5)]),(0,[(0,3,4),(0,0,4),(0,0,2)]),(0,[(1,1,3),(0,2,4),(0,2,3)]),(0,[(1,3,1),(2,1,4),(3,6,0)]),(0,[(2,0,3),(0,2,4),(1,5,6)]),(0,[(2,0,3),(2,2,4),(1,6,5)]),(0,[(2,0,3),(3,5,2),(0,2,4)]),(0,[(2,0,3),(3,5,2),(0,6,4)]),(0,[(2,0,3),(3,5,4),(0,3,2)]),(0,[(2,0,4),(3,5,2),(0,3,2)]),(0,[(2,2,4),(0,0,4),(0,0,2)]),(0,[(2,3,4),(0,0,4),(0,0,2)]),(0,[(3,3,2),(1,5,4),(0,0,6)]),(0,[(3,3,2),(2,3,4),(3,6,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[14,15,20,22,23,26,27,28,29,36,41,43,45,52,53,57,59,60,61,63],[9,11,12,18,21,42,44,47,49,54,55])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16384,32768,1048576,4194304,8388608,67108864,134217728,268435456,536870912,68719476736,2199023255552,8796093022208,35184372088832,4503599627370496,9007199254740992,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_QM : List Nat := [512,2048,4096,262144,2097152,4398046511104,17592186044416,140737488355328,562949953421312,18014398509481984,36028797018963968]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 273 273 2047 20 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,537133184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,3,1,7,10,4,2,13,8,6,5,17,20,9,18,19],[24,28,26,27,23,12,11,34,36,16,14,22,30,38,21,15],[31,39,42,35,48,41,40,45,37,33,46,50,49,55,32,29],[44,52,53,51,56,54,43,25,59,62,60,57,63,64,61,65],[66,71,58,69,70,73,67,76,77,72,78,74,80,81,85,86],[96,280,47,68,82,83,79,278,84,87,88,89,92,282,98,273],[274,275,95,97,277,283,334,362,375,399,99,102,104,112,276,279],[281,289,305,307,309,321,367,377,388,401,445,91,94,100,103,105],[106,108,284,286,287,288,290,291,292,301,302,303,304,310,314,316],[319,363,378,382,396,398,400,413,415,93,107,109,110,111,118,124],[129,293,294,295,296,297,299,300,311,312,313,315,318,320,322,337],[342,346,352,353,364,365,368,379,384,386,387,403,414,527,596,101],[114,116,117,120,139,285,298,306,308,317,323,330,331,332,333,335],[336,338,339,340,343,347,348,350,351,356,360,366,376,380,383,385],[389,391,393,397,402,404,412,416,420,443,466,519,557,113,115,119],[121,122,123,130,324,325,326,328,329,341,344,345,349,354,355,357],[361,369,370,371,372,374,395,409,417,418,435]]
def stop_d_5:=[[w6,w24,w11,w9,w3,w0],[w6,w123,w1,w2,w0,w5],[w13,w162,w1,w7,w4,w5],[w24,w58,w1,w3,w29,w5],[w24,w11,w9,w3,w29,w0],[w123,w1,w2,w29,w0,w5],[w169,w1,w3,w2,w29,w5],[w1,w7,w129,w0,w4,w5],[w1,w3,w191,w2,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [252]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 9 = stop_d_5.length := rfl
def stop_d_6:=[[w16,w88,w6,w15,w3,w2,w0],[w16,w6,w24,w1,w3,w2,w0],[w16,w13,w37,w1,w7,w4,w5],[w16,w160,w1,w3,w2,w0,w4],[w16,w24,w1,w3,w12,w0,w4],[w16,w1,w7,w17,w0,w4,w5],[w16,w1,w80,w17,w3,w0,w4],[w16,w1,w17,w3,w10,w0,w4],[w144,w9,w1,w17,w3,w0,w4],[w27,w6,w11,w9,w3,w2,w0],[w21,w6,w11,w9,w3,w0],[w21,w9,w1,w17,w3,w0,w4],[w222,w6,w33,w3,w2,w0,w5],[w89,w6,w24,w1,w3,w0,w5],[w89,w6,w33,w3,w2,w0,w5],[w6,w13,w14,w7,w0,w5],[w6,w13,w56,w1,w7,w0,w5],[w6,w13,w1,w7,w0,w5,w87],[w6,w102,w53,w1,w2,w0,w5],[w6,w118,w1,w3,w2,w0,w5],[w6,w156,w1,w3,w2,w0,w5],[w6,w14,w7,w45,w2,w0,w5],[w6,w14,w7,w69,w0,w5],[w6,w14,w7,w2,w0,w5,w86],[w6,w14,w3,w45,w2,w0,w5],[w6,w14,w3,w2,w0,w5,w86],[w6,w157,w3,w10,w2,w0,w5],[w6,w8,w179,w2,w0,w5],[w6,w8,w33,w2,w0,w5],[w6,w24,w11,w1,w3,w0,w5],[w6,w24,w9,w1,w3,w2,w0],[w6,w24,w1,w3,w12,w0,w5],[w6,w24,w1,w3,w10,w0,w5],[w6,w56,w1,w7,w69,w0,w5],[w6,w76,w1,w3,w10,w0,w5],[w6,w167,w33,w3,w2,w0,w5],[w6,w11,w9,w15,w3,w2,w0],[w6,w9,w1,w3,w108,w2,w0],[w6,w33,w3,w12,w2,w0,w5],[w6,w1,w60,w2,w71,w0,w5],[w6,w1,w7,w92,w2,w0,w5],[w6,w1,w7,w3,w40,w0,w5],[w6,w1,w7,w45,w2,w0,w5],[w6,w1,w7,w67,w2,w0,w5],[w6,w1,w7,w93,w2,w0,w5],[w6,w1,w7,w69,w0,w5,w87],[w6,w1,w7,w40,w0,w5],[w6,w1,w92,w3,w2,w0,w5],[w6,w1,w79,w3,w10,w0,w5],[w6,w1,w3,w189,w2,w0,w5],[w6,w1,w3,w66,w10,w0,w5],[w6,w1,w3,w45,w2,w0,w5],[w6,w1,w3,w93,w2,w0,w5],[w6,w1,w3,w2,w199,w0,w5],[w147,w14,w7,w2,w0,w5],[w147,w14,w3,w2,w0,w5],[w235,w33,w3,w2,w0,w5],[w43,w178,w3,w2,w0,w5],[w113,w1,w60,w3,w2,w0,w5],[w73,w14,w7,w2,w0,w5],[w73,w14,w3,w2,w0,w5],[w151,w1,w7,w0,w4,w5],[w13,w14,w7,w45,w0,w4,w5],[w13,w14,w7,w0,w4,w5,w86],[w13,w14,w7,w0,w41,w5],[w13,w14,w3,w45,w0,w4,w5],[w13,w14,w3,w0,w4,w5,w86],[w13,w37,w9,w1,w7,w4,w5],[w13,w56,w1,w7,w0,w41,w5],[w13,w1,w7,w92,w0,w4,w5],[w13,w1,w7,w45,w0,w4,w5],[w13,w1,w7,w93,w0,w4,w5],[w13,w1,w7,w0,w41,w5,w87],[w44,w14,w7,w0,w4,w5],[w44,w14,w3,w0,w4,w5],[w44,w1,w7,w83,w4,w5],[w44,w1,w3,w66,w0,w4,w5],[w44,w7,w62,w0,w4,w5],[w153,w298,w3,w2,w0,w4],[w74,w1,w17,w3,w0,w4,w5],[w52,w24,w1,w3,w0,w4,w5],[w256,w1,w3,w2,w4,w5],[w91,w24,w1,w3,w0,w4],[w91,w33,w3,w2,w0,w4],[w118,w1,w3,w12,w0,w4,w5],[w258,w14,w7,w0,w4,w5],[w119,w1,w17,w3,w0,w4,w5],[w119,w80,w17,w3,w0,w4,w5],[w119,w17,w3,w0,w4,w5],[w14,w122,w2,w0,w4,w5],[w14,w124,w2,w0,w4,w5],[w14,w7,w70,w0,w4,w5],[w14,w7,w2,w0,w42,w5],[w14,w3,w70,w0,w4,w5],[w14,w3,w2,w0,w42,w5],[w14,w2,w0,w140,w4,w5],[w14,w2,w0,w97,w4,w5],[w158,w7,w2,w0,w4,w5],[w158,w3,w2,w0,w4,w5],[w159,w7,w2,w0,w4,w5],[w159,w3,w2,w0,w4,w5],[w265,w1,w3,w2,w0,w4,w5],[w8,w39,w7,w0,w4,w5],[w24,w58,w1,w3,w0,w4,w5],[w24,w11,w9,w3,w0,w4],[w24,w9,w1,w3,w12,w0,w4],[w24,w1,w3,w68,w0,w4,w5],[w24,w1,w3,w2,w0,w48,w5],[w266,w1,w3,w10,w2,w0,w4],[w20,w1,w7,w40,w0,w4,w5],[w161,w1,w7,w2,w0,w4,w5],[w121,w34,w3,w2,w4,w5],[w277,w1,w3,w2,w0,w4,w5],[w123,w1,w2,w0,w4,w5],[w37,w34,w7,w2,w4,w5],[w37,w34,w3,w2,w4,w5],[w37,w1,w7,w40,w0,w4,w5],[w162,w1,w7,w2,w0,w4,w5],[w278,w1,w3,w2,w0,w4,w5],[w279,w1,w17,w3,w0,w4,w5],[w76,w1,w17,w3,w0,w4,w5],[w169,w1,w3,w2,w0,w4,w5],[w288,w1,w17,w3,w0,w4,w5],[w290,w1,w17,w3,w0,w4,w5],[w171,w9,w17,w3,w0,w4,w5],[w77,w1,w17,w3,w0,w4,w5],[w11,w9,w17,w3,w0,w4,w5],[w11,w127,w3,w2,w0,w4,w5],[w9,w1,w7,w17,w0,w4,w5],[w9,w1,w80,w17,w3,w0,w4],[w9,w1,w17,w3,w10,w0,w4],[w105,w1,w17,w3,w0,w4,w5],[w33,w3,w2,w0,w41,w5],[w307,w1,w17,w3,w0,w4,w5],[w1,w312,w3,w2,w0,w4,w5],[w1,w313,w3,w2,w0,w4,w5],[w1,w127,w7,w2,w0,w4,w5],[w1,w314,w7,w2,w0,w4,w5],[w1,w319,w3,w10,w2,w0,w4],[w1,w129,w17,w3,w0,w4,w5],[w1,w129,w3,w2,w0,w4,w5],[w1,w17,w3,w40,w0,w4,w5],[w1,w17,w82,w4,w5],[w1,w3,w191,w2,w0,w4,w5],[w7,w338,w2,w0,w4,w5],[w7,w339,w2,w0,w4,w5],[w7,w62,w70,w0,w4,w5],[w128,w62,w2,w0,w4,w5],[w80,w17,w3,w340,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 9) (nx := stop_x_5) (decHints stop_P 704 [0xf45fc462f0402fbc,0xc46b754061f488f0,0xf1b1b8811fd0f1b1,0x1f337111bcb11fd0,0x480dff2f5b9c78c7,0xdf72daf0df8c00f,0x90df2d3e72d72db4,0x1b580df52f190df2,0xcb1b1bcb51f580df,0x1e7cb1b1bcb51f2d,0xe9c741f41f7bcd0f,0x42f42f87b777b770,0x79c04db0f0f00a0f,0x52f8bf8ca0f842f7,0xdf17b0070102f79c,0x7a0f79c580df1580,0xc1b1b0ecb1bcb4db,0xf8181e01b9c1b1b9,0x9c17b09c9c7b0002,0xb1b50f80a0f111f8,0xcb1b3e71bcb1b1bc,0x71f2e71b1b77cb77,0x51bbcbc8bc8873d7,0xb1bcb1bcc0e81b1b,0x71b1b0e7cb1b3e71,0xb0b1b0e0b441e00e,0xfccc7fc7cc116c10,0xd72d0e77b2d1e72d,0xbfcfccc7fc71c772,0xc0474046f73fc047,0x7b72a0df73fc403f,0xb1b7b7b335ad0b0b,0xb7b33ad0b1e2d0e0,0x40b0b441e2d0b1b7,0x55210b0061141441,0x1b0e0b1b0b7b7b73,0xb1b77881b1b56f1b,0xe81b7871b6b6b881,0xf5c0b1e2b9b2b110,0xe0bf0ff0f480dff0,0xbf8bf390df8bfad0,0x7b0e7335fb2b3008,0x31f1c5772d73d773,0xfb5e31f1c1c331f3,0x55fb771bbc771b55,0x1b0b0b0e1bfc771b,0x72dfc7b7b3358b1b,0x8b0e1bcb1b1bcb3e,0x70b0b72dfc7b7b33,0xadfb577cb71bcb0e,0xd0bfcfc0b50b0b2d,0xb77fb5fc2dfc2da,0xc8bfb577bc7bcbc5,0xc8b2dfcccfc2dccc,0x770b0b77fb52dfcc,0xb1b1b7bf1b1b51f,0x307751f71b51f0e7,0xb5533f3e438b1e43,0xf9b9b1c5c1c5cfbf,0xc0f009b2b8842f92,0xb61f161f32c02b,0x1f0e052fc1f4b0b6,0x101db6b0b00713,0x1f3fb316b00b0171,0x62f61f03fc01b2c6,0x1c543f2002ec20fc,0x9c14451c101c431f,0xc4a78f007700f77,0x1e50361f661f31f3,0x2005e41e05e53e0,0xb773353fab21e46e,0x8b2c772e1bfc0e71,0x3fc56f38b2c38b33,0xb1b551b8b56ffc0e,0xf55331b1b7b7b731,0x56ffc8b7a0df8b70,0x31f0b0b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 149 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w16,w88,w6,w3,w2,w0,w5],[w16,w6,w8,w1,w2,w0,w5],[w16,w6,w32,w3,w2,w0,w5],[w16,w6,w1,w7,w3,w2,w0,w5],[w16,w6,w1,w7,w2,w0,w5],[w16,w6,w1,w15,w3,w2,w0],[w16,w6,w1,w3,w10,w2,w0],[w16,w43,w1,w3,w2,w0,w5],[w16,w13,w1,w7,w0,w4,w5],[w16,w8,w1,w7,w0,w4,w5],[w16,w8,w1,w15,w2,w0,w4],[w16,w8,w1,w61,w2,w0,w4],[w16,w24,w1,w3,w2,w0,w4],[w16,w20,w1,w7,w2,w0,w4,w5],[w16,w20,w1,w3,w10,w2,w0,w4],[w16,w37,w1,w7,w2,w0,w4,w5],[w16,w32,w15,w3,w2,w0,w4],[w16,w1,w17,w3,w2,w0,w4,w5],[w16,w1,w17,w3,w0,w4,w5],[w16,w1,w15,w3,w12,w2,w0,w4],[w16,w1,w3,w47,w2,w0,w4],[w16,w1,w3,w61,w2,w0,w4],[w16,w1,w3,w2,w0,w46,w4],[w16,w1,w3,w2,w0,w85,w5],[w16,w1,w3,w2,w0,w41,w5],[w144,w1,w17,w3,w0,w4,w5],[w27,w88,w6,w1,w3,w2,w0,w5],[w27,w89,w6,w1,w3,w2,w0,w5],[w27,w6,w8,w1,w2,w0,w5],[w27,w6,w11,w1,w3,w2,w0,w5],[w27,w6,w9,w1,w3,w2,w0],[w27,w6,w1,w3,w12,w2,w0,w5],[w27,w28,w9,w3,w2,w0,w4],[w27,w91,w1,w3,w2,w0,w4],[w27,w8,w9,w1,w2,w0,w4],[w27,w58,w1,w3,w2,w0,w4,w5],[w27,w11,w9,w3,w2,w0,w4],[w27,w9,w1,w3,w12,w2,w0,w4],[w27,w1,w3,w2,w0,w48,w5],[w27,w1,w3,w2,w0,w41,w5],[w21,w6,w19,w1,w3,w2,w0,w5],[w21,w6,w31,w1,w3,w2,w0,w5],[w21,w6,w11,w1,w3,w0,w5],[w21,w6,w9,w1,w3,w2,w0],[w21,w43,w1,w3,w2,w0,w5],[w21,w19,w1,w3,w2,w18,w0,w4],[w21,w20,w9,w1,w3,w2,w0,w4],[w21,w11,w9,w3,w0,w4],[w21,w11,w1,w3,w18,w0,w4],[w21,w59,w3,w2,w0,w4,w5],[w21,w1,w17,w3,w0,w4,w5],[w21,w1,w3,w136,w0,w4,w5],[w21,w1,w3,w2,w0,w95,w4],[w21,w1,w3,w2,w0,w96,w4],[w21,w1,w3,w2,w0,w46,w4],[w21,w1,w3,w2,w0,w48,w5],[w21,w1,w3,w2,w0,w85,w5],[w21,w1,w3,w2,w0,w112,w5],[w30,w14,w7,w2,w0,w4,w5],[w30,w14,w3,w2,w0,w4,w5],[w30,w53,w1,w3,w10,w2,w0,w4],[w30,w8,w1,w7,w0,w4,w5],[w30,w59,w3,w2,w0,w4,w5],[w30,w1,w60,w3,w10,w2,w0,w4],[w30,w1,w7,w3,w10,w0,w4],[w30,w7,w62,w2,w0,w4,w5],[w145,w43,w1,w3,w2,w0,w5],[w88,w6,w1,w15,w3,w2,w0,w5],[w223,w6,w3,w2,w0,w5],[w226,w1,w3,w2,w0,w5],[w89,w6,w1,w15,w3,w2,w0,w5],[w227,w1,w3,w2,w0,w5],[w146,w6,w1,w15,w3,w2,w0,w5],[w6,w28,w9,w3,w2,w0,w5],[w6,w13,w1,w7,w0,w5],[w6,w74,w1,w3,w10,w2,w0,w5],[w6,w74,w1,w3,w2,w0,w5],[w6,w102,w1,w3,w10,w2,w0,w5],[w6,w19,w9,w3,w2,w0,w5],[w6,w19,w1,w7,w2,w0,w5],[w6,w19,w1,w3,w10,w2,w0,w5],[w6,w155,w1,w3,w2,w0,w5],[w6,w262,w3,w2,w0,w5],[w6,w14,w1,w7,w2,w0,w5],[w6,w14,w1,w3,w2,w0,w5],[w6,w14,w7,w2,w0,w5],[w6,w14,w3,w2,w0,w5],[w6,w53,w1,w3,w10,w2,w0,w5],[w6,w8,w9,w1,w2,w0,w5],[w6,w8,w1,w7,w0,w5],[w6,w8,w1,w15,w2,w0,w5],[w6,w8,w1,w61,w2,w0,w5],[w6,w8,w1,w2,w0,w5,w142],[w6,w24,w1,w3,w2,w0,w5],[w6,w36,w1,w7,w2,w0,w5],[w6,w36,w1,w3,w10,w2,w0,w5],[w6,w274,w1,w3,w2,w0,w5],[w6,w56,w1,w7,w2,w0,w5],[w6,w56,w1,w3,w2,w0,w5],[w6,w164,w9,w1,w3,w2,w0,w5],[w6,w76,w1,w3,w2,w0,w5],[w6,w31,w11,w3,w2,w0,w5],[w6,w31,w1,w3,w10,w2,w0,w5],[w6,w77,w1,w3,w10,w2,w0,w5],[w6,w77,w1,w3,w2,w0,w5],[w6,w11,w9,w3,w2,w0,w5],[w6,w11,w1,w7,w3,w0,w5],[w6,w11,w1,w15,w3,w2,w0,w5],[w6,w34,w3,w2,w0,w5],[w6,w59,w3,w2,w0,w5],[w6,w78,w9,w3,w2,w0,w5],[w6,w9,w1,w7,w3,w2,w0,w5],[w6,w9,w1,w7,w2,w0,w5],[w6,w9,w1,w15,w3,w2,w0],[w6,w9,w1,w15,w3,w2,w0,w5],[w6,w9,w1,w3,w10,w2,w0],[w6,w9,w1,w3,w10,w2,w0,w5],[w6,w39,w3,w2,w0,w5],[w6,w105,w1,w3,w2,w0,w5],[w6,w33,w1,w3,w2,w0,w5],[w6,w33,w3,w2,w0,w5],[w6,w310,w3,w2,w0,w5],[w6,w1,w60,w3,w10,w2,w0,w5],[w6,w1,w7,w3,w10,w0,w5],[w6,w1,w7,w69,w0,w5],[w6,w1,w7,w2,w0,w5,w87],[w6,w1,w7,w2,w0,w5,w72],[w6,w1,w79,w3,w2,w0,w5],[w6,w1,w17,w3,w0,w5],[w6,w1,w15,w3,w12,w2,w0,w5],[w6,w1,w15,w3,w10,w2,w0,w5],[w6,w1,w15,w3,w2,w18,w0,w5],[w6,w1,w3,w326,w2,w0,w5],[w6,w1,w3,w47,w2,w0,w5],[w6,w1,w3,w61,w2,w0,w5],[w6,w1,w3,w66,w2,w0,w5],[w6,w1,w3,w67,w2,w0,w5],[w6,w1,w3,w348,w0,w5],[w6,w1,w3,w10,w2,w71,w0,w5],[w6,w1,w3,w108,w2,w0,w5],[w6,w1,w3,w40,w2,w0,w5],[w6,w1,w3,w63,w2,w0,w5],[w6,w1,w3,w63,w0,w5],[w6,w1,w3,w2,w18,w49],[w6,w1,w3,w2,w0,w95,w5],[w6,w1,w3,w2,w0,w46,w5],[w6,w1,w3,w2,w0,w392,w5],[w6,w7,w62,w2,w0,w5],[w228,w1,w3,w2,w0,w5],[w229,w1,w3,w2,w0,w5],[w230,w1,w3,w2,w0,w5],[w231,w1,w3,w2,w0,w5],[w148,w8,w1,w2,w0,w5],[w148,w1,w3,w2,w0,w5],[w232,w1,w3,w2,w0,w5],[w233,w1,w3,w2,w0,w5],[w234,w1,w3,w2,w0,w5],[w149,w9,w1,w3,w2,w0,w5],[w149,w1,w3,w2,w0,w5],[w150,w1,w7,w2,w0,w5],[w150,w1,w3,w2,w0,w5],[w236,w1,w3,w2,w0,w5],[w43,w8,w1,w2,w0,w5],[w43,w9,w1,w3,w2,w0,w5],[w43,w1,w7,w2,w0,w5],[w43,w1,w3,w10,w2,w0,w5],[w43,w1,w3,w2,w0,w46,w5],[w113,w1,w3,w10,w2,w0,w5],[w113,w1,w3,w2,w0,w5],[w73,w8,w1,w2,w0,w5],[w73,w1,w7,w3,w2,w0,w5],[w73,w1,w7,w2,w0,w5],[w100,w1,w7,w0,w4,w5],[w100,w1,w17,w0,w4,w5],[w151,w1,w3,w2,w0,w4,w5],[w240,w1,w3,w2,w0,w4,w5],[w28,w24,w1,w3,w2,w0,w4,w5],[w28,w37,w1,w7,w2,w4,w5],[w28,w9,w15,w3,w2,w0,w4],[w246,w1,w3,w2,w0,w4,w5],[w35,w39,w3,w2,w0,w4,w5],[w35,w1,w17,w0,w4,w5],[w247,w1,w3,w2,w0,w4,w5],[w249,w1,w3,w2,w0,w4,w5],[w250,w1,w3,w2,w0,w4,w5],[w114,w52,w1,w3,w2,w4,w5],[w13,w14,w1,w7,w0,w4,w5],[w13,w14,w7,w0,w4,w5],[w13,w14,w3,w0,w4,w5],[w13,w37,w1,w7,w4,w5],[w13,w37,w1,w3,w4,w5],[w13,w56,w1,w7,w0,w4,w5],[w13,w9,w1,w7,w0,w4,w5],[w13,w33,w3,w2,w0,w4,w5],[w13,w1,w7,w0,w4,w5,w87],[w13,w1,w7,w0,w41,w5],[w13,w1,w7,w83,w4,w5],[w13,w7,w62,w0,w4,w5],[w44,w19,w1,w3,w2,w0,w4,w5],[w44,w11,w1,w3,w0,w4,w5],[w44,w1,w7,w3,w0,w4,w5],[w44,w1,w7,w0,w4,w5],[w44,w1,w3,w10,w0,w4,w5],[w25,w52,w1,w3,w2,w4,w5],[w25,w14,w7,w2,w0,w4,w5],[w25,w14,w3,w2,w0,w4,w5],[w25,w121,w1,w3,w2,w4,w5],[w25,w37,w1,w7,w2,w4,w5],[w25,w37,w1,w3,w2,w4,w5],[w25,w65,w9,w1,w3,w2,w4],[w25,w65,w1,w3,w2,w4,w5],[w25,w39,w3,w2,w0,w4],[w153,w1,w3,w2,w0,w4],[w74,w20,w1,w3,w2,w0,w4,w5],[w102,w53,w1,w2,w0,w4,w5],[w254,w1,w3,w63,w0,w4,w5],[w52,w53,w1,w3,w2,w0,w4,w5],[w52,w36,w1,w3,w2,w0,w4,w5],[w52,w1,w60,w3,w2,w0,w4,w5],[w52,w1,w15,w3,w2,w0,w4,w5],[w255,w1,w3,w2,w0,w4,w5],[w91,w1,w15,w3,w2,w0,w4],[w118,w1,w3,w2,w0,w4,w5],[w19,w65,w3,w2,w0,w4,w5],[w156,w1,w3,w2,w0,w4,w5],[w261,w1,w3,w2,w0,w4,w5],[w263,w1,w3,w2,w0,w5],[w14,w7,w190,w2,w0,w4,w5],[w14,w7,w45,w2,w0,w4,w5],[w14,w7,w2,w18,w0,w4,w5],[w14,w7,w2,w0,w205,w4,w5],[w14,w7,w2,w0,w4,w5,w86],[w14,w7,w2,w0,w4,w5,w49],[w14,w3,w190,w2,w0,w4,w5],[w14,w3,w45,w2,w0,w4,w5],[w14,w3,w2,w18,w0,w4,w5],[w14,w3,w2,w0,w205,w4,w5],[w14,w3,w2,w0,w4,w5,w86],[w14,w3,w2,w0,w4,w5,w49],[w157,w3,w10,w2,w0,w4,w5],[w120,w1,w2,w82,w4,w5],[w160,w1,w3,w2,w0,w4,w5],[w53,w1,w63,w2,w0,w4,w5],[w8,w34,w2,w0,w4,w5],[w8,w177,w2,w0,w4,w5],[w8,w59,w2,w0,w4,w5],[w8,w9,w1,w7,w0,w4,w5],[w8,w9,w1,w15,w2,w0,w4],[w8,w9,w1,w61,w2,w0,w4],[w8,w9,w1,w2,w0,w4,w142],[w8,w39,w3,w2,w0,w4,w5],[w8,w39,w2,w0,w4,w5],[w8,w179,w2,w0,w4,w5],[w8,w33,w2,w0,w4,w5],[w8,w1,w7,w18,w0,w4,w5],[w8,w1,w79,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 149) (nx := stop_x_6) (decHints stop_P 7529 [0x6b5b5b5d6b0e5b5d,0xe6b0e3c3e8cbcb77,0xfcbcb6b6b3c3c5d0,0xcb488cbcbeb0df42,0x1b111b79c07704cb,0xcbcb7cb7cb774004,0x71b1b0e79c1e71b7,0xb1b006b0e085b5b7,0x6b83c86b886b0081,0x778771b0e86b886b,0x27f7b86b0e80e1b8,0xc835f17b007b7b8c,0x11f02f02f78c02f9,0xcf6f7b1b9c4cbcb4,0x5f1b9c0e11b1b7b9,0xbcb1b1bcb7740045,0xc1b1b9c1bcbcb1bc,0xb7702f02f771b779,0x742f000e77c771b1,0x2f78c778878c5d5d,0x1b7c44702f8852f0,0x1b0ecb1bcb44110e,0xb11f02f02f1b1b88,0xb3b3bab881b8c0e1,0x21b111b5005513fa,0xd4d84d8854d55200,0x1b0e51b0e513f584,0xf0e300334430881b,0xc34430e0334b357,0xc0e7335c1f377343,0xf771e377330e7fcb,0xe700f746f1a0df62,0x554b53000f00f1,0x430c34003a38ba53,0x55330e5bc55730e5,0x8b2c1e78b8b0e533,0xc557558b5dc1e55c,0x77bcbc770d81fb,0x3b3b00c0f0d0e55c,0x81fbc557552c5dc5,0x5c5c5577bcbc770d,0x9b9b90d9dc550d0d,0x23fc0f9b9b3c3c88,0x8b81f81f8bc0f23f,0x6c0dfc0fc0f92f0d,0xf1033af052f6c0df,0xbdc42c8bc1f34085,0x43681df378f61f39,0xc8bc1f3fb3415af1,0x52b71bfc62f1b2c2,0xb9b75577889b7005,0xc3c9b0e87c0f9b79,0x160fc5f6460e72c3,0x5c1f99b3652018f1,0xf4460f560f60f61f,0xe26b0e0725005ba,0x6b55731f0e526b6b,0x60f43f5c1f0e560f,0xb6b1e76b70e56b75,0x52b892f1b1b9f0f6,0x57559b6b22445500,0xc9933f9b52c559b5,0xb550052b776b73c3,0xb557553b3b00c0f9,0x80d9b552c59b0e59,0x1b1b0052b773c3c8,0xb1e52b583b3b5500,0xc3c1e81b1b0e51b9,0x21b111ba00a80b3,0xb4d2e85babab5b20,0x1e81b1b0e71b0e80,0xb111b700789c8b4d,0x4d2e85b445b20021,0xd81b1b0e71b0e89c,0x1df5560f4d4d1e84,0x60f24b004b460f69,0x244ec460f0e240e0,0xf4460f53f41c442,0x9c825b27b5d2de46,0x5b227b6c2eb0dfbc,0x48c0df8cf2f94f1b,0x4f7ac2e70ac4dbdb,0x7b003b3e07d11ace,0x9c89c1b1b7b777d0,0xe77c5d11f22f1d0f,0x8825f7c77c7c0e80,0x2f770078c78c41f7,0x2112d6f87a0f0e72,0x9b55776b71c6bf8c,0x755993c3c88cc1c7,0xe72c1c78c0e755cc,0xb2b2be9f9b2e0b0,0xb001c0b0bec22ad,0xf6bf390df6bfad0e,0xcbc770ecc4e55c6b,0xbc755cc5dc0b0e5b,0x21682aa81df2775,0x51c0efb1cdf0df5a,0xc3c88cc1e1c9b9b5,0x1c1c8c1c771e5993,0xfe01dfcc3d2c2c3d,0x8761c50bbd91b822,0xcc111c09b661c0e,0x2c77005babab5b1e,0xdf77d0e8772e09b0,0xb1e07d117d07d591,0xe07d07d77005b445,0xc9c808c66f0e0db1,0xbcb7b777b9cd0f46,0xd0f881bd0f0e81bc,0x144ebeb1e111fd0f,0x1ba2fd0f1e1bd0f1,0xb88c1b1bcbcb441b,0xb44881b7ca0f7c81,0x1b19c1b8c1bcbcb1,0x1ba2f1b1b9c1b441,0x1b551bab3b3bab3e,0xe12002113f7b007b,0x11b1b11b0c0c10c1,0x5c39b404f2e113f1,0x90df70f74f33fb89,0x2c2e1c3fb3351e35,0xe312e32e1c1b1b1c,0xcb2c70f1b1b2c06f,0xb1bd01df00f00fcb,0xe19b1b2b1b1ba2fc,0x3365e4334fb11441,0x6c5b100110ba00a6,0xe10b113313115b8b,0x44aaf5560f6c8b4,0xe0ad24b004b42b0e,0xf74f33112440e240,0x7e41142b442b1460,0x1144002b0e01aa88,0x12b4b6c1e11b1b13,0xb110012baa6c8b4e,0xc4e12b113311b5b5,0x5b5b110012b660c0,0x1b1b0c0c5e13313,0x311b3b3b110012b0,0x63360c0c116c4e13,0xb0c200219b2c001c,0x19b113313110caba,0xa00a1b881b0c0c4e,0x10cabab0c200210b,0xc4e10b111b1b11b1,0x39b7b007b65560c0,0xe33babab3b6b006b,0x8b31c04f440e39b3,0x8b8ba338b8b7cf3d,0xb97fcc8b0e38b8ba,0xb1e1b7b8bcb7b0b0,0xc8bccccfc2dcccc8,0x68bfc0b1b1b0b2df,0x55a668b8b8cf1c8b,0xb0afcc8b0e38b8ba,0xb1b777b8bcb7b0b0,0xc8bccccfc77cc8b8,0x1df8bfc0b770b2df,0x431e04b0408b9bd7,0x404a48bad2f340e5,0x4008b740e010e01e,0xe0668b50e86440e0,0xe01001e5b00b1e11,0x9b5b5b0e00b00110,0xdc0dcc1bf0fb91df,0x1e4110e40b2c3443,0xb0b99110b1b0b0b,0xaf8b8ba1e4004411,0xb5fb51b1baa8b8bd,0x8b3fb31b1bdcf1b8,0xbcb7b0b0b3a1df1b,0x71b1b771b8b777b8,0xbfc0b770b2e1bfc7,0xf513f2e5ab23bab8,0x3b03b5e01e11e009,0x25d200110e01553b,0x42f9c825bbc7b07b,0x6ccbcb6c1edb1e5b,0xce5b5d5d6b6b1e5b,0x1e5bdbdbcbcb6cdb,0xcb6ccb6c1e5b1edb,0x201e21e01e21e5b,0x1e71e01e41e01e2,0x2f7b26c21e01e4de,0x584f125b480df7cf,0xab0ab3e01e11e01e,0xe01e51e01e11e01e,0xc7b05b0021e01e1d,0x83c223c83cdb25b8,0x81b8872826b26b6b,0x71b8826b82886b0e,0x86b0e80e1b87787,0x3e01e40405e4eb04,0xe71e07a4f1e77e04,0xdfb4fab0df42e01,0x1b9c1b181e063fab,0xb1bcb5b25b2d0f9c,0x11b7b007b1b9c1bc,0xb9c1b188120021b1,0xf1e1b11f1b9c1e1,0x75d50fc4f7b18c0d,0x7c75d5d73c6b6b0e,0xe78c7889c78877ac,0xe79c88771b1b79c1,0x43d0cb0889c9c0,0x1b07003bcb1b7cb,0x7845f032f2e01b01,0xc1e079c001b78ac8,0xc8f8f137f0bbf046,0xb77b79c5b25b29c9,0x20029c119c700777,0xac79c779c0e70880,0x9e5b775b0e70e5b7,0x5b6ccbcb6c7b777b,0x77b76c7b1e5d5b77,0xb775b77b77b1e7db,0x475b75bcb6ccb6c5,0xb1bcb1b1bcbcb4cb,0x1b110771b7b1b7bc,0x7b07f9c32f9c4004,0x9c1b9c6e1b71b1b7,0xb77cb5b25b21e71b,0xb007177b77bcb1bc,0xc8c9c20020110111,0xb71b0e71b0e79bf8,0xb0e71b79c79c2e71,0x7bcbac7b9ccb7bfc,0x7b86fcb1b82f1bcb,0xe1b7bfcb7bfcb0e,0x2d1b1b9c9c1b1b9c,0x2facac76f9c96f9c,0xc7bac7bac1b1b7b8,0xf1ba4f1b82f1b1ba,0xb2d1b2d1b82f1b82,0x7b777b9ccb51fcb1,0x7b51fcb1b51f1bcb,0xb71b51fcb51fcb0e,0x779c9c1b77ac7b71,0xac7ba6f9cb8f9c2d,0x77b77b1e782f71b7,0xb82f1b82f1b1e71b,0x7d41a3f7b72d72d1,0x7cbcb7cb4cb4c4f0,0x9c771b1e7070cbcb,0x71b7740041b111b7,0xdb00771b1b79c2e,0xeb07b4db474740e,0x1e77e013e0db4db4,0xac7b1e01e71e07ac,0x3bdb4db41e0ac7b,0x11ac3e708c7b0ac0,0xdb03bdb4db43e07d,0x3e7007d07d07d0db,0xb007d7d3e07d11ac,0x7d0db4db4dbdb03,0x7c6f7d0e77d07d0e,0x5b25e01ac10e7d2e,0x889c7b7b7d84f5b2,0x20e7b007d07bac9c,0xf05f7df4f0110200,0xf0df7d7bacac7b52,0xdb07d73f7d15fac9,0xac0707003bdbdb04,0xac77b2e021f010,0xa3f17b010e08c8c,0x5d885d1e5b0202ac,0x5b20026c116c2002,0x5b6c6c7b7bdb6c5b,0x7bc8f21fdb4db45b,0x110ac32f9c779c7b,0xf0eac7b7b400421f,0x3f21fac7b32f7b21,0xb7b5b25b221f21f6,0x1ac0032f19c889c7,0xfac7b7b200201101,0x1f21fac7b32f7b21,0x2a0f9c77b787c802,0xb1b111b1bcb5b25b,0x11820021b9c7b007,0x73c441b83f1e1b8,0x779c447117880101,0x83f877b77b881b00,0xb5b25b2d0f9c1b1b,0xb9c7b007b1b9c1bc,0x1e1b50f1b1b20021,0xbcb1b3c44cb1bd0f,0xb1b1e87718c11b1c,0x49c111b7d9c1b8c1,0x22f93f0e1b11f884,0xcb1b88a2fd0f0e1b,0x780e08117ebcb70e,0x1f781b50f001b0e0,0xfd0f1e1711f7781,0xc1b9c1b7b11f711d,0x11e01e8f4f193f89,0x1e11e01e5b05b01e,0xe01e1de0101e81e0,0x1e11e01e80db0df1,0xe01e11e01e5b05b0,0x81e01e1de0101e81,0x6b6b3c3c26b25d28,0xb886bcb7728c26b2,0xfcbcb88226b8c6b6,0xabf7b88cbcb41f41,0xc8150f7b007b7b9c,0xf77ca0f11f9c1b9,0xb1bcb4cb450fa0fa,0xb9ccbcb1bcbcb1bc,0x1b111b7b9ce8f7b1,0xb71e1b9c1b774004,0x1b77a0fa0f0e79c1,0xc7bc5d5d41f0e71b,0xf78a0f00780e0877,0xf77c0e793f778a0,0xb080077a0f8805fa,0x1ecb1b447c7c9c87,0xe11b80e181b7c1b,0x1b89c1b89c1b449c,0xc0e1b50fa0fa0f1e,0xc883f18111b881b7,0x776b03fe27c7c1b9,0xe4886b6b1e21e46b,0x3e41e278c77c1e23,0x1bcbcb1b5b25b4e2,0x1b111b7b007b1b8c,0x2e1b9c1b81182002,0x779c5b25b21b1b8c,0x119c700777b77b9c,0x79c1e7800820029c,0x9c7ac78c77c2e79c,0x4f7b777b9ca8f41f,0x8c7c0e7b41f9c9c9,0x772e9c7b777b7c8c,0x7b7ac7b778c7cd8f,0xd6f77b77b1e7e4f7,0xc77c7c8c8c7c9c77,0xe21e41e6b03fe278,0xc8c7c1e23e41e6b1,0x6f1b3e23e41e27c8,0xc6c7be6f21f73f0b,0xf50f44ebebdbdb6,0x1f50f11f50f1b1b5,0xc8c50f08c07c0111,0xf11050f050f050f8,0xe4db5e4110050f50,0x1bcb0e4db2e40e10,0xb4112e41b86fcbcb,0xf411402e41bcb1bc,0x4c8fbb0df17fbb0d,0x17f34f1413e40101,0x9cacacdb4db47b7b,0xf7bac7b34fac79c7,0x34fb4f34f32fac32,0xb7b040410134f32f,0xac7db00403bdbdb7,0xac32fac007000e7,0x10e034f50f50f0e,0xbdb5b25b207b1e01,0x1021f77878703bd,0x2f2e021fac117b7e,0x22e05e221fa3f003,0x1e75e01e41e2020,0xf12112be01e45e04,0xf10107bf0f7c2015,0x7b022e07c7b073,0x7875b5b03b5b25b2,0xc116c0e06c1e0778,0x2202e2006c6c3e06,0x1140e041e0778787,0x3b5b25b200443e04,0x7d2e0778787dbdb0,0xac117b07d1e07d00,0x25b27cb007d7d3e0,0x717070e03bcb1b5b,0x82f1b0e71ac9c7,0xf7e01b1e011b079c,0x21bf8f009c8c8c37,0xe077878703b5b25b,0xd4f1137f0e045f1,0x201e2023e072e23e,0x1e71e01e41e01e20,0xe6f1e01e400fe040,0xb5b25b217c7b50f0,0x7b7c25f89c89c7b7,0xbacac7b07d07b0ac,0x120027b7b7cac7d7,0xb25b21bcb8c8c100,0xb11b11b1bcb1bcb5,0x35f07b07b1b7c1e1,0x21b8c1b1b55f1b,0xb25b28c0e1b18812,0x1e7878703b1edb5,0x7c2e034f2e0134f,0xc8c7c1e017b8c14e,0x3b01edb1e01e77c8,0x1e71e0db8c8cdb0,0x7c8c8c7cde01e71e,0xe0205e21e01e21e0,0x1e2de0281e21e12,0xb5b3b25b205b022e,0x3b5e03e14e011e85,0x4e013e80e5b25b20,0x787873e2025e03e1,0x7b5e04414144e047,0xcb3e1b771b7bcbcb,0x1bac1b1ecb1b7b1b,0xc7bac7b1b771b0e7,0x1b71b1b2e71b71ba,0x71b73e1b1e71b71b,0xb0ab3e01e11e01e8,0x1e81e01e11e01ea,0x1e01e81e01e1de01,0x1e01eab0ab3e01e1,0xe1de0101e81e01e1,0x3e01e11e01e81e01,0x1e11e0abab440ab,0x1e01e1de0101e81e,0xb0ab3e01e11e01e8,0x1e81e01e11e01ea,0x1e11e75e01e1de01,0xe15e013e01e0c3e0,0x1e01e11e01e71e01,0x1eab3e01e11e01e8,0xe0101e81e01e11e0,0x1e11e01e81e01e1d,0x1e01e11e01eab3e0,0xe51e01e1de0101e8,0xeab0ab3e01e11e01,0x101e51e01e11e01,0xe11e01e81e01e1de,0xe11e01eab0ab3e01,0x1e1de0101e81e01,0xd884d85bab5bab1e,0x11b70078bd6b4d84,0xd2e81b71e80081b1,0xe03e81b1b0e71b8b,0xe01eab0ab3e01e11,0x1de0101e81e01e11,0x40c0c1b771b1e01e,0xc10c1010110c2e14,0x2e17ac1b1b71b1e0,0x10010e071b71b100,0x3e11e01ac7bac7b,0xab3e01e11e01e801,0xe81e01e11e01eab0,0x1e81e01e1de0101,0x1eab0ab3e01e11e,0xde0101e81e01e11e,0xb3e01e11e55e01e1,0x1e15e013e01e3b03,0xb1e01e11e01e51e0,0xd84d884d53bab3ba,0xb111b5005513f4d4,0xf558551b1e520021,0x1b881b1b0e51b513,0x13b2e1443b0c3b55,0x3b0c3b0c13b10101,0x1002e15ac1b1b51b,0xc7b10010e051b51b,0xb0103e11e01ac7ba,0xc0c10c113bab3ba,0x7b07b1b1b51b51b,0xe12002113f0e150f,0x3bab03b000e113f1,0xe14e013e53b3b2ab,0xb40c11440cab5e03,0xdc019f1b1b81b81,0xc2e10011dc0e150f,0x3e01e11e01e80e1d,0x81e01e11e044abab,0x1e75e01e1de0101e,0x13e0440c0c3e01e1,0x11e01e71e01e15e0,0xc0cab0cab1e01e,0xf8b78787000c10c0,0x98b4e01177007839,0xe08b08b4e01008b9,0xe11e0c1b771b18b0,0xb440c0c1100110c2,0x1002e1729f1b1b71,0xe8b10010e071b71b,0xe044e0103e11e011,0x1e051d1e51e0eb47,0x1d4b43b3b41e05e5,0xb43b46e03b001d4b,0x224e0d5f0e043e03,0x41e05e51e01e51e0,0xa65561e46e04005e,0x2abab2200212ba00,0x2f10b1b1b11b0110,0x56116c112b6c2e1b,0xab2200212ba00a65,0xf10b331301102ab,0xb04b00e12b6b2e17,0xcc0f07b2afc7f4b6,0x50b1442e1a141412,0x91422001b2c40e05,0xe755c0f755779b79,0x9b79b9b79b7588c0,0x72c3c3c9b0e87c0f,0x212ba00a65560e,0xe11b01102abab22,0x266886b6b860e12b,0x81e2ec2822843382,0x2e2441e282449b99,0x541e027e048e0228,0xe057571e21e02054,0xe023e02001e42e22,0x200260b0e0861e21,0x2abab220021b111b,0xb80b2c0e80558508,0xb2c1e81b1b0e7871,0x21001200265568,0x4b0e101102abab22,0xe11e0668b0e58611,0x121e011e01e21e01,0x2b4e12cf41221e01,0x37733040111b2b44,0x70e37b7b0e73351d,0x9f346f3430c34003,0x3737373737377339,0x72d37700f71d7737,0xb70e34b1d71d1d73,0x7b2c0df2d747f2d7,0x2d3730e72d72d77b,0x9f359f32d3690df3,0xb1d4b1d1d71d74b4,0xdf2d1d4b1d4b1d4,0xdf7a4f2d7b40df2c,0x690df2d72d72db40,0xe31e73773690df2d,0x737731e77b7b4e70,0x9f32d351f373731d,0x6e7b40dfbe769f37,0x400e451f2d51f2d,0x7b0e400e4040404,0x1d74b7e40e02e404,0x24762f789f1e470e,0x1e41d4b1d4b20e4,0x2e01e21e022ce020,0xe0201e71e21e06e2,0x4b4b1d1d40401e25,0x737b7b3c0dfebf7b,0xc0c440041d46f37,0x4b46f4b1e1d4b4b4,0xf63f290df3c0df1d,0x335e3f733040290d,0xf0e3775a0dfbc0e7,0x73430c340034b3fb,0xdf89f73373733737,0xf1e700f72a0df2a0,0xe37a55a633600f00,0xb7b77591df41f770,0x1e37331d370b9977,0xb4b1d1d7700f741f,0x7b7b1c0df0cf7b4,0xb1d1d73731d1d404,0xdf46f1d46f4b1d4,0x4190dfb4f190df1c,0x3e04b4b0c40c4040,0x47f1e71e0eb45e04,0x2e42e01e71e41e07,0xebfcb0df0cfcb0df,0x7b05fe01e46e0400,0x741e071d1e71e07b,0xb4bdbdb40401e747,0x6e04001d4b1d4b4d,0xbce7571d77db4db4,0xb4b1d3e71d2e77b7,0xde71d4b1d4b1d4bc,0x56fcb56f6e7380df,0xc1cf10a6503d40cb,0xb4554252522c9b2e,0x220b0b1131441144,0x1e41b9b1e42b2b44,0x400404420e0233,0xba9f0b9b0b0b0044,0x42240b2110b2c1b0,0x41e0b2e41142b2b4,0x44114e401014409e,0x140b67f2cc9f1b0b,0x9f140b2c1b0b2e41,0x14410e41e0b3e41b,0x2901240b1e414144,0xb2b9b2b9b2b2b911,0xb1e4112b422b2b20,0xb002e22e1212b442,0xb0b9cf3d0b3111b2,0xb1b330ba0b0ba330,0xb0ba7fcb0b0b1b0,0x70b0b1e70b0b7b7b,0xb0b1b1bfc1b1bfc7,0xdf9b760b7bf0b1b0,0x1b337a55a6677571,0xb77b7b77b3fcb1e7,0xfc71bfc0e70b0b70,0x70e0200b51f0b2e7,0xe20220e040e0d7f,0x1222b40e0472b1e0,0x442e1a1f7f1b0e14,0xb0e0b40b0e40e041,0xf70e020441422001,0x2020220e010e0d3,0xb81e202017729220,0xb6b9b0e86b2e8226,0xb78221b2b2b782b6,0x2668862870b89b81,0xe82284782006e28,0x4ce82242b2b7442b,0x21e41e72e281e292,0xd9f2e806fe23e45e,0x11e01e21e01e11e0,0xe02ce0101e21e01e,0xb620064af4e01e21,0xbe7f2b0b78f77f3f,0x1df2b2b4b2b004b0,0xb00b2e07557c4f30,0xb3bdbdb3b00b000,0xb00220e00b0b99,0x87fcc1b0028b06af,0xa00a655687f1a002,0x12abab220021001,0xe029b2b1e11b1b10,0xb2b9b1e2b002b20,0x222b2b23cf5c0e2b,0x480dff0f5c0b2bec,0x2ba00a6556f0ff0f,0x301102abab220023,0xf334cf3370f30b1e,0x6d4f5c0df32b5c0d,0xbd2662683680e66b,0x557856b6b6633aa6,0xb6b7880b776b71e3,0x23003a00a65566,0x9b3e301102abab22,0x8b0e27666f801df3,0xab21e03d111c1e06,0x6b7001c7073e02ab,0xe01e75b70e03d71c,0x71e01e5b3e01e5b1,0x6cde03d01e73e01e,0x31b31b31e0cb6ccb,0xba3da33d40e31b0e,0xdf33d2e33d3d33df,0xb0b7b3dcb7b33661,0x31e2d32d2d30b8b8,0xb33d333d330b30b,0x30b0b30bfba0ba33,0xcc0b1b0b70f30b2e,0xfc49f0e37b0bcb0b,0x3d30b1b76fc80df3,0xab7f0b0baad0b0b3,0xf0bad30b31e0ba0b,0xbad0bfcfc2dad367,0xd0b0b7b0bcb0b8b0,0x32d1e0b1bfc2dfc2,0x73d333d1b31b0e37,0x1e3733dafba3d1b3,0xb0e1b00f1b0e351f,0x1b741dfcb1b1b7b7,0x3d3d38b30b8b1b0b,0xa8b8b38b0b30b1e3,0xfc2e3fc59f38bafb,0xb8b7b1b8b1b2c96f,0xa773d31b37733cb7,0xc7765f1b8ba1ba1b,0xb0b0e1b31b31b1bf,0xb7b1b7bfc8b0e0b1,0x761b8b29f1bcb1b1,0xa63d2266763670e6,0x73751e33d3d335a5,0x8b8b0b7b3dcb7b66,0xf2d71f2d371f730b,0x663d360b0e60b671,0xb53e35a5a660b63d,0xb1c0b1c770b1c30,0xc80df3fc69f3667b,0xd0b0b69b60b1ba6f,0x30b5a0ba6cf0b5aa,0xcfc773a9f0bad30b,0xb0bcb0b8b0bad0bf,0xb0b7fc2dfc2d777,0xd663d7672e62d0b7,0xf3353735a5a77333,0x7b7b0e771f766371,0xe678b70b7cbfcb77,0xa330b60b1e63d3d0,0xfc33533fc79f35a5,0xb7b8b9b78b79bb8f,0x7a71b1c6761b7669,0x1b1bfc77c2f75a5a,0xbfc8b1e70b0e7373,0x678b39f7cb777b77,0xe30b2ba0ba0e363,0xbcc2bcc2bcc2b32b,0x6f201df32b1e37b2,0xd5f13e02bcccc2bb,0x11e05e53e01e1ae0,0xa65561e46e02005e,0x244220022b2ba00,0x4433f5c49b004114,0x5c010b06e42b442b,0xb000b0b00550b0ed,0xe1be015e00b0b3b3,0x7e05e11e05e31e01,0x19e013e05cdbdb5c,0xe05e11e05e31e01e,0x1e19e013e01edb7,0x7b7e05e11e05e31e,0x55731e5050db7bdb,0x34003a30ba5355bc,0x530e533530e5430c,0x1e55cbc0b1e70b0b,0xc0e50e0555c0b55c,0x775c5c5bc7555c55,0xc0e50505c077bc5c,0x5c5c50e0555c0b55,0x7555c55c553b3b00,0x77bc5c775c5c5bc,0xcccc5dc5c5cc0e50,0x5bc755cc553b3b00,0xbcbc1e7cccc1e5cc,0x2442288237336336,0xe3d2f371e39b997,0xe33e4337dc70d5e4,0xe30d7dc75e43d2f2,0x34b3353500fe40cf,0x4b54b54b54b57575,0x7f01dfbcbe355be3,0xc77dc770d7c6f41f,0xa35350dbcdcdcbcb,0x54b54b54b575750e,0x11df7b9e355be34b,0xb7dc70d7e4f41f70,0xe04b400100d7bdc7,0x404a0ba53530b744,0x44041e040e01e404,0xe05e51e01e506fe0,0x7e08b8b4b4b1e3b1,0x1e3b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w8,w1,w17,w0,w4,w5],[w8,w1,w47,w2,w0,w4,w5],[w8,w1,w106,w2,w0,w4],[w8,w1,w106,w2,w0,w4,w5],[w8,w1,w66,w0,w4,w5],[w8,w1,w67,w2,w0,w4,w5],[w8,w1,w192,w2,w0,w4,w5],[w8,w1,w135,w0,w4,w5],[w8,w1,w68,w0,w4,w5],[w8,w1,w137,w0,w4,w5],[w8,w1,w63,w0,w4,w5],[w8,w1,w2,w0,w206,w4,w5],[w8,w1,w2,w0,w95,w4,w5],[w8,w1,w2,w0,w96,w4,w5],[w8,w1,w2,w0,w46,w4,w5],[w8,w1,w2,w0,w213,w4,w5],[w8,w1,w2,w0,w4,w395],[w8,w1,w2,w0,w214,w5],[w8,w1,w2,w0,w48,w5],[w8,w1,w2,w0,w85,w5],[w8,w1,w2,w0,w42,w5],[w8,w1,w2,w0,w216,w5],[w24,w11,w1,w3,w0,w4,w5],[w24,w32,w1,w3,w2,w0,w4,w5],[w24,w9,w1,w3,w2,w0,w4],[w24,w1,w3,w12,w0,w4,w5],[w24,w1,w3,w10,w0,w4,w5],[w20,w76,w1,w3,w2,w0,w4,w5],[w20,w77,w1,w3,w2,w0,w4,w5],[w20,w11,w9,w3,w2,w0,w4,w5],[w20,w9,w1,w7,w2,w0,w4,w5],[w20,w9,w1,w3,w10,w2,w0,w4],[w20,w105,w1,w3,w2,w0,w4,w5],[w20,w1,w3,w40,w2,w0,w4,w5],[w20,w1,w2,w82,w4,w5],[w161,w1,w3,w2,w0,w4,w5],[w270,w1,w3,w2,w0,w4,w5],[w271,w1,w3,w10,w2,w0,w4,w5],[w36,w1,w2,w353,w0,w4,w5],[w122,w1,w7,w2,w0,w4,w5],[w275,w1,w2,w0,w4,w5],[w37,w9,w1,w7,w2,w0,w4,w5],[w124,w1,w7,w2,w0,w4,w5],[w124,w1,w3,w2,w0,w4,w5],[w76,w1,w3,w10,w0,w4,w5],[w165,w1,w7,w0,w4,w5],[w167,w33,w3,w2,w0,w4,w5],[w65,w9,w1,w15,w3,w2,w0,w4],[w65,w1,w15,w3,w2,w0,w4,w5],[w283,w1,w3,w2,w0,w4,w5],[w58,w1,w15,w3,w2,w0,w4,w5],[w170,w11,w3,w2,w0,w4,w5],[w289,w1,w3,w2,w0,w4,w5],[w171,w1,w17,w3,w0,w4,w5],[w291,w1,w3,w0,w4,w5],[w294,w1,w3,w2,w0,w4,w5],[w11,w9,w15,w3,w2,w0,w4],[w11,w1,w17,w3,w0,w4,w5],[w11,w1,w3,w70,w0,w4,w5],[w296,w1,w3,w2,w0,w4,w5],[w299,w3,w2,w0,w4,w5],[w300,w3,w2,w0,w4,w5],[w34,w7,w3,w2,w0,w4,w5],[w34,w7,w2,w0,w4,w5],[w34,w15,w3,w2,w0,w4,w5],[w34,w3,w10,w2,w0,w4,w5],[w34,w3,w2,w18,w0,w4,w5],[w34,w3,w2,w0,w4,w5],[w34,w3,w2,w0,w42,w5],[w176,w3,w10,w2,w0,w4,w5],[w176,w3,w2,w0,w4,w5],[w177,w3,w2,w0,w4,w5],[w302,w3,w2,w18,w0,w4,w5],[w59,w3,w10,w2,w0,w4,w5],[w59,w3,w2,w18,w0,w4,w5],[w303,w3,w2,w0,w4,w5],[w9,w1,w17,w3,w2,w0,w4,w5],[w9,w1,w17,w3,w0,w4,w5],[w9,w1,w15,w3,w12,w2,w0,w4],[w9,w1,w15,w94,w2,w0,w4],[w9,w1,w3,w47,w2,w0,w4],[w9,w1,w3,w61,w2,w0,w4],[w9,w1,w3,w108,w2,w0,w4],[w9,w1,w3,w2,w0,w46,w4],[w9,w1,w3,w2,w0,w85,w5],[w9,w1,w3,w2,w0,w41,w5],[w9,w1,w3,w2,w0,w42,w5],[w9,w3,w131,w2,w0,w4,w5],[w9,w3,w54,w2,w0,w4,w5],[w9,w3,w2,w0,w204,w4,w5],[w9,w3,w2,w0,w210,w4,w5],[w178,w3,w2,w0,w23,w4,w5],[w39,w7,w3,w2,w0,w4,w5],[w39,w7,w2,w0,w4,w5],[w39,w3,w10,w2,w0,w4],[w39,w3,w2,w0,w23,w4,w5],[w33,w3,w12,w2,w0,w4,w5],[w33,w3,w2,w0,w373,w4,w5],[w1,w311,w3,w2,w0,w4,w5],[w1,w127,w3,w2,w0,w4,w5],[w1,w315,w3,w2,w0,w4,w5],[w1,w60,w3,w2,w0,w84,w4,w5],[w1,w60,w2,w71,w0,w4,w5],[w1,w7,w92,w2,w0,w4,w5],[w1,w7,w128,w2,w0,w4,w5],[w1,w7,w320,w2,w0,w4,w5],[w1,w7,w17,w0,w4,w5],[w1,w7,w183,w2,w0,w4,w5],[w1,w7,w184,w2,w0,w4,w5],[w1,w7,w3,w70,w0,w4,w5],[w1,w7,w3,w40,w0,w4,w5],[w1,w7,w3,w198,w0,w4,w5],[w1,w7,w3,w2,w0,w48,w5],[w1,w7,w3,w2,w0,w42,w5],[w1,w7,w186,w2,w0,w4,w5],[w1,w7,w187,w2,w0,w4,w5],[w1,w7,w131,w2,w0,w4,w5],[w1,w7,w47,w2,w0,w4,w5],[w1,w7,w132,w2,w0,w4,w5],[w1,w7,w45,w2,w0,w4,w5],[w1,w7,w67,w2,w0,w4,w5],[w1,w7,w93,w2,w0,w4,w5],[w1,w7,w54,w0,w4,w5],[w1,w7,w94,w2,w0,w4,w5],[w1,w7,w10,w0,w23,w4,w5],[w1,w7,w70,w0,w4,w5],[w1,w7,w40,w0,w4,w5],[w1,w7,w2,w18,w83,w4,w5],[w1,w7,w2,w0,w96,w4,w5],[w1,w7,w2,w0,w211,w4,w5],[w1,w7,w2,w0,w140,w4,w5],[w1,w7,w2,w0,w46,w4,w5],[w1,w7,w2,w0,w97,w4,w5],[w1,w7,w2,w0,w48,w5],[w1,w7,w2,w0,w42,w5],[w1,w7,w71,w0,w4,w5],[w1,w7,w0,w82,w4,w5],[w1,w316,w3,w2,w0,w4,w5],[w1,w317,w3,w2,w0,w4,w5],[w1,w92,w3,w2,w0,w4,w5],[w1,w318,w3,w2,w0,w4,w5],[w1,w79,w3,w10,w0,w4,w5],[w1,w128,w3,w2,w0,w4,w5],[w1,w181,w3,w2,w0,w4,w5],[w1,w181,w3,w0,w4,w5],[w1,w80,w17,w3,w0,w4,w5],[w1,w80,w3,w2,w0,w4,w5],[w1,w182,w3,w2,w0,w4,w5],[w1,w182,w3,w0,w4,w5],[w1,w17,w3,w47,w0,w4,w5],[w1,w17,w3,w10,w0,w4,w5],[w1,w17,w3,w0,w4,w5],[w1,w17,w3,w0,w4,w5,w143],[w1,w17,w0,w23,w4,w5],[w1,w321,w3,w0,w4,w5],[w1,w183,w3,w2,w0,w4,w5],[w1,w184,w3,w2,w0,w4,w5],[w1,w38,w3,w40,w2,w0,w4,w5],[w1,w15,w3,w68,w2,w0,w4,w5],[w1,w15,w3,w2,w0,w48,w5],[w1,w15,w3,w2,w0,w41,w5],[w1,w15,w3,w2,w0,w42,w5],[w1,w15,w132,w2,w0,w4,w5],[w1,w15,w194,w2,w0,w4,w5],[w1,w15,w94,w2,w0,w4,w5],[w1,w15,w2,w71,w0,w4,w5],[w1,w15,w2,w0,w97,w4,w5],[w1,w3,w327,w2,w0,w4,w5],[w1,w3,w328,w2,w0,w4,w5],[w1,w3,w47,w2,w0,w4,w5],[w1,w3,w47,w109,w0,w4,w5],[w1,w3,w331,w10,w2,w0,w4,w5],[w1,w3,w106,w2,w0,w4],[w1,w3,w106,w2,w0,w4,w5],[w1,w3,w189,w2,w0,w4,w5],[w1,w3,w66,w10,w0,w4,w5],[w1,w3,w66,w2,w18,w0,w4,w5],[w1,w3,w332,w0,w4,w5],[w1,w3,w45,w2,w0,w4,w5],[w1,w3,w67,w12,w2,w0,w4,w5],[w1,w3,w336,w2,w0,w4,w5],[w1,w3,w192,w2,w0,w4,w5],[w1,w3,w193,w2,w0,w4,w5],[w1,w3,w193,w0,w4,w5],[w1,w3,w93,w2,w0,w4,w5],[w1,w3,w341,w2,w0,w4,w5],[w1,w3,w342,w2,w0,w4,w5],[w1,w3,w134,w2,w84,w4,w5],[w1,w3,w12,w40,w0,w4,w5],[w1,w3,w12,w63,w0,w4,w5],[w1,w3,w135,w10,w0,w4,w5],[w1,w3,w343,w2,w0,w4,w5],[w1,w3,w68,w10,w0,w4,w5],[w1,w3,w345,w2,w0,w4,w5],[w1,w3,w346,w2,w0,w4,w5],[w1,w3,w137,w10,w0,w4,w5],[w1,w3,w10,w2,w18,w84,w4],[w1,w3,w10,w2,w0,w95,w4],[w1,w3,w10,w2,w0,w96,w4],[w1,w3,w10,w2,w0,w46,w4],[w1,w3,w10,w2,w0,w48,w5],[w1,w3,w10,w2,w0,w85,w5],[w1,w3,w10,w2,w0,w215,w5],[w1,w3,w10,w2,w0,w42,w5],[w1,w3,w10,w2,w0,w112,w5],[w1,w3,w2,w350,w0,w4,w5],[w1,w3,w2,w199,w0,w4,w5],[w1,w3,w2,w352,w0,w4,w5],[w1,w3,w2,w356,w0,w4,w5],[w1,w3,w2,w357,w0,w5],[w1,w3,w2,w18,w207,w4,w5],[w1,w3,w2,w18,w209,w4,w5],[w1,w3,w2,w18,w139,w4,w5],[w1,w3,w2,w18,w83,w4,w5],[w1,w3,w2,w18,w212,w4,w5],[w1,w3,w2,w18,w84,w4,w5],[w1,w3,w2,w201,w23,w4,w5],[w1,w3,w2,w202,w23,w4,w5],[w1,w3,w2,w0,w366,w4,w5],[w1,w3,w2,w0,w367,w4,w5],[w1,w3,w2,w0,w206,w4,w5],[w1,w3,w2,w0,w369,w4,w5],[w1,w3,w2,w0,w370,w4,w5],[w1,w3,w2,w0,w372,w4,w5],[w1,w3,w2,w0,w211,w4,w5],[w1,w3,w2,w0,w140,w4,w5],[w1,w3,w2,w0,w46,w4,w5],[w1,w3,w2,w0,w376,w4,w5],[w1,w3,w2,w0,w377,w4,w5],[w1,w3,w2,w0,w378,w4,w5],[w1,w3,w2,w0,w213,w4,w5],[w1,w3,w2,w0,w379,w4,w5],[w1,w3,w2,w0,w380,w5],[w1,w3,w2,w0,w214,w5],[w1,w3,w2,w0,w381,w5],[w1,w3,w2,w0,w382,w5],[w1,w3,w2,w0,w383,w5],[w1,w3,w2,w0,w215,w5],[w1,w3,w2,w0,w385,w5],[w1,w3,w2,w0,w386,w5],[w1,w3,w2,w0,w216,w5],[w1,w3,w2,w0,w387,w5],[w1,w3,w2,w0,w388,w5],[w1,w3,w2,w0,w389,w5],[w1,w3,w109,w0,w4,w5,w143],[w180,w3,w2,w0,w42,w5],[w7,w62,w2,w18,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 149) (nx := stop_x_6) (decHints stop_P 7150 [0xe026e0d5f1e048e0,0x5e41e05e51e01e51,0x50042e01e46e0400,0x44001e41e041143e,0xe55e047e0441e040,0x1e41e01e41e51e05,0x1e047e04001e41e0,0x4001e41e041145e5,0x506fe01e43e0401e,0xe535531e53e0531e,0xe01e3b7e05e31e01,0xb3b41e031133e532,0x31133e50036e043,0xb1e0330043b3b41e,0x741e01e106fe03b3,0xdb005e11e03e747,0x4fe0db5c4dbdb48e,0x5e11e05e31e01e10,0xe106fe0cb4cb47e0,0xb005e11e05e51e01,0x506fe03b43b46e03,0xb3b0b1e05e51e01e,0x3b3b0b7e01e0b3b0,0xe03e153533e0100b,0x10db5c0040c0c45,0xc0c45e03e153533e,0x3531e0107b7b0040,0x40c0c45e03e1335,0x3e13e53e010db5c0,0x43b3b41e03b2e0,0x3e13e53e0103b3b,0xb0043b3b41e03b2e,0x1e01e59e043e03b3,0x1e47e05e41e05e5,0x5e51e01e19e013e,0x1e3b6e03b005e11e,0x5e31e01e19e013e0,0x3e01e0c7e05e11e0,0x1e05e71e01e19e01,0xe013e01e0c7e05e1,0x5e11e05e71e01e19,0x3e0440c0c6e00c00,0x1e05e51e01e59e03,0xba0e5a1e3b7e05e3,0xb4b3144112e4b554,0xb9bfb0df1af9baa4,0xb23f23f9b4b4b2b2,0xb0df4b0e9bc3f0e9,0x6a0df0562882f4ff,0xfbfb2cc0f9b4b9ba,0x2b2b95c95c55c55c,0x2b5c5c0d5c3c3c88,0xc9bc3f5c9badad2b,0xc0b23fc0fc0f23f5,0xf5c5c75f5c0b20f5,0x4b4b05f0c0df0c0d,0x9b224b0e04ba0e0a,0xb8f0dfaa92f75f9b,0xf2b3a0df3a0df0e4,0xf3a0df3cf2bf0ff0,0x1a94b90bf2f15ff2,0xb2b9b2b2b914ba90,0xc0df87f1e2ba2ba9,0xd2b73f4c0df0e2b4,0xaf36fbbd0302b0d0,0x60891df0590df207,0xb5f6fb78fa5f36fb,0xbc70f19b1ce2f36,0xbcce3f33fb30ccf,0x78f1108f32bcc3fb,0x90dfaaf36fb60bd0,0x8f85f18f3c5f0305,0xe01e18e0d5f18e07,0x6e02005e11e05e53,0x11acf600660061e4,0x5502abab22002c5f,0x7553af590f6b5570,0xa655677bc6b756b,0x220022b5c0e044a0,0x90f5c470f0110244,0xc08b1a0408e45c44,0x3b3b1e0a01a08b0d,0xe01010105050e0aa,0x2f8b0e5a040403b2,0x13b00993b3b1e0c,0x81e21e01e19e018e,0x2001e11e21e0585,0x4a91df31e21e023e,0x2c140bcce3f33fb3,0x35530bff0df89f0b,0xa40c0c41000e11e0,0xb1e065f8b0e1ba44,0xb0e1db008b8bdb8,0xb25e01011e065561,0x8b0e0107a22a2aba,0xb00b001db008b00,0x6362b63913690163,0xbcbbd2b83f2bf1e3,0x43301013303e3112,0x17146e3111e377e3,0x4141441441e2c3e4,0xb661e3a55a671e41,0xb3d0e9757b3d2bf7,0x3d2266763667f1f0,0x571fd8f71f2bf336,0x5500299b7816f579,0xe6bd005616f68,0xabab220021b111b6,0x55bc8551b0e50052,0xc1e8bc81b1b51bbd,0xdf1af15a2caf2bcb,0x6650c45115566cf0,0x50056556770e5665,0x61162abab220020e,0x732b3bc731e531e5,0x244220025001e547,0x5455bcf60f60f95f,0xe4330e5458af4554,0x5e25e51e454451c0,0x55e21e55e21e51e4,0x562b0e056de21e,0x54554e20024112b5,0xfb995e22b40e540e,0xb8c9b771e5fb9b9b,0x3f5c0e9b1c2e9b5f,0x1df0e5c3d3c3c88c,0xe50e0551193f40,0xf1ba5f2442200250,0x5e2f455454551b60,0xe454111c0e41e154,0x442250e251b8b111,0x44b1e454451b1c99,0x2b0e02b644184411,0x4e20024002ba00a6,0x61e05e22b0e4fb2b,0x102fe0105e61e01e,0x1e00b5b5b0b7e05e,0x2fe0105e61e01e6,0x369b5b5b9b7e05e1,0x5e01313003363687,0x2b5b0bdb0bd3f00b,0xb00b4e01002b0b0b,0x10b1db0e00b00b00,0x132e10e31b3300,0xbf7f101010e05e31,0x11e011e0bdb0b6c0,0xb010101107e1db1,0x2b72b86860bdb6c,0xbd7f02b2e05c112b,0x2b0e00b005b2bdb2,0x36362bdb1e02b5c0,0x12b0e10b00b02b0e,0xb1e15b2b6c2b1001,0x10e86862b6c2e12,0x5b2b5b2b02b3e14e,0x5b2b02b1e05b0e0,0xfe0105e61e01e61e,0x2b5b5b2b7e05e102,0xe0105e81e01e11e0,0xdf6e05b005e102f,0xe36362b5b5b2b0db,0x112b0e10b00b02b0,0x2b1e15b2b6c2b100,0x1e01e61e02b6c2e1,0xe05e103fe01005e6,0x1e61e02b5b5b2b7,0x5e102fe0105e61e,0xb769b69b5b5b9b7e,0xd0b3ad30b7a7aad0,0xb777b0b6b0b8b0ba,0x6366b0b70b0b71e6,0x110b0e10b0a0a0e3,0xb1e15b0b6c0b100,0x12e0156860b6c2e1,0xe05b0b5b0b00b3e,0x61e05b0b00b1e05b,0x102fe0105e61e01e,0x6462b3b3b2b7e05e,0x5e2f567af11a5fbd,0xf74f08f5e3f92b3,0x5005881df4495f56,0x58af5526b6b22002,0x5e3f560f0e56b71e,0x6b70e56b7553f9af,0x9b52bf0f06b6b1e7,0x52b0052b875f2b1b,0x552b52bbc72b2b5c,0x55c2b52b59b7559b,0x50e050052b77550b,0xb52b1e52b6b222b4,0x5c2b50b0e59b7559,0x552b776b73c2b99,0xb005c2b50e052b0e,0x9b7559b52b1e53b2,0x885c2b550b52b1e5,0xadbdbd5599773c2b,0xdfcccc5cc55cccc,0xcc0b5c2b8c8ccc0a,0xc8899cc0b20fcc0b,0x52b25f001df3c3,0x53b2b50e05001b2b,0xb59b52b558551b5,0xb3c2b1e81b2b0e5,0xb20021b110ba00a8,0xe81b70e85babab0,0xb0b0e70b80b0e84d,0xb700789c4d0b1e81,0x85b445b20021b111,0x89c0e84d0e81b70e,0xd1e84d81b1b0e71b,0xb112b7002b82b4d4,0x70e85b2ab2b20021,0x70b82b0e89b0e81b,0xb2b1e84d81b2b72b,0x8553665666b70e66,0xe53c80e52c31e56b,0x6566b6b887733991,0x3566566cb766350e,0xe53c80e54c32e52c,0xe686cbcb1e733991,0x71e5335665d16f80,0x3c3c2e8bc8661e37,0x80e6866b6b8990e8,0x77550e37866cb16f,0xbf0dfcb8663350e3,0xb6b8990e83c3c2e8,0xbc2e58551bbd6566,0xbcbc8581b1b3551b,0x509fbc558c8c51e8,0x66b8b36bcbc5959b,0xb24422882376e363,0x5e4d2f370e39b999,0x4332c8b334431e8b,0x3d2f02fe3ecf333e,0xe343341e31e8b5e4,0xcdc9b04fe300fe47,0x40e95e43e32c39bd,0xe45e320e42448484,0x342e2822446b6863,0x5e2601df22824438,0x3636228999b2ec28,0xa0df7b0e37335a5a,0xe903f0b7b4a0df4,0x341f3733e9f0b8bf,0xe600fd6f00f4a0df,0x35a5a338663d7670,0x77b7b0e771f7661e,0x8065990b7dbf41f7,0x882c0e81b7800b60,0x20021b110b20020b,0x70b50805582abab2,0x606bd0b1e81b0b0e,0x791df60065b5f550,0x52abab22002bd11,0x75656776b75ccf50,0x4211224427e0774,0xcc8441e02b2b443e,0x2b4b1e2b19f7b6af,0xb4b0b0b2b2be7f0b,0xbe6f101dfaa2b2b0,0x8b51e38b32bdcdc2,0x330b33fc98f3533a,0x8bfc8b8b7a0df38b,0x4008b0e133ed1e,0xbfb8b5a8b40c0c44,0xf6ffc0e3fc57f3af,0x8b538b8bdaf8b70f,0x8b2e48b44538b3fb,0xe4004008b0e1448b,0x1e31b30b6e4a10a2,0x1b331b11533a1b5,0xc4100100116b6b4e,0xdb000b8b8b0b40c0,0x4545450e1d54b0e1,0x5c1f5e3f5454500,0xd4b20e42441e040e,0x440be41e041d4b1,0xb530b0b1e404044,0xb0a1a2c0b530b3fb,0xe4a00a40140b0b40,0xb3fb0b530b0b02f,0x110b0bdb0b4e053,0x4aa440b0c410010,0xb1c8b8b116c11db0,0x11331bcc1b8b0af8,0x440499442202020,0x44001e8b2e411404,0xc88f5e368b6441bb,0xdf8b06060338b33f,0x303303998bcb490,0xc8bcb8b85f1b1b8b,0x5ffc1bb34001e8bf,0xe0177137088b8783,0xb0040e010e099445,0x6db8b1e01bb14008,0xe011330033636873,0xb1c1c9b0cabab0c4,0x2c00c00c4e01009,0x7870012c10c0e02c,0x11770078b3f0b78,0xb0b2b0cabab0b4e,0xb00b00b4e01002b,0xc010b10c0e00b0,0x35000e5005636560,0x1003993b3b2e0353,0xfbfb00a003b044e0,0x8b0e50030b33b0e0,0x499442e040e50055,0xe010a04044e0100,0x5005636560040b44,0x3b3b2e0153350015,0xb03b042e0110010,0xb0012c13b0e08b0,0x1a1a2c0b53530b,0x1e4a00a41140b0b,0x11550050b59e41e,0x1100102b2b3b0b2e,0x3b0e0a0400b042e0,0xb5a30b003b010b1,0x30b33d333d335a3a,0x1330b0b30b5afba3,0xb0c4400470f30b0e,0xc80df3fc99f0e340,0xafba335a5a30b07f,0x30b0e1330b0b00fb,0x1e040b0c4400470f,0xe30b345fb01df33b,0x39b0df33533a0b51,0xf0b0b30b0e30bfc3,0xc4400401130b0b20,0x35a0bafbfb0b40b0,0xe8fef0df0e3fcfbf,0xe52c2e55e052c1e5,0x4b2c4b1e3b2e0301,0x61e3b00fe044e02c,0x2b0e030e50056365,0xb042e01100302b,0xb33b0e0a00fbfb0,0x1b0bfb11b0e0b003,0xb0e01000b0b1400,0x42e1501df6c2e144,0xb8b0b6ced0b2e1eb,0x2e41b97fcc3a1df1,0x2e41b8b1bcc2e411,0x10141e8b2e41140,0x41414144144116e4,0xf3388f9e388f331e,0xb1b8b02e3ed5e388,0x1e8bfc8bcb8b5af1,0x1dffc5e343303033,0xb1b2c1b55fcb1bc0,0x40b0bcb8b8b2c1b8,0x9f40e14414aa001b,0x1410044140e1400b,0x33535330b440b0e,0xb2e1000ba0ba0b10,0x110101e1db170f0,0xb0bdb0b0040b0c40,0xb4a4a001b0b53530,0xdb1b2f0b2e1000b0,0xc400116c10101e1,0xb2c0b0bdb0b0040b,0xb0b4e40b5353b7f0,0x2e4100b01410e40,0x3530b0b0aa15e404,0xb0b4a4a001b0b5,0x1e13b1b2f0b2e10,0x40b0c400113b101,0xe56cf0b0e53b0b0,0x2b2b44041e0500,0x42e040b4412e04,0x10e31b330a010404,0xc10010e05e31002e,0x10c111e011e2c1e0,0xb1e0c010101107e,0xb1002e17a7f1b1b7,0x10e071b70b71b71,0x11e0b0c0b0c0b10,0x101100c7e10c111e,0x50b1e5440c0b0101,0x5e0b2e00b05e55e0,0x7571e0b00fe044e0,0x575757547e054b7,0xb44b4b4bb2e04b2e,0x4db46e0eb4ce01e4,0x7e010115055656db,0x3b3e01a99a2abab2,0x560018b13b008b00,0x353350055055360e,0x3a99a2abab27e010,0x8b33b008b003b3e0,0x8f2e353658b56003,0x6010301130b33fc9,0x5a8b2abab2200206,0x8b8b7a0df33a558b,0x627ffc33ed1e8bfc,0x1040e50568b60e5,0x44e04a11a24427e,0xb9b2b0048b44008b,0xb0901018bbb0b9b2,0x2b2b02b02b02b914,0xba3ffc2b2b3b2b00,0x68b658b562b8b8b2,0x104011442c8b70f5,0xa00a244220020220,0xe560b2e48b8b3e4,0x1533500511505536,0xb992b2abab27e010,0x3b13b2e03b4e0102,0x52c1e50012c12c1,0xe3b5e01e52c2e55e,0xb00fe03b4e01e2c1,0x1df55a1df595f1e3,0xf43f9af55cff9f76,0x44220024b004b460,0x6ae460f1e40b0e42,0xa9b2b562b652b5,0xb2b22b42200242ba,0x42b1e40e2b1e40b2,0x5115560b60e562b4,0xaa2b2abab27e0101,0xb2e00b00b4e0102b,0x3b010b10b13b13,0xb5e05e55e050b1e5,0x6e03b7e00b4e05e0,0x4410e4043e51e0b,0x3b20e01e24e025e,0xf08f577f5a5f221e,0x94094090411bb461,0x2002441104b04b49,0x25e01e55e4112442,0x1e41e25e0401e51e,0xe51e26e027e024e0,0x25e02004410e4043,0xe25e01e5003e25e0,0xe41e21e042e01e51,0x26e0228e03b22e01,0x401e51e25e01e51e,0x2be02b442b1e25e0,0x562b652b561e26e0,0x24002ba00a9b2b,0x657565e22b0e44e2,0xbab2ce010117560b,0xb00b3e012aa22a,0x20200db010b1db0e,0xf16b11ac0f8b38b0,0x9b7786862b9040c7,0xbab9b1e02af119b0,0x70e09b0e02c005ba,0xe07d117d07d77878,0x7d0e07d005b445b1,0x2b72b8782b00db00,0xb2ab2b1e05c112b0,0x8c002b0e00b005,0x3b2b005c2b02b55,0x3b02b5c0a1e00b0e,0x9b09b55662b3b1e0,0x2c003b3b006a0df,0x5c2b02b55660090,0xb1e02b5ca2e00b0e,0x9000d02b4b2b2b3,0x5c2b552b3b1e0a1e,0xb000b002b3b02b00,0xb1e00e5656a0e03,0xbab21e05c112b0e0,0x62b3b1e02b5c0022,0x112b1e042e00e565,0x402b40022b421e04,0x41e00e56562b41e0,0x1e21e04112b0e0,0x1e03e5221e0202b4,0x1e21e041140e04,0xa0bdc0221e02044,0xe05e51e012b18b01,0x2b42b9e042e01e21,0x2001e21e01e21e04,0x2e041e02e56562e0,0x42b001e21e04112b,0x62b561e23e0202b4,0x232b330a0a33563,0xfa01df3322bab220,0x36369b6334b0e337,0x313bb9b2e388f88f,0xb3b00399309090e0,0xbcc9bf8f901df333,0x324b001569b0b9bc,0xe61e09b1cf32023d,0x2fe0301e61e21e01,0x60b1e27e01e31e20,0xb63d663d32e62b0e,0x32b0e11e30a0a662,0x80df6622bab22002,0x204cf12112659bfc,0x130e031e03e62b1c,0x21e033001e21e031,0x31131e032e03e62,0xb1e0330022bab21e,0x302e5360e56053b2,0xab24e00b2e032e01,0xb33b1e02baa2b2ab,0xb1e53e030b30b33,0x5e0b02fe05e51e05,0xb560e30b31e0b7e0,0xd33bd332c3353650,0xb0b0e301013130bb,0x20636000e0b20f0,0xa0ba550b2abab220,0x56abf2bf330b0b35,0x112b1e0fb2e00e56,0xbfb0022bab21e0fb,0xe00e56562b3b1e02,0x21e01b112b0e00b1,0x2b1e01b2b0022bab,0x2cf12b12b0e10b3b,0xb8b662b4112120e1,0xe91bcb1b33060601,0x1b00f1b2230031b0,0xdb3b04b8e057571b,0x2dc0e00b990b3bdb,0xb1b2b1b2b00db02,0xb001191109010e01,0x2b6c1e16c0e142b2,0x12b0e10b02025656,0x12b0e122bab22002,0x109010e010b33661,0x569bcb3e14400191,0x212b110a0a1b2b56,0x116c0e122bab2200,0x41e01400e565605,0x1aa124424e00b44e,0xb1e1b004040b4400,0x400191109010e01b,0x886c6c1e16c0e14,0xb412b0012b0e10b0,0xbaa33114112b2b12,0x2b10e010012b0e10,0x3662b0c2e12b115b,0x10e010012b0e10b3,0xb2b0c2e12b115b2b,0x12b0e10b00331b2,0xe12b113b2b10e010,0xb0e36362b0c116c1,0x219b0e12c02c09,0xe19b1e10cabab0c2,0xa1b0b81b80b0c0c2,0xb200210b0e10b0a0,0xc2e10b1e10cabab0,0x2b1b2b81b82b0b0,0xb100112b0e10b00b,0x10c112b1e142bab2,0x1b2b81b82b2b0c1e,0x212b0e10b00b02b,0xc112b1e142ab2b20,0x63659b562b0c1e10,0x9b39b07b09b335,0x39b1e33babab3b6b,0x10b10b5656cc9b44,0x20020b1010102021,0x56560e10012abab2,0xa0a330b1e33d3d3,0x12abab220020909,0xcc5656bbf701df10,0x904090a0a0e40bdc,0x244220024dc440dc,0xe010e56563e41001,0xe022bab21e01e14,0x722e03e21e43e03b,0x41e0201e200fe01e,0x10e011e01e20201e,0xe016620e021e02b1,0x20e05b0b00b1e10,0x10e0188665b0b90e,0x21e020e05b2b02b1,0xe143e0188185b2b0,0x84490e020e044041,0x5b2b02b1e12e011e,0x885b2b021e020e0,0x2e021e02b1e11e01,0x111e2a20e11b2b42,0xa22446691211e212,0x99284e28244842e2,0x2e03e14e01262622,0xb2b0022bab21e05b,0xb9b7726269b6005,0xb2e013d19b2e03d7,0x56561e02abab2006,0xb25e01121215e010,0x103e65b2b0022ba,0x22bab25e03e13e,0x3e12e0126265b2b,0xb0022bab21e05b2e,0x215e0108826265b2,0xbab21e05b2e01121,0x18856565b2b0022,0x1e05b2e01121214e,0x2c0b5b2b0022bab2,0x101411e4565642c,0x440b420200b0b0e4,0x60aa024421e40202,0xb2e03e14e010e565,0x3b2b0022bab21e03,0x3e10225e01565602,0xb221e01e21e022e0,0xa0a111b1b565611,0x116c1020215c0101,0x1b060601102abab2,0x21b1b11b11b06065,0xabab21e8bcbc8020,0xe5656bcbc05502,0x21e03b2e03e15e01,0x13e63b2b0022bab,0x22bab25e03e14e,0x5e61e01e61e03b2b,0xeab7e05e102fe010,0x105e51e01e11e01,0xab6e0ab005e102fe,0x105e51e01e11e01e,0xb6e0ab005e102fe0,0x1e01e61e02babab2,0x7e05e102fe0105e6,0x5e61e01e61e01eab,0xb2b7e05e102fe010,0xe81e01e11e02baba,0xab005e102fe0105,0x1e11e02b4ab2b6e,0x5e102fe0105e81e,0x1b1b0b1eab6e0ab0,0xb2b1eab21121e10b,0x1eab21123e12b1b1,0x25e121122b0b0b2b,0xab2b121211221ab2,0x305e61e01e61e022,0x1eab7e05e302fe0,0xe01e61e21e01e61e,0x1e27e01e31e202f,0xfe0305e61e01e61e,0x2babab2b7e05e302,0x1e622661e01e61e0,0x51eab7e05e302fe0,0x25e01410e44e043e,0x107e81e01e13e03e,0xb6e05b005e102fe0,0xba771b0b2b5b5b2,0x30b1b0b51b51e0ba,0xfc773c9f0b1bfb0b,0xbcb0b1b0b1b0b1b,0xb0b71b1bfc1b777b,0x56f0b70]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 503 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w219,w6,w1,w3,w2,w0,w5],[w220,w8,w1,w2,w0,w4,w5],[w16,w6,w1,w3,w2,w0,w5],[w16,w35,w1,w3,w2,w0,w4,w5],[w16,w13,w1,w3,w2,w0,w4,w5],[w16,w25,w1,w3,w2,w0,w4],[w16,w8,w1,w3,w2,w0,w4,w5],[w16,w8,w1,w2,w0,w4,w5],[w16,w20,w1,w3,w2,w0,w4,w5],[w16,w32,w3,w2,w0,w4,w5],[w16,w1,w7,w3,w2,w0,w4,w5],[w16,w1,w7,w2,w0,w4,w5],[w16,w1,w38,w3,w2,w0,w4,w5],[w16,w1,w15,w3,w2,w0,w4],[w16,w1,w3,w12,w2,w0,w4,w5],[w16,w1,w3,w10,w2,w0,w4],[w16,w1,w3,w2,w0,w23,w4,w5],[w27,w6,w1,w3,w2,w0,w5],[w27,w28,w1,w3,w2,w0,w4,w5],[w27,w13,w1,w3,w2,w0,w4,w5],[w27,w8,w1,w2,w0,w4,w5],[w27,w11,w1,w3,w2,w0,w4,w5],[w27,w32,w1,w3,w2,w0,w4,w5],[w27,w9,w1,w3,w2,w0,w4],[w27,w1,w3,w12,w2,w0,w4,w5],[w21,w6,w1,w3,w2,w0,w5],[w21,w28,w1,w3,w2,w0,w4,w5],[w21,w35,w1,w3,w2,w0,w4,w5],[w21,w19,w1,w3,w2,w0,w4,w5],[w21,w20,w1,w3,w2,w0,w4,w5],[w21,w31,w1,w3,w2,w0,w4,w5],[w21,w11,w1,w3,w0,w4,w5],[w21,w32,w1,w3,w2,w0,w4,w5],[w21,w9,w1,w3,w2,w0,w4],[w21,w1,w38,w3,w2,w0,w4,w5],[w21,w1,w3,w2,w18,w0,w4],[w21,w1,w3,w2,w0,w23,w4,w5],[w30,w6,w1,w3,w2,w0,w5],[w30,w35,w1,w3,w2,w0,w4,w5],[w30,w25,w1,w3,w2,w0,w4],[w30,w19,w1,w3,w2,w0,w4,w5],[w30,w8,w1,w3,w2,w0,w4,w5],[w30,w8,w1,w2,w0,w4,w5],[w30,w31,w1,w3,w2,w0,w4,w5],[w30,w11,w1,w3,w2,w0,w4,w5],[w30,w1,w7,w3,w2,w0,w4,w5],[w30,w1,w7,w2,w0,w4,w5],[w30,w1,w3,w10,w2,w0,w4],[w30,w1,w3,w2,w0,w23,w4,w5],[w145,w1,w3,w2,w0,w23,w4,w5],[w221,w6,w1,w3,w2,w0,w5],[w88,w6,w1,w3,w2,w0,w5],[w224,w6,w1,w3,w2,w0,w5],[w89,w6,w1,w3,w2,w0,w5],[w146,w6,w1,w3,w2,w0,w5],[w6,w28,w1,w3,w2,w0,w5],[w6,w35,w1,w3,w2,w0,w5],[w6,w13,w1,w3,w2,w0,w5],[w6,w25,w1,w3,w2,w0,w5],[w6,w19,w1,w3,w2,w0,w5],[w6,w8,w1,w3,w2,w0,w5],[w6,w8,w1,w2,w0,w5],[w6,w20,w1,w3,w2,w0,w5],[w6,w36,w1,w3,w2,w0,w5],[w6,w31,w1,w3,w2,w0,w5],[w6,w11,w1,w3,w2,w0,w5],[w6,w32,w1,w3,w2,w0,w5],[w6,w78,w1,w3,w2,w0,w5],[w6,w9,w1,w3,w2,w0,w5],[w6,w1,w7,w3,w2,w0,w5],[w6,w1,w7,w2,w0,w5],[w6,w1,w38,w3,w2,w0,w5],[w6,w1,w185,w3,w2,w0,w5],[w6,w1,w15,w3,w2,w0,w5],[w6,w1,w3,w188,w2,w0,w5],[w6,w1,w3,w12,w2,w0,w5],[w6,w1,w3,w69,w2,w0,w5],[w6,w1,w3,w10,w2,w0,w5],[w6,w1,w3,w2,w18,w0,w5],[w6,w1,w3,w2,w0,w23,w5],[w6,w1,w3,w2,w0,w384,w5],[w6,w1,w3,w2,w0,w5,w393],[w6,w1,w3,w2,w0,w5,w72],[w6,w1,w3,w2,w0,w5,w49],[w43,w1,w3,w2,w0,w23,w5],[w43,w1,w3,w2,w0,w5],[w73,w1,w3,w2,w0,w5],[w237,w1,w3,w2,w0,w4,w5],[w100,w8,w1,w2,w0,w4,w5],[w100,w1,w3,w2,w0,w4,w5],[w238,w1,w3,w2,w0,w4,w5],[w239,w1,w3,w2,w0,w4,w5],[w242,w1,w3,w2,w0,w4,w5],[w28,w8,w1,w2,w0,w4,w5],[w28,w32,w3,w2,w0,w4,w5],[w28,w9,w3,w2,w0,w4,w5],[w28,w1,w7,w3,w2,w0,w4,w5],[w28,w1,w7,w2,w0,w4,w5],[w28,w1,w15,w3,w2,w0,w4,w5],[w28,w1,w3,w10,w2,w0,w4,w5],[w28,w1,w3,w2,w0,w48,w5],[w243,w1,w3,w2,w0,w4,w5],[w35,w8,w1,w2,w0,w4,w5],[w35,w20,w1,w2,w0,w4,w5],[w35,w9,w1,w3,w2,w0,w4,w5],[w35,w1,w3,w10,w2,w0,w4,w5],[w35,w1,w3,w2,w18,w0,w4,w5],[w248,w1,w3,w2,w18,w0,w4,w5],[w114,w1,w3,w10,w2,w0,w4,w5],[w114,w1,w3,w2,w0,w4,w5],[w13,w11,w1,w3,w0,w4,w5],[w13,w9,w1,w3,w2,w0,w4,w5],[w13,w1,w7,w3,w0,w4,w5],[w13,w1,w7,w0,w4,w5],[w13,w1,w15,w3,w2,w0,w4,w5],[w13,w1,w3,w12,w0,w4,w5],[w13,w1,w3,w2,w0,w41,w5],[w44,w1,w3,w2,w0,w4,w5],[w25,w8,w1,w2,w0,w4,w5],[w25,w34,w3,w2,w0,w4,w5],[w25,w9,w1,w3,w2,w0,w4],[w25,w9,w1,w3,w2,w0,w4,w5],[w25,w1,w7,w3,w2,w0,w4,w5],[w25,w1,w7,w2,w0,w4,w5],[w25,w1,w15,w3,w2,w0,w4,w5],[w25,w1,w3,w10,w2,w0,w4,w5],[w25,w1,w3,w2,w18,w0,w4],[w25,w1,w3,w2,w18,w0,w4,w5],[w25,w1,w3,w2,w0,w42,w5],[w25,w180,w3,w2,w0,w4,w5],[w251,w1,w3,w2,w0,w4,w5],[w74,w1,w3,w10,w2,w0,w4,w5],[w74,w1,w3,w2,w0,w4,w5],[w55,w1,w3,w2,w0,w4,w5],[w102,w1,w3,w10,w2,w0,w4,w5],[w52,w1,w3,w10,w2,w0,w4,w5],[w52,w1,w3,w2,w0,w4,w5],[w91,w1,w3,w2,w0,w4,w5],[w117,w8,w1,w2,w0,w4,w5],[w117,w1,w3,w2,w0,w4,w5],[w259,w1,w3,w2,w0,w4,w5],[w260,w1,w3,w2,w0,w4,w5],[w19,w8,w1,w2,w0,w4,w5],[w19,w32,w3,w2,w0,w4,w5],[w19,w9,w3,w2,w0,w4,w5],[w19,w1,w7,w2,w0,w4,w5],[w19,w1,w3,w67,w2,w0,w4,w5],[w19,w1,w3,w12,w2,w0,w4,w5],[w19,w1,w3,w10,w2,w0,w4,w5],[w19,w1,w3,w2,w18,w0,w4,w5],[w19,w1,w3,w2,w0,w4,w5,w394],[w19,w1,w3,w2,w0,w112,w5],[w155,w1,w3,w2,w0,w4,w5],[w264,w1,w3,w2,w0,w4,w5],[w14,w1,w7,w2,w0,w4,w5],[w14,w1,w3,w2,w0,w4,w5],[w14,w7,w2,w0,w4,w5],[w14,w3,w2,w0,w4,w5],[w120,w8,w1,w2,w0,w4,w5],[w120,w1,w3,w2,w0,w4,w5],[w53,w8,w1,w2,w0,w4,w5],[w53,w1,w3,w10,w2,w0,w4,w5],[w53,w1,w3,w2,w0,w4,w5],[w8,w20,w1,w2,w0,w4,w5],[w8,w36,w1,w2,w0,w4,w5],[w8,w31,w1,w2,w0,w4,w5],[w8,w173,w1,w2,w0,w4,w5],[w8,w32,w1,w2,w0,w4,w5],[w8,w9,w1,w3,w2,w0,w4,w5],[w8,w9,w1,w2,w0,w4,w5],[w8,w1,w7,w0,w4,w5],[w8,w1,w38,w2,w0,w4,w5],[w8,w1,w15,w2,w0,w4,w5],[w8,w1,w3,w2,w18,w0,w4,w5],[w8,w1,w133,w2,w0,w4,w5],[w8,w1,w61,w2,w0,w4,w5],[w8,w1,w2,w18,w0,w4,w5],[w8,w1,w2,w0,w82,w4,w5],[w8,w1,w2,w0,w23,w4,w5],[w8,w1,w2,w0,w4,w5,w142],[w8,w1,w2,w0,w4,w5,w72],[w8,w1,w2,w0,w4,w5,w49],[w24,w1,w3,w2,w0,w4,w5],[w267,w1,w3,w2,w0,w4,w5],[w269,w1,w3,w2,w0,w4,w5],[w20,w11,w1,w3,w2,w0,w4,w5],[w20,w9,w1,w3,w2,w0,w4,w5],[w20,w1,w7,w2,w0,w4,w5],[w20,w1,w17,w3,w0,w4,w5],[w20,w1,w3,w47,w2,w0,w4,w5],[w20,w1,w3,w10,w2,w0,w4,w5],[w20,w1,w3,w2,w0,w4,w5,w143],[w20,w1,w3,w109,w0,w4,w5],[w20,w1,w2,w0,w23,w4,w5],[w121,w1,w3,w2,w0,w4,w5],[w36,w11,w1,w3,w2,w0,w4,w5],[w36,w9,w1,w3,w2,w0,w4,w5],[w36,w1,w7,w2,w0,w4,w5],[w36,w1,w79,w3,w2,w0,w4,w5],[w36,w1,w3,w12,w2,w0,w4,w5],[w36,w1,w3,w10,w2,w0,w4,w5],[w36,w1,w3,w2,w18,w0,w4,w5],[w122,w1,w3,w2,w0,w4,w5],[w276,w1,w3,w2,w0,w4,w5],[w37,w1,w7,w2,w0,w4,w5],[w37,w1,w3,w2,w0,w4,w5],[w56,w1,w7,w2,w0,w4,w5],[w56,w1,w3,w2,w0,w4,w5],[w164,w9,w1,w3,w2,w0,w4,w5],[w76,w1,w3,w2,w0,w4,w5],[w165,w1,w3,w2,w0,w4,w5],[w65,w9,w1,w3,w2,w0,w4,w5],[w65,w1,w3,w2,w0,w4,w5],[w284,w1,w3,w2,w0,w4,w5],[w58,w1,w3,w2,w0,w4,w5],[w285,w1,w3,w2,w0,w4,w5],[w286,w1,w3,w2,w0,w4,w5],[w287,w1,w3,w2,w0,w4,w5],[w170,w1,w3,w2,w0,w4,w5],[w31,w11,w3,w2,w0,w4,w5],[w31,w1,w3,w12,w2,w0,w4,w5],[w31,w1,w3,w10,w2,w0,w4,w5],[w31,w1,w3,w2,w18,w0,w4,w5],[w292,w1,w3,w2,w0,w4,w5],[w172,w1,w3,w2,w0,w4,w5],[w173,w1,w3,w2,w0,w4,w5],[w295,w1,w3,w2,w0,w4,w5],[w77,w1,w3,w10,w2,w0,w4,w5],[w77,w1,w3,w2,w0,w4,w5],[w11,w32,w3,w2,w0,w4,w5],[w11,w9,w3,w2,w0,w4,w5],[w11,w1,w7,w3,w0,w4,w5],[w11,w1,w38,w3,w2,w0,w4,w5],[w11,w1,w15,w3,w2,w0,w4,w5],[w11,w1,w3,w2,w18,w0,w4,w5],[w11,w1,w3,w2,w0,w4,w5,w72],[w297,w1,w3,w2,w0,w4,w5],[w32,w1,w7,w3,w2,w0,w4,w5],[w32,w1,w7,w2,w0,w4,w5],[w32,w1,w15,w3,w2,w0,w4,w5],[w32,w1,w3,w10,w2,w0,w4,w5],[w34,w1,w3,w2,w0,w4,w5],[w34,w3,w2,w0,w4,w5],[w301,w1,w3,w2,w0,w4,w5],[w59,w1,w3,w2,w0,w4,w5],[w59,w3,w2,w0,w4,w5],[w126,w1,w3,w2,w0,w4,w5],[w9,w1,w7,w3,w2,w0,w4,w5],[w9,w1,w7,w2,w0,w4,w5],[w9,w1,w38,w3,w2,w0,w4,w5],[w9,w1,w15,w3,w2,w0,w4],[w9,w1,w15,w3,w2,w0,w4,w5],[w9,w1,w3,w94,w2,w0,w4,w5],[w9,w1,w3,w12,w2,w0,w4,w5],[w9,w1,w3,w10,w2,w0,w4],[w9,w1,w3,w10,w2,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 503) (nx := stop_x_7) (decHints stop_P 18961 [0x81df6b1e230f84e2,0xe210e2ac20200e2a,0x4ae25b2244f0e240,0xb1e21e41e6b7c6e2,0xb8c8c7c1e23e41e6,0xe053e03e23e41e2d,0x3b8e0b12dffd0050,0xbe0fd3e04b0040e0,0x3b1e05e51e01e50d,0xe3b7e04bdc4bdc1e,0xc26b5b8c5b7c26b1,0x7c0707ac8c30f7c7,0x5f7c11b11b7c8cac,0x6b0e826b080826bc,0x5d776b6b30f8842f,0x8c6b0e3ccb1b1b6b,0xb81b87875d7c6b7c,0x7c7c30f0e862f881,0xf71b792f33f7c1e8,0x7c8c7c1f7c788752,0x8c1b43f7c1b881b7,0xb006886b886b1b7c,0x80b0086867c1df88,0x21b111baa8b0e07a,0x4c5865528bec2200,0xd88551b338786685,0x9890e83c3c8896f4,0x71b8550b2c0e89b9,0x1e81b1b778b78558,0x36364830068b6b,0x30e03231137000e3,0x354c58683230c242,0x6f4d880e38755866,0x9b99890e83c3c88a,0x3353f3781e3880e3,0x1e85d8335d1e3877,0xe926e98998996b6b,0x84c50e80e9ec9920,0x4e80e91b2e874e85,0x71b785d00fe83c3c,0x81e1b1e81e71e81e,0x6564b530062e88c8,0x53005005a5353005,0x55430c340033113a,0x54d5758530e56556,0x1e576f9b5599553c,0x735522f31e533553,0x5a2f0d55cb5bc575,0x5bcbc1e73350ddc5,0xe31313e305334b30,0x540e30c0e3430302,0xc5cb57575322f34e,0x535374f0d50ddc5b,0x53340f5340f53533,0xe0dfbcbe30d1e533,0x77dc770d752fcb73,0xf006cbbcdccbbcbc,0xf005656432df590,0x232df1190f500559,0x526b6b0e26b0e072,0xfb4f55331e565565,0x5599553c56b575c4,0xe590f6b55766f9b,0xf94f0e56b81e584f,0x66b6b8877bc6b790,0x3e60601e60638f1e,0x620e620e60600e63,0xe64b0df664c7e686,0x2c73c78873e372f7,0xbe3772f1c763f9b7,0x9b862f6b84b0df3c,0x3c3c1c3c3c886b88,0x6c92df8b36a6339b,0x3382df03aa3aa363,0x2df331bb133aa330,0xb5655430c34003f7,0x33fc6d4e356364c8,0x3c6b888b55330b55,0x8b981f9b8b3c8b4d,0x1b8b22f353359b99,0xb8bfc8bcb8b84f1b,0xbc738bed0e8b81f8,0xc7733ffc332c0b33,0xe3872df3a1e38b2,0x82df0e313bb11e3a,0xe30c0e3431310e3f,0x36d9e36d33fb3340,0xb8b322f36d6e36d3,0x8bfc8bcb8ba4f1b1,0x3f1e38bed8b8b81f,0xb0e0dffc7e3fc335,0x8b1b1b2c1b92fcb1,0xf8b8b00f2c1b1b,0x8b00600722670bcb,0x2ea2df118ba00a22,0x756565528b6b2200,0x7338b887550b6b0e,0xe70e979b78b73c55,0xb2c0e78b588578b0,0xe510f998b6b88778,0x59b559bae9050590,0xf57563f759b59b3e,0x5980df9b10f59b10,0x81f9b81f81f9b0e9,0x3c9b81f87879ba8f,0x8b581f8b3c8c9bfc,0x4f58b58b5757a2f5,0x980dfc0f8cc0f77d,0xf980df7980df8c8c,0x1132264b000e37c1,0x2df330e133223616,0x3230c0e2301032dc,0xb1b1e31b1b356568,0xe3803fd4f3351b58,0xe91b9b1b6b1b3c0,0xb1b0e36b38330e1b,0xe93996b6b881b1b6,0xc9943e919199fb3,0x3dd6e353353e30e9,0xfdcdc81f9b0e3dd3,0x1b1b2c3e32c39b81,0x9b0e98ccbcb8c94f,0x9bcb3c9bdc81b81b,0x1b1e0df8c5e33c8c,0xe00e580f1b43fcb,0xe0821b111ba580f,0x6005656ae2df280f,0xecec26f2df580f00,0xc54c556565658552,0xc2e58551b0e580fb,0xc8581b1b3551b55b,0xf4d553c3c51e8bcb,0x6b5995586f9b5561,0x2ac5b7b5bdb27b6b,0xcac8730f8ac7ac7b,0xbacac7b7af881dfa,0x7bbafac17b1acac7,0xb77b6f0e02ac1e02,0xdb7ddbc6f7b007bd,0x7007db8c8c7c0e7b,0x5f7c700777d7f4f,0x4f07b0ac7b77c8c7,0x15f7c1e0ac7b1e0e,0xc07c7c8c8c7c7d00,0x60e0a0a6b01c1e08,0xc111c09b661c5857,0xe070e024d4d21e0c,0xd6fdb1e0cc04b2,0x1c705000b0907b3b,0x5e09b02c7773f1c7,0xb0e8730e0a0a404b,0xe04b114b04bfaf34,0x2e07050e024b0c21,0x7b3b00e6fdb1e04b,0xb001d4b01e70b090,0xdb0db4b04b2e04,0xaa5540f5a5aa4baa,0xa4ba1a10eae02df3,0x40ea0c0ea4a1e0a,0x3b03b2e00ea5051e,0x754b50e4b04b0d0,0xdc583fcc5bc53b50,0xb4b4b3b4b004b50d,0xfdb01f0df3b1e4b3,0xd3bdc3b0dc00d0e4,0x4bafbafbfb4b66a0,0xe4b664b5fb54b0e6,0xc441144b314b11c1,0x55a00a4b4b5544b0,0x1c6b0df3bd8f001c,0xb4b54b4b0b990b3b,0x3f0e1cf1ff1f1c54,0x50e4b2c4b4b1c1c9,0xdf1c4b4bbc779b5,0x1ca8a88722af4f6b,0x1c79b661c5857622,0xe024d4d22002cc11,0x73b5574b71ca00a1,0x571c007990b71c,0x9b72c72f1c1e71c5,0x554c59590e50e700,0x99362df2e910f1e9,0xb05050b0e93c5e98,0xbbd770bbd0bbd0b0,0x20f520f558c0bbd0,0xf57f1f51c593f1c5,0xc51c58c1c573f7f1,0x75783f50b520f0b8,0x8ccc7725f50b50b5,0xd90df8c8cd90dfcc,0x1b84b3705fd90df7,0x22a4b4b172df34b8,0xb114b224b11a114b,0x51c0024b0c220024,0xe4b0a0a03f25f51c,0xdf3b4b4b0003f000,0x903f0b3be90dfe90,0x4b004bc8f0b6bf0e,0xf15ff2fe90df4bdb,0x8c245b8c5b6c24f2,0xc8c6af7c81b81b7c,0xd7c7cac7c08c07ca,0x41b40e1240101248,0xbeb441146c46c4cb,0x6f1b35f6c448c44e,0x141b8d1107f1b1bf,0xd1b7c8c1b45f7c41,0xc7c41148d8d118d8,0xc1e17c7c1e17c8c8,0x96b11c0011441447,0x1c6635851b600191,0xb21c0e01219b2c00,0x170f130e124d4d26,0x1eb411cbf0c5e14b,0x130e13bbf1c11991,0x1c4e19b111b2e31b,0x9198c1df18b001cb,0x10ba00a1b551b001,0xffb1e128bec22002,0x1bb0e14137f31112,0x411dbf0c1e19bf0e,0x11babf8b119911eb,0xb4b6c14b1e11b1b,0x1df31c0096c8b4e1,0x630e51c60039391f,0x3b6b006b39ba00a6,0x33113fb2e33b4d4d,0x3eb43309f0c33411,0xf31c1e34b0e31c99,0xe39b331c2e312f12,0x1c1c17ff6fce0df0,0x949532df45c009cb,0xa132df5590f004,0x40e240e0ad2490fa,0xbb1441134fb31124,0x70f5c994e4f8f441,0x4414b10e490f55f4,0x3e4de0df0e41190f,0x550e63559558b669,0x3b6b008b30ba00a6,0x33113fb2e33b8b4d,0x4b38b993430c3411,0xbad35ffc0e30b7e3,0xfb4cfb1cfb3cb8b8,0x1c35fb51cfb31c35,0xeb1c81b81b1c2c3e,0xbbb1e3ebeb1c1ceb,0xfb3fb3fb3fb3fb3b,0xcfbfb3fbfb1c3fb3,0xfb3fb3fb3fb3fb31,0xfb33fb27f1c33fb3,0xbcbeb70f1b1b2c1c,0xdfeb9b1c1c9bebc,0xa3f9beb07fcb1b9e,0xeb1c1ceb1b1c1c1b,0x23939831b229cb9b,0x2c001c6851b56632,0x2440e240801b239b,0x34331134b31b31e1,0xe31b1b99390e3434,0x119b2e31b3433113,0xe959950e93993e43,0x93c5e989939920f3,0xc3343e313314e30e,0x4e327f3e312f2e30,0xb1bad3e38c5e312f,0xc5e38ccbcb8c55f1,0xb1b45fcb1bae0df8,0x4009008b2292c558,0x442200240ba00a22,0x18bad42c43fb3112,0x14b448b995e41141,0x147e94e4110b0e41,0xad20e9299010190e,0xe411a3f41b17f1b,0x4e4114e411443443,0x914143e14113e411,0x1b551b414416e40e,0x2ad0e012180fa00a,0x5c0010019199e2df,0x1b112ecec25f2df1,0xe14b111b1bfb1131,0x3e180f1e16c6c140,0xc11eb42e1be0df6c,0x911741df5c11e8f0,0x1e230f89e26c6c19,0x2ac21e022681df6b,0x2e20e00e240e210e,0x2281148007be200,0x40104486b86b26b0,0x144200208c07c1e0,0xc1df027c1e022144,0x1e05c1df82285229,0x6b81e01e2021212,0xc21e01010e049f80,0x123e018b0902200e,0xe1df020220e02001,0x1e21e04e1df84e25,0x227e01ce03e2020,0x101e21e0201e11e,0xb5e02001e21e02ce,0x5760e02022f1df06,0xbcc336b1e0666b0e,0xe070e03b6b6b3b09,0x2200ec6b3e0cc010,0xb7001c708001c090,0x9b001ccc0cc71c6,0x2024b040e06b6b0e,0x4b02df340e5430e0,0xe4044114a043e0a0,0x42e040e07080e01,0xb2f4070070d0902,0x40dc00d04041e010,0x444b400440e04004,0xf3445440f5443400,0x71e0ae41e144c02d,0xdc04042e04b2f470,0x7cc2e400441140d0,0x44144141410017dc,0xe40d1e0440440441,0x70e68b2525572623,0xc338ba00a668b0e5,0x81e03b8b6b3b70bc,0xb28b7220027118b8,0xcc78b71c80087998,0x2628b6b7000b778b,0xfb540e64242fbfb4,0x44131444b5546645,0xb008b1e13e4b42df,0xb991c24422002881,0x1b1c1e481181b1c1,0xe41c1c2e4880e42c,0xf3456d543441b110,0x2f92df8b42a2d62d,0x4482df04aa4aa424,0x2df441bb144aa440,0x1c6b8b88b003e4e7,0x2c1bcc1b8b829f8b,0x98b2442200200114,0xe4114b2f401108b9,0x447f0b0e4001e8b2,0x6dfb4430e40b002e,0x72df4a4e62df31e4,0xe411bb14144a0e49,0x1b8b0e18e4e82df0,0x1441141b19fcc69f,0xb2f41b8b1bcc2e41,0x414111e8b2e41144,0x14414410e4141441,0x4e93e4ed1e144144,0x1e190e11e9f62df3,0xcc1bcc0e949940e9,0x1441141bdc1bcc1b,0xf439fdcdc59f2e41,0xe92e4111e411447,0x41e120e424401014,0x8225522144144141,0x20212121e0072df,0x800802001e24f2df,0xe00e10010225e01,0x222e02005e0df2,0xf2e52209080f0ec2,0xe01e11e0c62df580,0x23b3b23f2df080f1,0x3b5e010e500500,0x2e03b3b0e00e1001,0x80f079f3b008c3b,0xe080e02003b3b3e,0xa91df41e08d14e07,0xe07c0e0f80df0e0,0xe2022e072e23a1df,0x1e41e01e23b0201,0x1e400fe0401e71e,0xac20200e25b2e21e,0xe23c0e240e210e2,0xe273e28225d0e27c,0x8448db76b874e245,0x42f6b6b86b3e2484,0x27b6f789f1e23e48,0x280e20e01e21e41e,0x40e210e25b226b0e,0xdb0e2db0e206f0e2,0x244e20e0200e2722,0x76b20021e470074e,0xb02020040404476b,0x2021e4200207b07,0x20200e26b0e283e2,0x26c0e2eb0e24226c,0x226c2e26b2e26c0e,0xb6b1b6b0e26c6e21,0x1b6b1b6b1e241141,0x6fdb99f1e2441144,0xe287e214143e2dbc,0x10e2ac20200e26b0,0x5b22090df0e240e2,0x21e41e6b1e27cee2,0xb0cf1e23e41e6b1e,0xc03e23e41e2db7cd,0x2121e08228223c03,0xe02005b25b203c01,0x6b0e06b3e010e018,0x867f8082e01e11e0,0xb1e02e101fe0101e,0x208282e1f05b006,0x5b25b205b012121e,0xe085f81e030f81e0,0xcf0e07c3e010e013,0x1e81e0801e11e0d,0xeb042e01e101fe01,0x401221221e08282,0x27e080e080e04242,0x1e1811e040e043e0,0xfe0a9f1001e81e0,0x70df05b2e01e1010,0x5b012121e08282e,0x30f81e05b225b22,0x10e018e0d71df81e,0x3e81e01e11e022e0,0xe07c3e01e1de010,0x57f0203f1df05b,0x1b1b6b1e07788db7,0xdb6bdb6b03b0cb,0x8e0891df0e013e07,0x787082e0ccf0e07c,0x7878d9f73e0882f7,0xbf6f1b87fde077f0,0x40747400205b4e01,0xdb40eb04114db2e0,0xac2e070e080e0db4,0x70791df0e07c8e0,0xd001e71e0711772e,0xe065f6e011e0c2f8,0x2e018d18d3e0e4f0,0xeb44114cb47404db,0x2f8d7070db4db4eb,0x11b97f0a7f2e08dc,0x1752f75cf400471,0x21e040418d18d10,0xb0202e22e01e2002,0x14e070e080e01e23,0xe07c3e0e3f41e08d,0x1e081141e0691df0,0x141401fe0408787,0xdb1e01e700205b4e,0xe080e01edb03b01e,0xc7e0b5f0e013e070,0x3f01e71e01e71e0a,0x7c7cb7f1e07cbe0b,0x75b720e7271e021f,0x7cb1b1b6b7007788,0xe80e0db6bdb6b73c,0x71e020e71717ac70,0xe08077ac0e7ac72,0x8780087878acf788,0x7071e07070ac787,0x71b35f1bd2f7007,0x445b1b241b1b2407,0x411b14cb4741b488,0xe1cb4cb4ebeb4cb,0x40e81b1b0707ac1b,0xe1bc3f1b2401012,0x11b878acf71b1b7c,0x5f1b481140e80e18,0x111bc7f1b1b81b87,0xf4f72af41141b71b,0x7f1b1b11b1818117,0xe09e200ce2141410,0x80e210e2821e0220,0x14881e0880e283e2,0x62f1e8220e080881,0x7070800204010448,0x2280214142208020,0x7277282288220e80,0x23c3c25b4246b25b,0x7075b5b0e25b25b,0x6b5b14145b5b6b5b,0x5b6b0e5b22080822,0x8228481b87876b0e,0xcb6b86b83af6b228,0xdb7db2882cb744cb,0xb82824cb4cb28827,0x86b5b5d26b5b5d26,0xb5d776b3af6b830f,0xd7c6b0e3ccb1b1b6,0x7ac9c0e7c5d5d6b5,0x11bc3f9cac9cf070,0x80826b571df9c11b,0xd9f730f870e826b0,0xf8830f81b875f1b8,0xf880e7c0e867f830,0x78875cf71b74afd7,0x81b705f7c7e7ff7f,0x45f7c1bd3f5af1b8,0x4cb474886b886b1b,0x6c0445b7b245bdb2,0xb4db41db146c7b40,0xc87ac7bdb4db4ebe,0x761dfac4cfac30fa,0xb1b777f01b0ac787,0xd7f400478d11c7f1,0x1e0240e00e1733f7,0xacac7b7cacac7b24,0xc2f8d000e1008cf,0xbe2f0ac7b4010104,0x5f8d11e01b3f0ac7,0xb41b404048d18d19,0x8af418d146c46c4c,0xf1bac6c46c4ebeb4,0x111b1b661dfe9fda,0x1b92f1b4af41141b,0xa5fac41148dc2f8d,0x8d1a9f18d117cfac,0x2e0201e2141418d1,0x201e20202e22e02,0x71e02081141e022e,0x23e020e021e0878,0x141401fe040e020e,0x220e05b727721e0,0xb5b25b4246c2020e,0x30f5b870e5b25b25,0xb7007873cf5b5d5b,0xe275d75d2002744c,0x226c5b14145b5b0,0xcf0e5b7c0e5b221e,0x20e020db0406c7b6,0x46c46c200207b07b,0xdb27bdb7789f0202,0xf7b007b5b7b2ac5b,0xb0cf0e7bdb7ddb99,0x2cfac87ac7bdb7cd,0x777d72af700787,0x7b7c1f7c7e7ff7f7,0xac17b1acac7bacac,0xb0e02ac1e027b0af,0xb7c3e065f07b0ac7,0xc08f7d009af00ac7,0x277207c0aaf7d7c7,0xb0424205b3e02077,0xe072e05b25b23b03,0xc1e01e71e0744782,0x1df8e010e06cce06,0x46c46c3e07c0e059,0x704fe2002e21e0,0x20021e1221210e28,0x110012002281b81b,0xe015f09af1e01010,0x220e01010e213e21,0x425b4244202021e1,0x212211220e15b424,0xbcb1bcb4425b4244,0x411cb480e4845b41,0x5b41bcb1bcb21124,0x4118af4db400e404,0x1012e21edb21120e,0x122445b0e45b4220,0xb41b412121414221,0xc245b6c246c46c4c,0x6c44ebeb441145b6,0xaf1b87f1bd2f6c44,0x81b1cfb9f81bc3f1,0xd3f5af41141b111b,0xdfacbcf1b43f7c1b,0xf8d0f9facc9f0b91,0x8f41140e8d118d95,0x1240e7cb7f7c7c0,0x144110e7c6e12401,0x704fe2002e2144,0xe26b280e281148,0x2240104486b86b20,0x207c0aaf3e0ac200,0x441442000e24210e,0x22caf7c2e00e21,0x3b012121e0208282,0x5b25b268f05b03b0,0x2e82e082e01e11e0,0xe02e12e0105fe010,0xb25b2007c0e0ecf5,0x2e5b242425b25b25,0xdb6bdb7c225b5b22,0x5b25b5b26b44cb6b,0xbf5b5d5b30f5b80e,0x6b5d7c6b5d5d85be,0x25b5b2dbdb446cdb,0x1edb05bdb5b00e5b,0x146c5b145b5b2442,0x5b2205b2246c46c,0x5b25b1e25b225b22,0xb25b4246c25b25b2,0xbdb2e5b227c225b5,0x5b5b26b44cb6bdb6,0xd5b6b7c8c6b5d7c2,0xb446cdb80e5b85b5,0xb8c8cdb25b5b2dbd,0x44200e5b05bdb5bd,0xb5b146c5b48c46c2,0x5b225b225b22145,0xdb1e01e70e205b22,0x20db8c8cdb03b01e,0xe71e01e71e05b2e0,0x7c7e0e2f082e0701,0x18f07c8c8c7c8e0,0xacae08d012e0d5f,0x205b012121e08282,0xe091f05b05b225b2,0xe0803e81e0801e11,0xe0101e106fe01082,0xe5025e0caf7c0012,0x3b3e01e11e03b01,0x11e01e3beb03b03b,0xe0102e52e052e01e,0x1df5e02e12e0105f,0x3b55ab0079f0e07b,0xcdab3b11ab3b00ab,0xab3babeb3b3b03b0,0xf50085111b50053b,0x5b1dfac561f54b1d,0x10ac0ac1e0fcf010,0xec1e8f16b1df100,0xb5b00ab5b88ab0ec,0x9eb5b00cdab0c11a,0x980088111b80071e,0x1df010cb1dfeaf1e,0x919100109091e0ab,0x10e013e060e09091,0xeb21e09f2dfab4e0,0x61e08f2df0e090e0,0xe01055e65663e01e,0x3e01e3b7e05e102f,0x4e0a12df10050e05,0xe0eb41e0222df3b,0x3f13e0022df0e00d,0x51e01e14e03b6e0f,0x46e03b005e11e05e,0x2e060e050e03b43b,0xb21e0af2dfab4e01,0x1e07f2df0e090e0e,0xf3f1005e51e01e1,0xe03b005e16e03bce,0x1e04c51e03b43b46,0xe010e013e0c52df6,0xeb21e0bf2dfab4,0xe51e01e11e03f2df,0x3b005e102fe0105,0x7e06002b3b3b2b6e,0xb21e0cf2dfab4e01,0x1e0ee2df0e090e0e,0x10085e68663e01e6,0xb45b47e05e103fe0,0x10e018e038f6009,0xeb21e0df2dfab4e,0x5e61e01e61e06b0,0x5b2b7e05e102fe01,0xe0bb11e037e02b5b,0x22df0c4e0912df11,0xf0e00d0e0eb41e03,0xe01e19e013e0e12d,0x753533533753052,0xcb4cb47e05e11e,0x6b00227e018e0a2,0xe01088e20201e24e,0x61e27e01e11e202f,0xe6862df6620e691e,0xe6d1f3c4e64c6635,0xe6ec6622e62ae690,0xb72c73c78873e382,0xbe3773f1c73c1df9,0x9b867f6b8dd0df3c,0x3c3c1c3c3c886b88,0xaa1e06b2c1e0309b,0xa00100582df00100,0x2df0c1e010e010e0,0x7560b08b0eb40018,0x7050013300356368,0xd4d26b02c5e01733,0x4e01009b1c1c9b24,0x1db0e02c02c0cb04,0xa72df1103110012c,0x1100e100e10a110,0xb40e10692df0c0e1,0x33192df110ed110e,0xb33131103e10e31b,0xdf101010e01b5e31,0xe011e2c4cbcb42c1,0x10101107e1db111,0x6b9b1e070cb4cb4,0xfa2df04b2e0aa1e,0x7b3b000b2dfdb1e,0x79b7050056562b09,0x119b09b773c1df9b,0x4d26b09b2e01c1df,0x10e09b0e02c0029b,0x6b9b10100b12c13,0xf0e1bb0e16b2b101,0x119d2df0c1e11d2d,0x7d2df2b119911eb4,0xb1b2e31b13115656,0x219b0e12c02c09,0xb2e19b1e129b4d22,0xe010e018e06009bc,0x6b0e06b0e0eb3c2,0x5e6866062e01e61e,0x9b7e05e102fe0108,0x60600e60e29b5b5b,0x206062230e610e6a,0xe656062266ab61e,0x66b60e266225e66b,0x7228823e36b2e626,0x332233271c79b26b,0x288226b226b23e32,0xf54e09b226b2288,0xe010e0602df31e04,0x41e0422df0c4e010,0xd12df0e00d0e0eb,0xe01e14e04b5e013e,0x5e11e0575757541,0x932df0e0db4db47e,0xc1df1ce027e018e0,0x1e0201e14e022e06,0x1e12e22e058581e2,0x601e21e023e0200,0x80e68080372df0b8,0x551b3387866854c5,0x83c3c88562df4d88,0xba00a80b2b99890e,0x520bec220021b110,0x50b8582c0e81b785,0x1b0b770b7855870b,0x311ddfb116b0b1e8,0x2df0b101041a52df,0x5e10d2df2b1010ed,0x9911eb411ad2df0c,0xb51b50b6d2df2b11,0xb1e10b10b0a0a1b0,0xec2200210b0b6c10,0xb6c2e10b1e120b,0x10e0b52df8006b80,0xec21e04f2df2010,0x10228522b090220,0x202110221122026e,0xb0b22021e020e01e,0x22952df9b0b86b80,0x9002e20020e04114,0xe24426b729b0b2b,0x24424422b2b3e200,0x1122020b01e2003e,0x10b1652df311ddfb,0x1e1fc2df1122b10b,0x42b1eb411bd2df0c,0xb02b1b2b81b82b,0xf12b000e12b0e10b,0x2b1e142b6c2bac1d,0xc51e02b6c1e16c11,0xe017e0752df61e04,0xeb21e0ef2dfab4,0x1007e81e01e11e04,0xb8e05b005e103fe0,0xcfb8815b2b45b5b2,0x8818351588123514,0xceb8810e81331781,0x737730e18811c813,0x31bfb32fb8181237,0x1838383fb3fb34ec,0x18838385d3883881,0x881eb881e7477481,0x8060cb4cb4181881,0x4c58566366303043,0x2df4d880e3875586,0xb99890e83c3c8866,0x2200231137000e32,0x8383382e3883230c,0xe3877331d1df3733,0x6b6b1e85d8335d1,0x9e08a2df1d0e072e,0x70b2e07beb9e0f3f,0x72e0707dc1df1d3e,0xd4e0101e747741e0,0xec4becdb4fc1df01,0xe046e01d4b1d4b4,0xb1e01d0e01d0e0db,0x404040db4db46e0e,0xbbbb04f3f0b72df,0xb7b0df404d1df4eb,0x6d1df71d4040b0fe,0x440047cc1dfbc1df,0x4753f71d1df404f7,0x4f4ec1df405d1df0,0x1df1d3d1df1d41d0,0xa9f40eb7b0df40d,0x5004f404f40404eb,0x2e0aa1e044b1e070,0x3b001b2dfdb1e04b,0x4b1e783832b0907b,0xc2404b2e04b114b0,0x4b1e01d4b0e024b0,0x9e0db0db4b04b0e0,0x211e25e0227e0a2,0x20201fe01e81e21e,0x80e01e26e02007e,0xe0eb42e017e080e,0x1e01e1811e040e04,0x4fe04d1df1005e8,0x46e04002e141e101,0x40404a464545462e,0x221e41e201012e2a,0xd1df1bad44941101,0x11244118d1df41b7,0x1b7c0df1b5c24422,0xe411ad1df49d1df4,0xcadad5c244221120,0xdf420e410e211225,0x2424224424141bd1,0xe040f59e04242121,0x1e0bb11e0402df31,0x522df0c4e0812df1,0xbe013e0400eb41e0,0x1e03e747741e01e1,0xbdb40d8e0db005e1,0x18e04c800db5c4d,0x1e0552df5b4e010e,0xe0352df00f90df5b,0x2fe0107e81e01e11,0x2b72f8e05b005e10,0x84c4c0e85b2b0e5b,0x2e874e85850e8285,0xb0e93c3c4e80e91b,0x8281b2b1b2b72b72,0x2bec5d2b22e1df1e,0xd8e81b8871e86bec,0x1e71e81e71b71e85,0x602e85d881e1b1e8,0xc5862620504c2b80,0x991b338755866854,0x83c3c88762df4d88,0x821b112b7002b0e9,0x2bec23e1df22b0e0,0x3e989b0e81b78982,0x2b992b2b992b70b8,0x2b992b3e90e88c8,0xb1e0f42df3006d50,0x100aa1e0da2df0,0x10e0a00100782df,0x400282df0c1e010e,0xed1df0b7878740eb,0xb5e01771770078,0xb992b20bec21e1df,0xb00b00b044e01002,0x2e0db010b1db0e00,0x106dfb0e100bdb0b,0xd72df110052df30e,0x1100e100e10a110,0xb40e10792df0c0e1,0xdd1df1b1b70b411e,0x1b0b41b741002e17,0xdf101010e071b1b7,0xe011e0b40b6c40e1,0xe101106c7e1db111,0xc0b46c6c4ed0e100,0x152df70010f5006,0xe02a1e0ab2df2b1e,0x5c04b0a0e03b2df0,0x7b3b002b2dfdb1e0,0x112b0992b8782b90,0xec2fd1df02b2e05c,0x2b9090e00b0022b,0x1ddfb112b992e08c,0x100b10b1252df31,0xb0e122b2010bb2b1,0xdf0c1e1fc2df0e1b,0x1b82b491eb411cd2,0x90e10b00b02b92b8,0xc2cd1df22b0e0121,0x92e18c1191e122be,0x27e0a2001ce02b0e,0x21e0281e21e11e02,0x1e21e01e2de0101e,0x6b84e02003e2020,0x9001012e0352df80,0x9982880e200ec200,0x29021e121126e018,0xdf81e03e23e0201e,0x18e0552df81e0603,0xec00eb5b2e010e0,0xfe0107e81e01e11e,0x2b7c8e05b005e102,0xe038f8005b2b0e5b,0x603df5b4e010e018,0xe11e06b003c3c1e0,0xe102fe0107e81e01,0xe5b2b16f8e05b005,0xf61e04c51e05b2b0,0xb4e010e018e0d42d,0xa0e0eb21e0ff2dfa,0x81e0801e11e020e0,0x101fe0105959585,0xe9096e03b005e11e,0x1195fb30b32c0e31,0x939113430c341139,0x3dd2b3363632c2b9,0xcdc9b2b2e3dddd0e,0xb9b1c39b0e30b9bd,0x1e3dc9bcb9bdc1b1,0xbdc9bb9fca0df39b,0x610e6a60603e69bc,0xab6262606062690e,0xd66bb0e650e620e6,0xe6dd66dd2e635e6d,0xf1b1b2c3e32c3dd5,0xc9b71fcbcb2c6e1d,0xdf71f31c9e39b1c1,0x1b9b1b1cfcb1bca0,0x60e29b1c1c9b1b1c,0x210e61606a60600e,0x62266ab61e206062,0x15e61b666b0e690e,0x2e62661b60e26622,0x9b26b7221123e11b,0x122110e21e1271c7,0x26b212122122121e,0xb0b2b2b3fbfb39b,0x41149bb10b1990b0,0xc3d0b2b99140b0c4,0xb0b0ba2badc0b0bd,0x2b2b4b1e0b7e1df2,0xdc0bdc0bdc0b4b0b,0xdf0e0b4b0b0b7b0b,0xb30bdcdc0bc9f5d0,0x90110b4cb2df434f,0x9941e11e42b2b911,0xdfdccc1bdc1bcc2b,0xe40b9e1dfdcdcbe1,0xc1df12b1222b4dc0,0xe41dc4144112442a,0xe250e2442b442b0,0xe200e2a20200e26,0x6b1b6bbb0e20be29,0xb6b1b6b5e241141b,0xcce1df5e24411441,0x42e241e2ae1dfdcd,0x611e2cd1df8e2141,0x1a10100e160e151,0xab111e20101223e1,0xb0e2eb21211003df,0xb221121e10b1b1b0,0x23e12b1e1b2b21b1,0xee1df2b20bec2211,0x11221122bc8f0b0b,0x122121226c123e12,0x2e0ec2b2ecec2122,0xdf3b9e0512df3005,0xe00d0e0eb41e0622,0x9e033e0500712df0,0x535531e53e0531e5,0x1e3b7e05e31e01e,0x103dfab9e032e060,0x2df0e090e0eb21e0,0x3e00e6566063e06c,0x303fe030055e6566,0x14e06001e3b7e05e,0xf24e02c2df31e0bb,0xe090e0eb21e0203d,0x21e01e61e05c2df0,0x31e202fe0301e61e,0x13e06001e27e01e,0x1e0303dfab9e030e,0xe01e61e010f00eb2,0xe05e304fe0305e61,0xe0bb2e02b3b3b2b7,0x512df31e011e054,0xd0e0eb41e03b9e,0xa3e050e0612df0e,0x5531e53e0531e59e,0xe3b7e05e31e01e53,0x22ce039e0a60e01,0xe6366066e072f0,0x2fe03075e676606,0xe69b3c1c3c7e05e3,0x2df6632e64c3e6a1,0x6a8e690e63c7e6a6,0xb0df660f1df5e636,0xb575735353352e62,0x20f0b520f0b50b50,0xf41f72b0df3cbe35,0xc3c0b771c770b7d9,0x330a30ea50b3c3c1,0xe304010103033101,0xed330eb40e300c0,0x5aa4ca55a982df33,0x536d5003350e3535,0xa0e06d535335336d,0x5e33b331e036ea00,0x2c077fcb0ed0df3b,0xe060cb3bcb3b0cc0,0x3d3b3e0303099b0,0x6062e09b0e03d3b0,0x1e052e650060e53e,0xe01e3b1e01e30e03,0x3010221e0113e032,0x3f02200ec0c3e0,0x636575603004c2df,0xe031e0733700335,0x6b1b9b3b6b1b3b03,0xe3006b036b30e01b,0x30fd2df9b3030fb0,0x31bb133fb2df2b30,0xdf0c3341130c2df3,0xe32b993eb433dd2,0xdd0e3563659b560b,0xe30b0a0a0b2e3dd,0xb9b4d3b6b009b39b,0xb87f3d0df39b1e33,0xdf010e0709bcbcc9,0x1e0ce2df9b1e01c2,0x902200ec6b3e022,0x56560b69b708002b,0xb3e02c70b9b70057,0x7f9b37d1df39b0a9,0xb0e03b9b6b3b09b1,0xe0606b9b09b1e06,0x3d3b003d3b3e0303,0x5060010f9b09b3e0,0xe03553e652e65006,0x61e01e3b3e01e34,0xe0eb3b7e030e033e,0x566062e03d0e03d0,0x3055e65663e00e6,0xe61e3b7e05e302fe,0x2630e610e6a60603,0x620e6ab626260606,0x366a2e610f0e6560,0xf5e610f6610f5e6,0xa5a5a5a5a35a5aa1,0xdf71b0df7b9e35a5,0xc9b71c79b72cf1b0,0x30e018e02009b7b1,0xeb21e0403dfab9e0,0x63663e06b0e090e0,0x72e62667623e00e,0x7e01e3233202fe0a,0x310e3a31ea9b26b2,0xe30c0e3431312e31,0xa882df0e3ed0e340,0xe36d8e30ea6da30e,0xe37b0e36d0e36d0,0x1e39ea3aa6d0e36d,0x1f7b5e37b33bc1df,0xcc1b2c1be9fcb1ba,0x604e6cb7bcb7b1b,0x62630e61606aa66,0xe620e6ab6262606,0x66da1e63c2df0e69,0x6d0e630e630e6a1e,0x67b0e66d0e66d0e6,0xa35a5aa6d0e66d0e,0x371e35a5a5a5a5a5,0xcfcb7a1f7b5e37b3,0x9b7b1c9b71c79b74,0x1df37f1df2e3a6da,0x38f1df37b3a1f34f,0xe0f9eae0faa5f1df,0xb7b3cc1dfe0fe0f3,0x3e0f3e0f7b3e0f37,0xdf7b661df0ea1f7b,0xdd1df19f9f1df6f1,0xa66da6a1f7ba1f7b,0xf1df6df1df63636a,0xf6ef1df67b6a1f6a,0xe0f9eae0f2eabf1d,0xb7b3dc1dfe0fe0f3,0x3e0f3e0f7b3e0f37,0xdf7b761df0ea1f7b,0xed1df29fff1dfcf1,0xe053e0a1f7ba1f7b,0xe043e0112df40050,0xf1e0122df0d1e040,0xe043e0312df412d,0x51151e026e0102df,0x41414141e05e51e0,0xe050e01e46e04001,0x23e08a2df42e060,0xeb2df1e0991e020e,0x21e051151e0db2df,0xe29e028e0401e51e,0xe01e26e020014141,0x12df9d0050e053,0xd3e04b0040e03b8e,0x51e01e51e00d7e09,0xb5c4b5c1e3b1e05e,0x2b32bfb31e3b7e04,0xe92df5c2ba2b2b0b,0x2b2b42b0c2b4112b,0xb02b9b2b59b52b4b,0xc0e0b7e1df2b0b02,0x9e1df002b5c0e2b5,0xb2b2b3b2b990df2b,0xf2bf9f990df0e2b4,0xe050e02b990df39,0x20e0ab8e09d2e06,0x5e51e01e51e04b0,0xb1e3b2e00dee09d0,0x3b3b2b7e02b5c4b2,0xdf1e0a8e0bb2e02b,0x50e054e026e0332,0x43e0112df41e011e,0x12df0e00d0e040e0,0x141e05e51e051152,0x1e46e0400141414,0x54e098e0a8e092e,0x12df9d1e011e050e,0x1e5a0040e03b8e00,0xb5c1e3b1e05e51e0,0xe51e3b7e04b5c4,0x505052e0a1e5055,0xe0a0e51515a50e05,0xe5a0e5a0e5a0e51,0x76e30036e5004e5a,0xb3bcb3b070707707,0xe030e50055000e5c,0x515a50e050505052,0x30e530e51e030e51,0x2e530e530e530e5,0x770776e30036e50,0x7300cb3bcb3b0707,0x2e03735005003300,0x31e1330e07070404,0x70e340e340e30e53,0x50e05035113370e3,0x15337534535335,0x4044044131313131,0x504b350601e4040,0x30e564c0e5665665,0x5599553c54d57585,0x5005a5353262df2b,0xc340033113a5300,0x3553535540f2e543,0x573550bf35530e53,0x802df5c55cb5bc57,0xcbc1e733583fcc55,0xf553533054b305b,0xc5cb5757530bf354,0x2df5c5a02dfcc5b,0x3430302e31313e39,0x535330e540e30c0e,0xf5353353340f533,0xdfbcbe355330d554,0xcc775c75cfcb77e0,0x505cbcbccbbc5c77,0x3f0992df00abba50,0x4b0ebeb03beb00f,0xc5eb500750ea5a4b,0x6ea00a522f50bf5b,0x8f0c2fdb0b90dfeb,0xfebb90dfeb0b2f02,0xa2e028e0a6e0b90d,0x754541e0511452e0,0xe0a3e010e0a0575,0x14143e0a0e0a0e0a,0xba50501e47e01414,0x94b03b03b2e01ea4,0xb54b553a55aa4b90,0xdf5c5bc53b500754,0x1a10ea5a2f0d5802,0xa0c0ea4a1e0aa4ba,0x4b3b4b004b0e040e,0x8e0df3b1e4b3b4b,0xd3b00d05c065fdb,0x41e040e070805c3b,0x902042e0221e04b,0x28f40535370072b,0x4044e0a41e0a4010,0x400e4141400d05c0,0x6e044041e040e01e,0x11452e032e029e04,0xe0a0575754541e05,0xe040e040e043e010,0x41414141e040e040,0x3e4b50501e47e01,0xd004b4b003b03b2e,0x4b54b5534b5534b0,0x2df5c5bc53b50075,0xb14ba4b574f0d590,0x43b44b1e040e4b14,0x4b0e043b4b4b0c4b,0x3e4b3b4b4b3b4b00,0x5c097fdb08b0df3b,0x3b3b0d3b3b000d00,0x4b400428f470705c,0x5c00d04042e04400,0x4004543454344114,0xe144114470d75c2e,0xe414414414141000,0xd00404400e40e08,0x992df13e03e40044,0x4e04b6e0102df0e0,0x2e0502df032e01e1,0x105757575440f05,0xeb4ce06e12e012e,0x12df0e09a1df0c1e,0xe0db4db4000d0e0c,0x4e03b00bb00fe013,0x2e06e52e052e01e1,0xe1bb012e0a12df01,0xe0eb48e03b3b2e05,0xe0f12df0e0fcf3b1,0xb50503b43b4000d0,0xd003b03b2e00e4,0x53b500754b53e4b0,0x50ddc5a02dfcc5bc,0x534b55d02df4b34b,0x4b3b4b004b40f4b5,0xb14ba4b16e4b3b4b,0xd0a7fdb05f0df3,0xb0044b0044b00dc0,0x4b43b0d3b3bdc3b3,0xce0a6e00c4b43b4b,0x5e51e01e5bb7e00d,0xbdc1e3b1e052e050,0xe0b12df0fd04bdc4,0x2e0401e3b01fe012,0x1e104fe014e0a03b,0x52e0303e747741e0,0xd5e012e0105e11e0,0x40dbdb4dbdb44e00,0x40ab1df00c2e0eb0,0x1ea64b54b54b64b0,0x4b24b2eabb04ba0,0xb4bab4b24b24b04b,0xb4b94b14b04b24ba,0xf1e4b722df4b1ea4,0xb23f1c1df23f822d,0x922df5c7b4bf23f7,0xea4b5ea5ca8f0d0d,0xe4ba22df4b0ea0d7,0xe4bb22df4b4b4bf5,0xd5c7b0af0e4bf7b1,0xe05c7b0d7b5c0d0,0xe021e0bb5e060e05,0xe040e090e020e048,0xe724421e04411741,0xe412be029e0aa001,0xe042427e0141420,0xf41e0bb14e060e05,0xdf0020e023e0ba2d,0x51e21e01e51e0ab2,0x442b1e202fe0401e,0xb50601e26e02002b,0x55fb550e65050fbf,0xa42df45131551166,0x5119b51c5454545,0xb1bf244220020e50,0x45545110e51b90f1,0x541510e5455e22df,0x6044bc4470f0e488,0xe65050472dfbd50,0xf55331e566554c55,0xc56b575e52dfd52d,0xf162df2b5599553,0xc22df111bf500559,0x2df1e526b6b22002,0xdf590f0e56b755e2,0x32df0e56b81e5f22,0xb6b8877bc6b755f0,0x1400e13540fb5306,0xa0b72df0e410bb14,0x40ed4400e400e40a,0x511450ea5a682df4,0x4f5f22df54545004,0x20ea2aa1e0a0e058,0x1441414411e011ea,0xe40404404400e414,0xe0bb40050e050e01,0xe020e023e0aa2df0,0xe56a2df0e09a2df0,0x25e0401e51e25e01,0x3b27e025e01e41e,0x990f0e050501e26e,0x6a2df400bb2df400,0x50e090f0e02020e0,0x1140e022e041e03e,0x3b2044001e21e04,0x402b01134fb3221e,0x2df2b40400e2dfdc,0x47a2df441bb1443a,0xe1df51bf2b992b3e,0xb0a0a94f032df56,0x2490f4410b11e4,0xf44190f40e124422,0xf41e050503e44d0d,0x20e09a2df400503d,0xb2df90f090f3e020,0x10e44e022e043e5a,0x52e03e25e03b2014,0x3e08a2df42e050e0,0xe0503df0e020e02,0x21e051151e0bb2df,0xe29e029e0401e51e,0x1e26e03b20014141,0x200a3e0aa2df18e0,0x1e51e25e01e14e0,0x22e01e11e21e012e,0xe254e26e0228e03b,0xe210e2a21e02260,0xaab2df0e21e08e24,0xb2e26b00221e4a00,0xa002040a0aa76b76,0xe2400220a0a02020,0x2208d0df0e21e42,0x601e2fd1df0200e2,0xb550e65050fbfb50,0xf9d51311e56655f,0x54b4b5450c541157,0x9bbc3b70070e5005,0x5754b1e52b992b3b,0x779b2e52c559b9b5,0x2b5060779b9bbcbc,0x66554c550e65050a,0xc54d575855c530e5,0x52b0e00e5910f953,0x2b7002b5c2b4b2ba,0x9b7559b1e53b2bbc,0x7792b91e50b590e5,0x35fb0fb53092b2b9,0xb1014b9d0a732dfa,0xc3b40401010409d8,0xc50ea51ea43b0c00,0xb52c53b500754b52,0xa94ea00a0e058b50,0xd4b3b3b4b1e09d0e,0xf3b0b8b4b0b3b3b9,0x8b00b0b3fdb06f0d,0x4b050500b3b8b0b0,0x3b5e04b0e0ed001,0xb8e0a08b3e54b03b,0x8b4e08ba99a1e3,0xe03080e02b2b3b3b,0x2e09d010221e0113,0x9d1e057574b0200c,0xbdb3b04b0003f1e0,0xdb4b0e02b992b3bd,0x9932bfb300db0db,0x2ba2ba010a2ba02b,0xbe92df5c2b1bb12b,0x2b92b42b0c2b4112,0xa2ba02b0a92b59b5,0x2b2e92b5c0e0b0,0x3b2bda0df2bae1df,0xbb7fda0df2b1e92b,0x5c010e070802b992,0xdf0e0221e0a2b1e0,0x2b9020ec020e03e2,0xb91e0a2b3e00b575,0xdb2b0992b2b5c4b2,0x2b092e08c0e03b2b,0xe013e060e050e09,0xe020e0ab8e0a92df,0x51151e050a0e090,0x3b8e0832df05e51e,0x91913b13b2e095e0,0x60e050e01e97e01,0xab8e0572df0e018e,0xe074471e020020e0,0xe0a02b1e72b27721,0xe02b8b42b244204f,0xfb434ec2b2ec8b29,0x11bb141440e130e4,0xed8e40eab72df0e4,0xe41143eac72df0e4,0xa32df2e42c1df110,0xa0e1aa4aa1ba4f1b,0x141411ea20ea2aa1,0x144141441ec1df44,0xe41441fa0df0e414,0x50e21e40e1df1410,0xaa220e0202260e2,0x29be28a2df41e22e,0x24114a00aca2df0e,0xaa76b76b2e26b002,0x220a2a020204010,0xdf040e0220a0a202,0xdf0e214144e2fc1,0xe1df0200e20220fa,0xbfb0bfb8b30b1e21,0x10b14b9d0baeda38,0x48b10b18b40b9d8b,0xea47b0c0b0c8b40b,0x2c98f2c9d4b4b2c6,0x8b0b7b2c64f7b98f,0xeaed8ea9daa0b8b,0xb4b0d1df9d9d4b9d,0xb9d0b7b4b9d4b7b7,0xcf0e64f7b0b9d8b4,0xb8b0b0b8b8b0b7b7,0xa69b52b59b62b0b7,0x14b02b1ea0a0eda1,0x2b08b22b9d8b12b,0x7bab2bab8b22b28b,0x8f9b9d4b4b9b4ea2,0xb7b9b64f9b98f9b9,0xd8ea9d2ea2b9b9b2,0x4b7b4b9d4b9d1eae,0x2b9d8b4b9d2b4b9d,0x8b2b7b8cf0e64f7b,0x60652b7b8b2b2b8b,0xb880b1e33e64c60b,0x990b1e53c0b4d0b6,0xd6763631e652e62b,0x31e60b6567b6bd6b,0xb0b33660b6bd66bd,0x9cf2bf332b0b20f2,0xa366531366bc0b77,0x30303230e6a30303,0x93135323ab0e3232,0x3636366366363633,0x1b1bad4e36363636,0x5c00fcbcbadc22df,0xe3d32df6e35cbdbd,0x1dfcb1bec0df00f1,0xcb5c1bbd1b5c1b57,0x3a3665311065cbd,0xe31e201012e2a303,0x3636339393832280,0x3626322612366166,0x20e311e32df37336,0xe211221e72442211,0x2822821313243310,0xc66b606842421212,0xc661e30b550b1e64,0x2b6b0e9853c6b6b3,0x3636bd67616f664c,0x6b86266b20e68226,0x666b66b1e66b6366,0xb1e6b33bd042df33,0xe26b6b2e1df2b882,0x2a20200e2961e201,0x4c1e20ce240e210e,0x34680f1df66b864c,0xf66b865e262e2436,0x42df5e2443344816,0xe23443445e27bd71,0x58588063e23e1dfc,0x88a80808a838f686,0x1e20808221b81313,0xb68768862e288ab8,0x2680e28688283631,0x331b7872f6688662,0x2b772b2772288277,0x8231b32b24322832,0x2ec1c282280e2822,0xe260e200e2ec2b,0xe24c41e201e2a202,0x168686c42df0e29b,0x14486862e261e236,0x7d8f7342df5e2441,0xdf0e214145e242e2,0x6652b5fb66ae2cc0,0x352bafb02b0fba2b,0xfb22b4c0efb131fb,0x2babfb22b2fb02b0,0x636fb6fb1e62fbab,0xb66fb6fb6fb6fb63,0xefb33fb0bfb2b66f,0xb0bcb0b1b0b1b0b0,0xb3fb3fb2b0b0b2bc,0x1c0efb3fb2b3fb3f,0xc2b2b1b1b2b3e1b3,0x1e5665515062b1c1,0x505250e655bb0550,0x590e520e53525250,0x656656655655630e,0x5aa0e56565656565,0xb7e72e3bc5e373ee,0x2260e21e0cb7bcb7,0xf41e2bb11e2521e0,0x842df0e29be2742d,0x6002255654651e06,0x205050a556562e2,0x4002205050202050,0x220bc0e234342e2,0x61e5061e270200e2,0xdf51512e50500e56,0xab52525050525542,0x2df6556551e620e5,0x6656565656556544,0xb373700fe5a55665,0x2b3e738b32b3bc37,0xb1e62b7b8b2b2b77,0x6e610e6fb6600e6b,0xe6442df5e60c664,0x5753539e651e6060,0xe354b54b54b54b57,0xb7acfcb79c0df3c9,0x3009b3c1c3c71c79,0x1332256161152268,0x370e23010327330e,0xa335656300373732,0xb6b1b3b3300330a0,0x36b30030b8b1b0b3,0xb5636fb0e3776b7,0x4113311352b56365,0x6330b32b993430c3,0xb0e30b0a0a1e3565,0x3b0b4d0b6b000b30,0xbd2f0d0df30b1e3,0x67110b88000bcbcc,0xf070e2560b657522,0x92b20b70e2704e2d,0xb565679b80082b9,0x3ad30b0a0ba570a7,0x3b0b6b0b70bad0b,0x6b0b00b70776b70,0xe610e6561e0660e,0x20e65626261e0265,0x53e61e0650e650e6,0x3555e6566560066,0x5505505051e0505,0x7070770776e3003,0x1e0660e09b3b8b3b,0x21e02250e610e656,0x50e650e62266561e,0x60e2002253e61e06,0xe050503552e62665,0x3322002050505021,0xb202020720721e32,0xbb060660e09b26,0x1e02650e610e6566,0xe650e620e6562626,0x600654e60e060650,0x5051e0505503556e,0x770776e300305050,0x6229b3b1c3b07070,0x29be2322a20200e2,0x1331e65e25e61b0e,0x39e271c79b5e2331,0xb30b30b0e3be2131,0xc34113d32df3352,0x3636dd2b3fb2b343,0xb0e30b2b0b0b2b0e,0xcb2bcc2b1b2b1c32,0xf1d0df32b1e3cc2b,0x603e62bcbcc2b1a,0x62626060626366a6,0x302fe6fb6620e6ab,0xb1bf0b1b0b3e30b,0x32b0b0b2b71f0bcb,0xb1bac0df71f31c9e,0x2b2b1c1b2b1bc3fc,0x1e606bb1e62b1c1c,0xe60600e630e6060,0xe64b5e61b6620e62,0x331b5e646643e610,0x71c79b2e41143311,0x1313313143181311,0x1e61e41414144144,0xf6632e6962df3e69,0x6e690e63c5e6b62d,0xe60c6646e610e64b,0xf1b1b2c3e32c3fb2,0xdf9b3ccbcb3ce22d,0xcbe39b93f1c1c942,0xcb1bdc0df3c327f1,0xb1b1c1b1b9b1b75f,0xbb39b3c3c1c3c3c1,0x355054c2cfbfb3bb,0x3fbfb05b82df0fb5,0xebfb3fbeb3fb0307,0x32c5530bfb3fb0b3,0x35353fb55fb1e52c,0x4b0e32c5352c3535,0xeb4bcbebeb2c8787,0x572c1c4b1c2c4beb,0xeb54b5ebeb51b71b,0xc0dfeb52c4b2c54b,0xeb72c72c7c7fcb7f,0x600722611cbebcb,0x42200255a00a2240,0x5656460b8b1b0b24,0x1172c1e451157744,0x7472e45574413144,0xc0e4884451150e47,0xfb4bfb6a64b4b442,0x9b55a000eafb64b6,0x9b0b0df3b342df00,0xb56564b62b992b3b,0xf9b54b4b54b4bfb4,0x9b942df0e9b10f10,0x2df4b4b1311e4b9b,0x4b5544b0c4411472,0x4b4bbc7754b9b51e,0xb112af0b0df9b,0x4646fb4fb226880b,0x2b992b24422000e2,0xe456564681181b9b,0x1454b51e42c1b9b3,0xb2e48818d1df4434,0x41b11e4113e4a3f9,0x70070e500554b441,0x560b990b3b1cbc3b,0xb1e5fb5fb0060056,0x56565651c1c55754,0x1e59b0e52c2c5fb5,0x12c52c1c1cbcbc77,0xb0c5541514773515,0xe2a20200e262254,0x5e66b668ae230e21,0xe23e30e66b669e23,0xe23e35e22b0b72b5,0xa32328732a20000f,0x33aa33031b03aa3a,0x3734343557331bb1,0x31b033563687567,0x20011374350053e3,0xc1c9b2440e240807,0xc2e41147301109b1,0xe14432c340072c72,0xb13133a0e31b3a30,0xe3433e32df0e311b,0x1b0e31b0e340e340,0xe13133112e31b33,0xb14371e31b3344e3,0x31413111e2c3e411,0x4144144131331314,0xb28782a2001e4141,0xa704b2df070ea829,0xb79b73b5574b79ba,0x569b687562b992,0x3f9b1e79b500579b,0x72822df119b79b6,0x2c0029b4d0e29b08,0xb31b3117709b707,0x1382b323281b3232,0xb99390e343434331,0xe3563681b5631b2,0x2c09b0e31b343311,0x442200239b0e32c0,0x660e03e419b30e12,0x2630e610e6a61e0,0x562620e68626261e,0x610e6861e06680e6,0xe680e6861e06630e,0x30103380e680e680,0x31001070707071e0,0x8080880881313131,0x61680069b5b1c9b0,0x2df8686868680063,0x402df010052dff4,0x2f0152df0db05b1e,0x52df16c15b100107,0x5b0f90df5b172f12,0x72f0352df0d71df,0x60e0f90df5b72f5b,0x2630e61626a61e06,0xe620e68626261e0,0xe0633e61e0680e69,0x103730e686683e61,0x1070704041e0303,0x880881313131310,0x61e0260e01e40808,0x261e02630e610e6a,0x80e690e620e68626,0x630e610e6a61e066,0xe680e680e6861e06,0xa1e03010aa80e680,0x3131310010a0a0a0,0xc9b0808088088131,0x63616a0069b5b1,0xdf010aa868686868,0x10a0a0a0a1e0602,0x7f1a52df16c15b10,0x85f5b0c90df5b13,0x90df5b049f0b52df,0x1e0660e0c90df5bc,0x61e02650e610e656,0xe650e620e656262,0x3e61e0653e61e065,0x1e05010350e65665,0x1313100105050505,0x3b08080880881313,0xdf0b36a6339b3b1c,0xdf03aa3aa36369c2,0x1310b33aa3303c82,0x5655430c340033bb,0xe36d0b3356364c0b,0x530b5fc336d332c3,0xb4d0b6b880b5533,0x2b990b920f2b0b3c,0xdf0b1b0b0bf35335,0xb0b00f0bcb0bf22,0xbc730b20f0e0b20f,0xd7f9a0df330b0b33,0xa82df3a1e3bc0b77,0x1312e31310e3a0e3,0x3fb3340e30c0e343,0xd336d5e36d8e36d3,0xdf0b1b0b30bf2e36,0xf0b00f0bcb0ba32,0x1df1e30b20f0b0b2,0xf00f7e35a0df331d,0xb0b1b4afcb1b9a0d,0xcb00f0b1b0bcc1b1,0x722670b0b00fcc,0xd110ba00a220b006,0x7565520b6b22002a,0x76b0e72c7756764c,0xb557330b8850b75,0xb72b70e972b70b7,0x77ad0b0e70b58857,0xf4c2b2b0e96b0b88,0x62df52b55054c10,0x5c2b5c2b20f0b050,0xb36f2b042df2b72b,0x520f9b10f552bbc2,0x42df9b520f510f1e,0xdf710f5710f59b59,0x10f59b536f9b53c1,0xdf5c2b5c20f2b0e9,0xc2b20f82b872b922,0x520f0b3cbc2b20f3,0xb50b5757802df50b,0xf5cbc5c77f52df50,0xe7f36f736fbc5c36,0x50064c2b2b6a6997,0xaa2b05b2df02ba0e,0x42df002b5c2b4b2b,0x2b56553b2b36f2b1,0xf5c9b0b0b562b64c,0xb9951e958c9b9b10,0xb4d2b6b882b5c332,0x2b51e955c0b553c2,0x2b992bf7f36f2b99,0x6a565003e62b992b,0x6563b6bc67006363,0x6566552e64c52e65,0xe5062df2b5531e65,0x50b5857533550b30,0x733599554c2b550b,0x2264b000e3bc0b1e,0x23113223616113,0xc1b5631b83230c22,0x1b31b331b3356364,0xff52df3350b50b33,0x2b1b6b1b3c0e3825,0xb38331b2b1b0e91b,0x6b881b1b6b1b0e36,0x5313bbbb4e30e96b,0xc3344e313bb10e3,0x350e3dd52e3dd2e3,0xb20f2bdd5e3dd5e,0xb0b3e30b32b20f0b,0xf0bcb0b032df0b1,0x2bcc82b81b2b0e90,0xf5e33ccc2bcb3c,0x991bd3fcb1baa0df,0x16bb2b36360b30b3,0x2df331bb13352b56,0x30b93430c34113d3,0x33dd3356364c2b56,0xe30b50b52b33e98c,0xb6b882b992b992b0,0xa0df33e933c2b4d2,0x2b992b2b992b5afa]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w9,w1,w3,w2,w18,w0,w4,w5],[w9,w1,w3,w2,w0,w139,w4,w5],[w9,w1,w3,w2,w0,w23,w4,w5],[w9,w1,w3,w2,w0,w4,w49],[w39,w1,w3,w2,w0,w4,w5],[w39,w3,w2,w0,w4,w5],[w105,w1,w3,w2,w0,w4,w5],[w33,w1,w3,w2,w0,w4,w5],[w33,w3,w2,w0,w4,w5],[w308,w1,w3,w2,w0,w4,w5],[w309,w1,w3,w2,w0,w4,w5],[w1,w60,w3,w10,w2,w0,w4,w5],[w1,w7,w3,w10,w0,w4,w5],[w1,w7,w3,w2,w18,w0,w4,w5],[w1,w7,w3,w2,w0,w4,w5,w49],[w1,w7,w2,w18,w0,w4,w5],[w1,w7,w2,w0,w83,w4,w5],[w1,w7,w2,w0,w23,w4,w5],[w1,w7,w2,w0,w4,w5,w87],[w1,w7,w2,w0,w4,w5,w72],[w1,w7,w2,w0,w4,w5,w49],[w1,w79,w3,w2,w0,w4,w5],[w1,w17,w3,w2,w0,w4,w5],[w1,w17,w3,w0,w4,w5],[w1,w38,w3,w10,w2,w0,w4,w5],[w1,w38,w2,w0,w23,w4,w5],[w1,w322,w3,w2,w0,w4,w5],[w1,w15,w3,w12,w2,w0,w4,w5],[w1,w15,w3,w10,w2,w0,w4,w5],[w1,w15,w3,w2,w18,w0,w4,w5],[w1,w3,w186,w2,w0,w4,w5],[w1,w3,w324,w2,w0,w4,w5],[w1,w3,w187,w2,w0,w4,w5],[w1,w3,w131,w2,w0,w4,w5],[w1,w3,w329,w2,w0,w4,w5],[w1,w3,w47,w2,w0,w4,w5],[w1,w3,w132,w2,w0,w4,w5],[w1,w3,w133,w2,w0,w4,w5],[w1,w3,w61,w2,w0,w4,w5],[w1,w3,w66,w2,w0,w4,w5],[w1,w3,w334,w2,w0,w4,w5],[w1,w3,w67,w2,w0,w4,w5],[w1,w3,w54,w2,w0,w4,w5],[w1,w3,w194,w2,w0,w4,w5],[w1,w3,w94,w2,w0,w4,w5],[w1,w3,w134,w10,w2,w0,w4,w5],[w1,w3,w134,w2,w0,w4,w5],[w1,w3,w12,w2,w0,w4,w5,w72],[w1,w3,w135,w2,w0,w4,w5],[w1,w3,w136,w2,w0,w4,w5],[w1,w3,w68,w2,w0,w4,w5],[w1,w3,w137,w2,w0,w4,w5],[w1,w3,w10,w2,w71,w0,w4,w5],[w1,w3,w10,w2,w18,w0,w4],[w1,w3,w10,w2,w18,w0,w4,w5],[w1,w3,w10,w2,w0,w23,w4,w5],[w1,w3,w10,w2,w0,w84,w4,w5],[w1,w3,w70,w2,w0,w4,w5],[w1,w3,w108,w2,w0,w4,w5],[w1,w3,w40,w2,w0,w4,w5],[w1,w3,w63,w2,w0,w4,w5],[w1,w3,w63,w0,w4,w5],[w1,w3,w198,w2,w0,w4,w5],[w1,w3,w2,w111,w0,w4,w5],[w1,w3,w2,w71,w0,w4,w5],[w1,w3,w2,w18,w0,w97,w4,w5],[w1,w3,w2,w18,w0,w23,w4,w5],[w1,w3,w2,w18,w0,w4,w49],[w1,w3,w2,w201,w0,w4,w5],[w1,w3,w2,w359,w0,w4,w5],[w1,w3,w2,w202,w0,w4,w5],[w1,w3,w2,w360,w0,w4,w5],[w1,w3,w2,w0,w361,w4,w5],[w1,w3,w2,w0,w362,w4,w5],[w1,w3,w2,w0,w363,w4,w5],[w1,w3,w2,w0,w365,w4,w5],[w1,w3,w2,w0,w204,w4,w5],[w1,w3,w2,w0,w82,w4,w5],[w1,w3,w2,w0,w95,w4,w5],[w1,w3,w2,w0,w207,w4,w5],[w1,w3,w2,w0,w96,w4,w5],[w1,w3,w2,w0,w209,w4,w5],[w1,w3,w2,w0,w210,w4,w5],[w1,w3,w2,w0,w139,w4,w5],[w1,w3,w2,w0,w83,w4,w5],[w1,w3,w2,w0,w46,w23,w4,w5],[w1,w3,w2,w0,w46,w4,w5],[w1,w3,w2,w0,w97,w4,w5],[w1,w3,w2,w0,w212,w4,w5],[w1,w3,w2,w0,w84,w4,w5],[w1,w3,w2,w0,w48,w5],[w1,w3,w2,w0,w85,w5],[w1,w3,w2,w0,w41,w5],[w1,w3,w2,w0,w42,w5],[w1,w3,w2,w0,w112,w5],[w7,w62,w2,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 503) (nx := stop_x_7) (decHints stop_P 7310 [0x265c112b0b002b99,0x2b0e250064c2b2b2,0x2b6b0e22b05e2df0,0xc2b566b9b0b0b982,0xe96b9b9b6b562b64,0xb92b50b52b5c0b80,0x2b6b2b0e92b35c32,0x92b80e91e6b8983c,0x8001e636167000e6,0x63668865b6bd6286,0x3668682e64c82e68,0x85d8663e37758573,0xdf4d883c3c2e82b8,0xb6b5580e982b8ea1,0x21b111b5005580f6,0xf5bd006005656200,0x51b1e52ecec2242d,0xe5bc56564c55685,0x55bc2e58551b580f,0xbcbc8581b1b3551b,0xb1df4d553c3c51e8,0xb59955462df2b554,0x8281e1b1e70e96b6,0x96bec1cecbd6b20e,0x8c8e81b8871e896b,0x1e71b751e95991e8,0x1b1e81e9791e71e8,0xc99893e81e91b91e,0x600e60e22e93c93,0x6062230e610e6a6,0x690e62266ab61e2,0x30e66b0e66b0e656,0xb61e2666b62230e6,0x3e390e690e622666,0x23321e926b722882,0x6b226b21e9392332,0x6b69229228929922,0x66b2266b236366b6,0x3e62dfd62df96962,0x72df2c02dfb02df3,0x1e92ecec225c1df0,0xe9f62df924322432,0x22681df226e0df21,0x69229224e1df9299,0x630e610e6a60603e,0x20e6ab6262606062,0x5e612f6650e690e6,0xe69668c5e612f663,0xc132df1b1b2c3e30,0x1e95e31e98ccbcb8,0x1b6afcb1bee0df8c,0x610e6a60603e65e9,0xab6262606062630e,0xa0e6560690e620e6,0xf0e630e630e6a0e6,0xe6f1f0e6f1f0e6f1,0x5a5aa90e690e67b0,0x5e35a5a5a5a5a5a3,0x81df26f726f7b1e9,0xdf63636a6a65e978,0x7b626f6f32df6272,0xf9eae02df2ea9696,0x326f37b3faf3172d,0x97b7af0e26f7b1e9,0x10e6561e0660e05e,0x65626261e02650e6,0x61e0650e650e620e,0xe656653e61e0653e,0x5505051e05050350,0x771e92e30030550,0x660e01e90909077,0xe02630e610e6a61e,0x690e620e68626261,0x61e0633e61e06562,0x3010330e696683e,0x131001090907071e,0x909088088191913,0x2df2b3dd2bfb31e9,0x9b2b2b9b9b2b2b00,0x2df4b2b02b2b0b2b,0x2b42b0c2b4112bb2,0x2ba772df2b0b9d2b,0xb4b0e2b4b0e0b2ba,0xf2bbe1df2b672df2,0x2b4b2b2b7b2b890d,0xf59f2bbcf890df0e,0x4e0b2c5e0b2b890d,0xeb2c2ceb1e2c0b2c,0xe0b0ebb0b2c1e0b,0xbeb1e0b00b90b99,0x1e0b90b90e0beb0b,0xb0b00e0b892df0b0,0xbebeb0e0bd82df0,0xb00b05e0bebeb0b,0xebbebeb0b0bebeb,0xbeb95f0e680dfeb,0x680df0beb0b47f1e,0xf0b9b6b0b80e0beb,0x42c0b2c1b0b8cf1d,0xdf40b22a00115353,0x2df00b0e24a4a2f2,0x2b992b2440e2406e,0x2df40a4a28f40110,0xb2e4110e40a4a59,0x19d1df44bb4141e,0x1e4005e40b0b0e40,0xdf8b7878744040b0,0x5003771770078ff1,0x8b998b28bec24e01,0xc32df08b3e0a0a,0xe08b08b08b044e01,0x832df00100100a0,0x82df0110b1db0,0xdb8b1e00b0e0bb01,0xb04eaf00c00eb04,0xb6f1df2c703df1b,0x110e434fb4344114,0x428f40b2c1b0b2e4,0xdf10e4a4392df4a4,0x411441e0b3e41092,0x4141e1ad1df0e4bb,0x8e414410e4141441,0x4ed11414410e40e1,0x1b2e13ea3e4114,0x41b74fb1101030e1,0x1e101a10e071b71b,0x10e0114ea6caa1a,0x10bb0100e15d1df,0xb1e105e17b0e1f3f,0x92df110110ea0df7,0xc0e10eb40e10100,0x110292df1100b1df,0x50ea5a6c46c410ed,0x11010311002e11b1,0xe051b51b51b54fb,0x4eaecaa1a1210021,0xf3f0100100e11e01,0x1e1d82df2e13b0e1,0x10110ad0df3b1e10,0xf0c0e10eb4110101,0xd110492df1105b1d,0x4b2c3ea6c46c410e,0xdf2c9b0df2ccc4b,0xb0b7b2c780df7b9b,0xb38bfb8b30b0b8b8,0xedaaedbea0daafb0,0xb4b3d1dffdfd4bfd,0xbfd0b7b4bfd4b7b7,0x8b14bfd0b0bfd8b4,0x5f0e780df7b10bfd,0x8b40b0b8b8b0b7ba,0xb0b7b8b0b10b48b1,0x1ea0c0b47b0c8b40,0x752c4b52c2c50ea5,0x558b50b52c53b500,0xa00a0e0fb530fb03,0xb4b1e0fdedaaed7e,0xb0b0b3b3bfd4b3b3,0xfd0100bfd0e0b8b4,0xb0cd0df3bbb0b10b,0x104008b00b0e2fd,0xc040b0b3b8b0b104,0xb1b71b0ea0c0b400,0xb741002e179f1df1,0x103171b1b71b1b41,0xb6c410010e0fb110,0x2df11010a11e8b48,0x107e1db111e01b3,0x1011ed1101102e1,0xb1416c6c46c8b411,0x41cb1df10c11010e,0xd5000e565c5568b1,0x3b500759d4b570f9,0xaa9d4b58b55c5bc5,0x28b0e014b0ed0e0,0xab8bab5c23b25c1e,0xba8b98b14ba4b23b,0x12df9d004b009d4,0x4bed04b03b03b1e0,0x4b3b3b4b1e09d0ed,0xb4be92df5c3b3b9d,0xfdb07f0df3b9d4b8,0xc3b8b3b08b05c0b5,0xdf45000e56455645,0x4522002554151a42,0xaa445b4f5d52df2,0xe21e0220e011010e,0x94943a2df4221e41,0x4100b72df41d0e4,0x22010100112df40,0xe21e02204b04b204,0x4417a2df4220e411,0x2024042044241f8f,0x5545642df42420,0x5e52df26b5220025,0x1df00b72df1d5c4f,0x2a2df244220024eb,0x1df0aa2df004b8f4,0x1d01d203b02206c,0x3b0e3f203b3f0df2,0xb43fb3ec2ec20202,0x22b2112c0b52c50,0x4e411402b024200b,0xb0e40b0a0a2b992b,0x442200240b0e4110,0xe11e03e410b40e12,0x7e02058581e25e01,0x2e023e021e0932df,0xe022e01e11e21e01,0x201e26e0223e023,0x1e21e054541e022e,0x23e020e026e05757,0x40e020e020e020e0,0x24e01e41e204fe0,0xf59b59b83831e21e,0x4b22a4b4bd4ff52d,0xe14b4b224b11a11,0xb0104b2a22df4b4b,0xb0a0a0024b0c0e24,0x4b4b0e04b03f04b4,0x2b3b790df790df3b,0xee1df2bf0f0e9f0f,0xf790df4bdb4b004b,0x2b2b3fb3f2f9aff2,0xb2ba2ba0e92b59b5,0xb12b2b02b011abb2,0x4112bb22df4b2b1b,0xdf2b0a92b42b0c2b,0xe94b0e0b0a2ba6b2,0x2bce1df002b992b0,0x2b2e92b3b2bba0df,0x2b2b992b08fba0df,0xb0e92b59b52b89b8,0xf2df2b2b22a5c112,0x2b07e2df02b23e03,0xa5c0b0022bec0e2,0xe900a2ba7b2df2b,0x2b0e92b2b5c4b2b0,0x8a0df003b2b8a0df,0x6092b09908caaf8c,0x63e0565652e062e0,0xf1e055659653b655,0xf0097e03b8e0382d,0xb0e028e010e0b92d,0x33b3e0991e0a1e0a,0x62e01e97e01e933b,0xd1e05e51e02e52e0,0x8e010e09d009de09,0xe090e0a0e0ab0e02,0xe01e97e01e91e3b3,0x5521e02e52e06052,0xbbe0482df1e01e52,0x10e0d92df0092e03,0xe0a0e0ab0e028e0,0x927e01e924423e09,0x561652e062e06092,0x862df653b65563e0,0xb8e0582df1e05565,0xe01a2df0a2df7e03,0xe0ab0e028e0bb11,0xb13b3e090e08b2df,0x1e3b7e0170f12c13,0x51e0511552e062e0,0xdf47e049e042e05e,0x40e028e011e08a2,0x143e090e09b2df0e,0x51e46e0400141414,0x59b5569b5562b500,0x2df2b29b52200254,0xb00a2b566f9b516,0x2df040682df0b00a,0xb002b00b021e021,0x5c12b143a2df2b00,0xbec1e21e022202df,0x4220020e022ab2ba,0xf0df242b5c442b24,0x223b0691df203b4,0x2e0ec2b2ecec2022,0x5e51e0511552e06,0xf2e03b8e0782df1e,0xa2df4a2df3e03b2d,0xab0e028e0bb11e05,0xb3e0a0e0ab2df0e0,0x3b001ad10b13b13,0xe022e00b3b3b0b6e,0x57571e21e0511422,0x6e02ae043e0bb2e0,0xe020e023e020e02,0x41e21e020e020e02,0x62b50051e27e0141,0x754b54b5564b55,0xb5262df2b59b53b5,0xbbb4b00a2b576f9,0xb0b04b0b0b004ba,0x2b00b00b1e04b0,0x2b14ba2b004b0b0d,0x22b24b1e022ba4b1,0x4b0e023bab2bab4b,0x4b2b3b4b4b3b4b00,0xdfdb08b0df3b2b1e,0x3b2b000d002b0791,0xb35030362b3b3b0d,0x356655a366315664,0x566d500365e0f366,0xa3a36d565365366d,0xf3003000e3001300,0x4b03b03b1e0512d,0xe323231e0231e04b,0x39393fb2df323ab0,0xc2df2e33b331e00e,0xdfcb0fd0df3b1e30,0xb3b0cc01c2df0891,0x65622e022e0cb3bc,0x6e056561e21e0205,0xb24e020e0201fe04,0x20e020e057f21e0e,0x6e020034341e23e0,0x65566556650061e2,0x6656656565006565,0x2df0b00a0b00a2b5,0xb1e0612df03098,0x2df2b000b002b00b,0x22bfe1df1c1313fb,0xb2bab1c22b21c1e0,0xb3004c2df0e023ba,0x3b31c32b33b0df33,0xc02b0ccfdb03b0df,0x64e0602b3b1c2b01,0x5fb6556052e0bb0,0x5962df653b65563e,0xfe0b82dffb2e0556,0xe028e011e04cfb01,0x90e0ac2df0e0ab0,0xe03fb3fb3fb3fb3e,0x652e062e0601e3b7,0xe0565626521e0565,0x4b2df003bbe01b1,0xb0e028e010e01b2e,0x3e090e0bc2df0e0a,0x3b27e031b31b2432,0x65652e062e0603b2,0xf1e0565656561e05,0xf4e05b2dfbe0c82d,0xbb11e08c2df7c2d,0x4c4c1e0ab0e028e,0xd30b33b33b3e0a1e,0xfb30b3b3b0b7e03b,0xb9b2b2b9b1b2b2b3,0xb2b0b0b2b2b0b0b2,0xbbd1df42b0110e40,0x2b42b0e142b42b42,0x22b40e22b1cc2df1,0xb442b1e412b2b0e1,0x26250e20b9b1b0b2,0x2b9b1b2b5e241142,0xe244114402a200e2,0x1ae24222b0b0b2b5,0x35757de21412b5e2,0x3e003f00fd1e0800,0xb990b3bdbdb3b04b,0xb4b0e01013e02020,0x10100ec2df0fddbd,0xc00211e021e0db0,0x15160e161800704b,0xb1b81b841002e11b,0x1001100a181b1b81,0x41e0812df1001001,0xe0211e0ad05c0db0,0xe12121ab0e121211,0xf2e15b111e00e190,0xe101106c3e1fc2d,0xa6c5c46c6c40110,0x182e15160e161a0,0x12181b81b81b8410,0x110a1a1bb1001100,0xa0aa6c0a10e01010,0xe121211e0211e0a0,0x190e10d2df121ab0,0x19bf5e15b111e00e,0x6c46c4010101100e,0x6166516611263006,0x63361b3611001616,0x11001100a11b3633,0x41e0912df100100,0x211e0cc0fa2df06b,0xb121ab0e121211e0,0x15b111e00e190e16,0x101103e11d2df2e,0xe16150056b46b401,0xb541002e11b15160,0x1100a1a151b51b51,0xa12df1001000e100,0xb06c3b6c0410e010,0x21211e0211e04b04,0xe12d2df121ab0e1,0xdf2e13b111e00e19,0x101101103b3e14d2,0xfb35dc50b6c46c40,0x772df2b0bdc0bfb3,0x1e2bdc1e0b02b00b,0xbdc000ba0b0bdc0b,0x190b90b0b3b0bdc0,0x41140e0b4bbb0b19,0x2d0df1992b40b0c4,0xb0b0bdcdc0bb91df,0x1142b9b1b2b0b9b1,0xb2e41142b34432b4,0xe41140b42b0b0b2,0xb0e92e41142b442b,0xf12b1101bb4bb2b2,0x42b422b440105d2d,0x914143e10e4112b2,0x414412e42b442b0e,0x992b2b3fb389b82b,0xb2b0e40b00b02b2b,0x22b992b992b2b0b0,0x2b0e21001bb2b2b2,0x22b40e22b08e2df0,0xd1df2b4bb2b12b11,0x142b42b9912e911b,0xb2b992b12e911e41,0xa1b1bfb11351b51,0xe10b11d82df10b0a,0xb2002180f6c6c140,0x1dc0010012d2df12,0xdf1e12ecec2de1df,0x1e180f11bb1e14d2,0xc11eb42e1bd0df6c,0x18d2df2b116b1df0,0x1381b81b6c6c1991,0xdc0672df1b1bfb1,0xdc632df110b0e10b,0x2141001cc2df12b1,0x2b3e1dc7e146cdc4,0xf0c11eb40e15d2df,0xc19911bb2b118b1d,0x454641bcc1bcc6cd,0x1124411b42df4546,0x4a404a41e924422,0xe411e82df4e72df4,0x12e21e9244221120,0x11e9221e41e2010,0x1920e410e2112211,0x92121224224210e9,0x4b64b54b64b1ea92,0xdfcc0a0dfcc1e4b5,0xf97bcca80df7b0a0,0xb00ea01ea1e9362d,0xb0ea9aea4b5eabb4,0x4b24b24b04b04b24,0xb1902e924bab4bab,0xf0ea80df7b3e95e4,0x6136636365e97bba,0xdd36336366366536,0x3a3996996336dd36,0x82df3f72df303a30,0x2df1b1bea2df2e3f,0xe61e98ccbcb8c23,0x3ab0e32323030323,0x5e3dc2df31952e92,0x5b0df8c3e935b0df,0x50055e91bc5fcb1b,0x552c2c556dc5560b,0x52c53b5007552c4b,0x10b00afda0b5959,0xb00fd0b0b302df0,0xb1e0b12dffd000b,0x20b0e090909900b0,0xb0babdc20b2dc1e0,0xdffd19a9a0e923ba,0x4b3b3bfd4b1e0ec2,0x5e93b3b880dffdfd,0x9018fdb0880df3b,0x752c50b50051e909,0xb595952c53b500,0xb090900b00b2e00b,0xb880df0b8e1df000,0xdb0880df3b1e93b0,0x180071e909090d5f,0x4100182e15160e16,0x1100a11e91b981b8,0xe0101101082df100,0xe0211e09090db041,0xe19121ab0e121211,0x95e15b111e00e120,0x2e901101101100e1,0xe052e0601e11e06c,0x3bee0101e525521,0xe121121e012e013e,0xfbfab1e0eb27e01,0x3b1e090e01e2df0e,0x1e51e03b23b26e0,0xffd005e51e052e06,0x92e06b2dfee0892d,0xb0b1e3b2e012e090,0xe0ab0e026e00bdc4,0x3b3b0b9e0a0e0bb0,0x200480072752070b,0x1004244202b26e02,0xe024e01e2a020244,0x50e20902b0202021,0x2e024e0180082028,0x2020e10012021122,0xdf22e01e29c1df0,0xec200220022e09d,0x1e21e11e0220902b,0x4fe012e02e22e028,0xe0101e21e0201e20,0xe05e1df0203e2022,0x6b2e02022e0caf23,0x6250e241141b6b1b,0x411441e92e26b3e2,0x9e2df2202a200e24,0x43e24200e21e94e2,0x200e29be219192e2,0xe21e4a00a4e297e,0x1e93e206b00e2625,0x20e0a2002240a0aa,0x10e20a0a02020a00,0xe21e93e20400e242,0x2202f0df0e21e09b,0x686861e202290220,0x2e263e26200e2363,0xa200e24433449696,0x21e94e2ae2df2202,0xe9492e243e24210e,0xdf0e201e299ce21,0x4541e07e2995e24e,0x91e21e02022e0205,0x22e0209fe040595,0xe021e01e91e21e02,0xe021e020e020e020,0x6016161e01e2026,0x6886022e038f064e,0x9fe01099699685b,0x5b2e06e12e012e01,0xeb20e096e02e0df,0xe020e05a1dfab1e,0x82e01e11e01e9009,0x101e9891e852e060,0xe06e12e01010dfe0,0x20e096e00f0df5b2,0x20e06a1dfab1e0eb,0xe1811e01e90090e0,0x2e0e42df062e0801,0xe0101e9891e84c05,0x5e122e012e0109f,0xe0eb20e098e05b2e,0x91e021e07a1dfab1,0x811480075b2e9009,0x48458645862b8008,0x4041040b489b82b8,0x40400a400a2b1e0,0x41122b100100b02b,0x2b144142b1414114,0xb404400e40024002,0x2442b4422b004002,0x6161e02b1e42b0e0,0x56022e0a064e0601,0x8565a62df655b68,0x2e06e12e010dfe01,0x1dfab1e0eb28e03b,0x90e0be2df0e08a,0xe01e11e05b3b5b3b,0x84c052e0852df062,0x992df1005858585,0xb1e0bb7e0332dfae,0x5e122e012e013e04,0xaa1dfab1e0eb2ce0,0xb40090e0de2df0e0,0x88111ba00a5b45,0x9b89b5869b5862b8,0x12df010aa89b82b8,0xa0a00aa002a1e0d,0xd2df2b10010aa0aa,0xc15b114c1df8b110,0x1abf8b16d2df2b16,0xe0df5b0028b0022b,0x8b002b0dcf5b0f,0xe025bab2bab8b22b,0x1e02b5b5b8b5b2b0,0x8585852e062e01e1,0xe12e010dfe010585,0xeb23e03e2df7e06,0xe0a0e0ba1dfab1e,0x680065b3b5b3b002,0x6586658268006361,0x192df0b866866868,0xa2b1e0e12df010,0xb02b00b00b00a0b,0x1df6b116b2b10010,0xd2df2b16b15b110c,0x26b0022b1bbf1c17,0x2b06b5b06b5b00,0xbab2bab6b22b006b,0xb5b5b6b5b2b0e025,0xe062e06016161e02,0x9fe0105656565622,0xb2e06e12e012e010,0xb23e04e2df3e0bc5,0xdf0e0ca1dfab1e0e,0x1e01e5b0090e0fe2,0x2e0bb064e0601616,0x8b62df685b688602,0x12e0108fe0100886,0xc0df5b2e05e122e0,0xa1dfab1e0eb28e0b,0x40090e00f2df0e0d,0xe06016161e05b45b,0x108686868622e062,0xb2e06e12e010bfe0,0xeb23e05e2df3e05,0xe04c0e0fa1dfab1e,0x1e1811e01e5b0020,0x105e852e062e080,0x12e013e0a8e0ace,0xea0df5b2e05e122e,0xe0eb23e06e2df3e0,0x1f2df0e01b1dfab1,0x2e55b45b40090e0,0x2e1003b9e010e50,0xf1e03b3b4e00e10,0xdf3b0e023b3b2908,0xf1e07b1df3b00a90,0x11b50053b3b0e080,0x5569b5562b500851,0x9b5462df2b59b53b,0xdf010492df0b586f,0xa0b00a2b1e0f12,0x1000b002b00b00b,0x1df5c112d2df2b10,0xd2df2b16c13b11fb,0xf0022b1741df5c18,0xb03ba90df3b00280,0x80f002b3b0ecf5,0x3bab2baba90df22b,0xb3b3b80f3b2b0e02,0x2e062e01e51e0502,0xe0592df01e525525,0x2df6e07b2df003be,0x4ad40b244212e03d,0xe0ab0e027e03b7e0,0x23b200a0e03f2df0,0xe062e0801e11e00b,0x2e0109fe0107e852,0xd0df5b2e06e12e01,0xeb23e07e2df3e07,0xf2df0e02b1dfab1e,0xe11e01e5b0020e03,0x1007e852e062e01,0x5e122e012e0108fe,0xe0eb24e08e2df8e0,0xbbbb1e09b1dfab1,0x65b5b45b5b40021e,0x6868680063616800,0x10692df182df868,0xdf0ab05b1e0322df,0xb10c10010d6f00b2,0xeb3c1cbf19d2df1a,0xab5b06b06b0cdab0,0x88111ba00aab5b,0x96f8562df8ab85b8,0xa1e0422df010aa8,0x1ab10c10010a0a0a,0xb0eb5b1dbf1ad2df,0x5bab5b0ec0ec0cda,0xb80088111b8007ab,0x8d8a6f8662df8485,0xf0405b1e08d0108d,0x41410010e6f01b2d,0xcd40ebeb418d18d1,0x745b45b04048d0,0x8ab85b80088111b8,0xdf282df87c8762df,0x5b1e0522df010792,0x107c02b2df0ab0,0x17c1cd2df1ab10c1,0x91f0cdab091feb5b,0x6ab5bab5b0ec0ec,0x5656565006565650,0xd0ab03b2e0303d56,0x3ab33b300ec03d03,0xe2df3b309f3dd2df,0x3b0ec0ec057fab02,0xa40faa6daaab3bab,0x7bfb1bfb1b1efb9e,0x6d6dfb6d6dfbcbfb,0x1df1b080dffb1bfb,0x7bfbcbfb7b7bfb6d,0x7bfb080dffb080df,0xdf1bdafcb1b6d0df,0x7bcb7b1b69f1b703,203]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 352 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w16,w1,w3,w2,w0,w4,w5],[w27,w1,w3,w2,w0,w4,w5],[w21,w1,w3,w2,w0,w4,w5],[w30,w1,w3,w2,w0,w4,w5],[w6,w1,w3,w2,w0,w5],[w28,w1,w3,w2,w0,w4,w5],[w35,w1,w3,w2,w0,w4,w5],[w13,w1,w3,w2,w0,w4,w5],[w25,w1,w3,w2,w0,w4,w5],[w19,w1,w3,w2,w0,w4,w5],[w8,w1,w3,w2,w0,w4,w5],[w8,w1,w2,w0,w4,w5],[w20,w1,w3,w2,w0,w4,w5],[w36,w1,w3,w2,w0,w4,w5],[w31,w1,w3,w2,w0,w4,w5],[w11,w1,w3,w2,w0,w4,w5],[w32,w1,w3,w2,w0,w4,w5],[w9,w1,w3,w2,w0,w4,w5],[w1,w7,w3,w2,w0,w4,w5],[w1,w7,w2,w0,w4,w5],[w1,w38,w3,w2,w0,w4,w5],[w1,w15,w3,w2,w0,w4,w5],[w1,w3,w12,w2,w0,w4,w5],[w1,w3,w10,w2,w0,w4,w5],[w1,w3,w2,w18,w0,w4,w5],[w1,w3,w2,w0,w23,w4,w5],[w1,w3,w2,w0,w4,w5,w72],[w1,w3,w2,w0,w4,w5,w49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 352) (nx := stop_x_8) (decHints stop_P 2791 [0xa996f22df9a64c96,0x996c42df996bb996,0x996752df996952df,0xc64c60e9eb99624f,0x4c4c64c22f636364,0xc1e964c24f64c4c6,0x61f43f3374fa2f94,0x4f3c53f33f63fa8f,0x94f1e984f93c24f2,0xa4f9324f33c392f3,0x93c62f0e24f3c1e9,0x4c1ea1e93c9c1f2e,0xa912df812df1ea4c,0xf0eab42df0eabb3e,0xf0ea652df0eaa52d,0x76f1ea9aaeb0ea48,0xc4ff1f86ff1f4b4b,0x6f97b48ff1f7bf1f,0x6f9bea66f2ea1e99,0xb48f4b7b4bd4f4ba,0x7bb4f0e48f7b1e94,0x9a9712df0e94c8e9,0xe9bb99a0e9032df,0xe9552df0e9b52df,0x2f05f0e9eb0e914f,0x1ebb15fbb12fe4f1,0x2feb12fb6f12f73f,0xebb1e9c8f9eb14f1,0xfebf4fc6f93f83f3,0xe95ebb1e9eb14f14,0xebb8f0e14feb9bb2,0x4c0e9214f6e9d8f9,0x612df512df0e924c,0xb992a992132df9a2,0x9244f92a42df992b,0x5f0e9eb292090df2,0x26b44e8f6bf6f6b4,0x7f1e926b6b226b6b,0xa3f207f35f4455f1,0x4421e92ecec22d6f,0xdf21e927f924422,0x9e6f1e92225f2209,0xf30f30f9bf922922,0xbf0cff8fa9fabf89,0x41df0ecd1cf8d8db,0x30f47f87f42f2cf7,0x30f8d8d69f30f29f,0xfebf30fcbf30f79f,0x8d99f57f30f62f30,0xbf77ffbfb2f39f8d,0x59fb4f3cf67f49fd,0xf8dc9f8d09f8db9f,0x19f25fe9fd9f8db8,0xf0232df0a04cb3f6,0xf1bb0bb197f0a0f9,0xdf5beb04c4c0342d,0xc5bf0b62df5bf571,0x96ba7f0cdeb5bf3,0x36168006162df6b9,0x4c864c4c84c0b3f6,0xcf4c868b7f685bf6,0x3c1e00af0107cf6,0xc10010c4f08cf0db,0xf3c1b6f19cf16c13,0xc06b06b0cbf5b05b,0xea0a50df3ca50df3,0xdf502df0ea04c4c0,0xdf1a0bb1a0aa0602,0xf68f0ea0e1fa0242,0x9aa0cdeb0ea0c62d,0x111ba00af52dfaa0,0xf8c3f85d85b80088,0xa0a0d2f010aa833,0xa0a0aa68f0a1afa,0x6f175f16c15b1001,0x7f0dbf5b068f5b1c,0x68f5b68f5b0d6f0c,0x402df84c04c897f0,0xf1a0c2f0332df0a0,0x5af4eb0bbbb0bbd3,0x3bf43bf0d62df3bf,0x2df4909485f0cdeb,0x8bb113afbb8007c5,0x92f8d7f85d848008,0xbb10e7fbb4afbb8,0x4f0f7f0db041e0bb,0x14bbbb1bb0d3f10d,0xbf41bb1bb13bf4bb,0x40404eb009f40eb3,0xc9af8a7f004f404f,0x2df881df84c04c4,0xf0532df0a0302df2,0xf1bb0bb185f0a065,0xfe3f5beb0990142d,0x91f5b91f0e62df91,0x744fe2fb5fcdeb,0x85d85b80088111b8,0xcf8c1f997afa81df,0x5b1e06af01095fb,0x15b10010908af0db,0x1f91f5b191a5f16c,0x2fb5f91f019f5b09,0xf991f95b9e6f990e,0xaf04c4c0aa691f91,0x5f0832df3bb0bb3b,0x32df0f9f0d52df0c,0xdf54f8a1df3beb09,0xcdeb54f3b54f0f62,0xa1df9097a1df18f0,0x6a4c54c0a6a32df3,0xc500caf65e0f64c5,0x65dcf6554f64c564,0x1e0d5f0a0ecfa4c5,0x3b300daf0a0a0a0a,0xb3e4f35a1df354f3,0x6a1df029fdb054f3,0x54f3b54f3b0f6f0,0x2f1df54c04c5baf,0xdf00b1df00eabbbb,0xeb0632df0c2f0e52,0xcf0ebeb01f001f3b,0xdf5732df4b9094bf,0xb40f5d5f040f06b1,0xf5bc5eb50075bb5b,0xeafbbaa543f59b1d,0xdf0cb1df0bbaabb0,0xeba4b1df0d2f03c1,0xf3faeb001fa01f0,0xb5b1df066fa5c1df,0xfdb001feb6ebb00b,0xfeb035f0eb1df039,0xf40fb91df01feb01,0xdfbbeafbb7b1df40,0xfb1df5cf2c1dffa1,0xf1b1dfeb01f01feb,0x1ebb0c1df52f4c1d,0xeb40f0af40f8b1df,0x40fab1dfeb01f40f,0xe01feb9ebb40f61f,0x6c1df1c1dfebb2f0,0x1feb01feb6af07f,0x1f1df54c04c5c5f0,0xdf40b1df0e1ffaf0,0xdc1df4bb0bbbb1d1,0xeb0aa0822df722df,0xc1df0eb206f006f2,0xdfec1df9090d1df9,0x2545ac1df5005432,0x3f5bc1df26b52200,0x4b1df0a0cc1dfa55,0xa0221afa0faf0a0,0x1df244220020a0a2,0x6f3b06f24f4f4fc,0x2ec202023b049f20,0x1df54c04c518f0ec,0xbb0bb9dfcf09900f,0x9c1df0622df7d1df,0xb22df065f0062df0,0xeb3bf5f0f5f3beb0,0x59d54d1df50050ea,0x55d1df5bc53b5007,0x5b1df0a06d1dfa59,0xdf9aa90aa0a0a1e0,0x3bf5f9d3b9d008d1,0xb0f5f3b9d999d1df,0x93b090ad1df059fd,0xbb5a6aa54ca6f5f9,0x262df5a69e1df5a6,0xa658f5a6ae1df5a6,0x5be1df5a695a6eb5,0x565ce1df6a5a6a4c,0xaa5656565656564c,0x5a5a5a5a6b1df5a5,0xf33c373de1df5a5a,0xf3c305f3ee1df358,0x7fe1df747f58f758,0xb658f3c58f3c745f,0xbaf6b32dffba6bbb,0xfb3f1df6bb4c3afb,0x7e1dffb97f6362df,0xd70df6d70dffbeb6,0xb969fb5f1df6ebfb,0xb6fbce1df68e1dff,0xf64c3bb6bbbb34cf,0x4cfb64cfb6fb6f1d,0xfb7f1df6fbd70df6,0x33bb8f1dfbb4cfb6,0x1df1b1b9f1df0ebb,0xfaf1dfebcbcbebac,0xb3bb4d1df76fcf1d,0xb3bb33cbb33afbbb,0xdfeb315fbbbb3bbb,0xf1dfeb69fcb1bd70,0xcbebcbeb1be8f1bb,0xf2c32df8a24cb3f6,0xbb2bb33f1df2a8c5,0xf2eb24c4c23e1df3,0xdf2eb2d80df2d80d,0xc866e1df89298df1,0xc3636f1df68caf64,0x8224c2b3f64c4c84,0xf1df822f64c86226,0x828b1df733ff1dfe,0x86f7002df2ec7228,0xf3102df243228327,0x2279f22d80df2373,0xdfa6996ec2ec2828,0xe1df18f6d32dfd02,0xf3bb6bb35f1df6a1,0xf212dfdf1df62e1d,0x1df4e1dfa7f6462d,0xcd1f6d1fd1feb65e,0xdcf64c4c60e4ceb3,0x4c64c3637f1df64c,0xc64cd1f64cb7f64c,0x2df4c4c9694c94c4,0xdf9b1df33902df80,0xc3f312dfa02dfab1,0xf3cd1fd1f3cbc1df,0xdf96f99b02dfc02d,0x33c3d7f3e02df5d1,0x8f9928f012df3d1f,0xdf3cebf0ed1f3c3c,0xfa81df9412df9112,0xead1f3c993c3c7a,0xa1dfaca1dfa4ca4c,0xdfbbaaecfa6d2eae,0xcf6def1df1ebb8f1,0x2dfebb0f6deb6d6,0xeabb2ea6da2f6d8,0xeaed1df0ea562df,0xf0ea90eaeb0eab0f,0xeafbb1eabbaa0e1d,0xcc1df0ea222df0ea,0xdf0eaeb0eab0f0ea,0xf1ebb6d1df0ea422,0x12df2ebb7bbbbb4a,0xb57f0eb0feb1ebbd,0xcf17ff12dfe12dfe,0xdf6dab0febb0febb,0xbbada1dfba1df072,0xeb6d7cf6dff1df1e,0x4f6d902dfebb0f6d,0x122dfabbeafbb6d7,0xdfaebab0fadd1dfa,0xe7f1ebbfd1dfa322,0xb0feb5ebbb0fbbbb,0x22df022dfeb99f0e,0xfebb0feb95f55f5,0xaa2aa1df04c0a2b,0x7220027449f1dfa0,0xaa07a8f7a02df26b,0xfa08c1df0a2bb0a2,0x2eb0a2f80df0a206,0xa0aacd1df0a290a,0xa0a0a22dfa0cb1df,0x4220020a0a20a022,0xdf2483f4922df24,0x2ec202020fbf20f8,0x3ea9a1dfa4c0eaec,0x2df10f4b4baf1df,0xf10f7b10f8cf10f0,0x99b02dfc02df7be5,0xdf0eabb3ea10f84f,0xdf0ea962df0ea7c1,0xaaeb0eae5f0ea3d1,0x1ea97eaf3f2eaf5f,0x4b7b4bf7f4bc22df,0x5f7b4b991bf4be5f,0xf99e22df7b67f0ee,0x1bde1dfe5f997b8a,0xf14c13f1df21bdaf,0x112bb11bb4c2691d,0x4f1be02df26b1b22,0xdf2a1052df1a21b9,0x112bbbb11bbbb0b1,0x42dfc22df2ecec22,0x2bbd3f18d1dfa6f0,0xdf2e80df2eb2bbbb,0x9291f32df2eb2e80,0x2d3f1bbbb1a91df1,0xf21bb1bb224122bb,0x12eb2b9f22ebe80d,0xfddee1dfec2ec212,0x5f1df4f1dfdd5a1d,0x4cdd591dfaaf4cdd,0xdd9cfdd102df1ebb,0x8f012dfebb1fddeb,0xdfac12dfdda4f992,0xdfa791df152df542,0xebbd12dfbbfcf2b1,0xdf75f842df922df3,0x1bfebb1fb1febfc1,0xfe32df0e99d1df99,0xdfa62df942dff32d,0xebccf891df85fd71,0x98ebbebeb1eb1feb,0xeb1febbbbb0e9bb,0x9642df742dfebc9f,0x1f9b1f9eba5f27f9,0x6a1df6bfe1dfb1fb,0xf1df26b44bf1df6b,0x6b24c2acf6b4c6bd,0x99112df26b6b226b,0xdf44022dfe12df6b,0xf252dfa21c1dfeb1,0xf29c1df2a2af862d,0xdf2ecec22c7f352d,0xf32df2ad1df99e22,0x2442bb2681df4bb4,0x99642df742df2442,0xf244f2eb29924d8f,0xf291fe2fb5feb244,0xf944f2d9f2244f44,0x22922e2fb5f92938,0x550085111b5005ec,0x53b4c5f9f04c00bf,0xdfa563f5312df5bc,0x2dfa03c1df010222,0xafaf06f0faf0a0a2,0x10a0a0e1fae1f0,0xb1c2f0bb0442df11,0x93f1842df16c13bb,0xb0e1f3be1f3baa01,0xa3f0352df3b077f5,0x3be1f0cdebe1f3b0,0xdfeb0661dfe1f4cf,0xf0937f90762df662,0x5005e1f3be1f3b65,0x53b50075fd5cf1df,0x90a12df559595bc,0x1df0a0422dfa4c59,0x90aa9aa0a0a1e05c,0x3bfd00042df9f5f0,0x42df2e93bf70dffd,0xb9bb99090e42df9d,0x903cfdb0f70df3bb,0x8f09090852df0090,0xf70df99090eb2e90,0x80088111b80070ea,0xf2e9412df985d85b,0xf12df4c99090b12d,0x1e06c1df010522df,0xa090a009090db05b,0x16c15b1001bd1df0,0xb19090f42df11919,0x90e9f5b0e70df5bb,0xf3e991f0900e938f,0xf99090cd9eb9e70d,0xe9761df9e70d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10:=[[w1,w3,w2,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 58 [0xbbba4f4c22f4c94f,0xccd4cc1f4c63f4cb,0xf4c42f4cb4f4ccd4,0xf74fa2fbbbbd4fc4,0xf1ecda8f43fb8f66,0xbb86f84f52fb6f76,0x96fbbcdbbcdbb61f,0xcd92f1ecdbb62fbb,0x1ecd53f33fc6fa6f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18388243668492402896
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 7) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127417__k13

theorem PEqualNP.Outside.V_meta_127417__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388243668492402896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388243668492402896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127417__k13.upper, PEqualNP.Outside.V_meta_127417__k13.lower⟩
