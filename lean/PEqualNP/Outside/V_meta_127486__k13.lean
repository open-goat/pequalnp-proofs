import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127486__k13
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
def w1:=0xffff0000ffff0000
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xaaaaaaaaaaaaaaaa
def w4:=0xcccccccccccccccc
def w5:=0xcc00cc00cc00cc00
def w6:=0xfcf0fcf0fcf0fcf0
def w7:=0xffffff00ffffff00
def w8:=0xfff0fff0fff0fff0
def w9:=0xfffff0f0fffff0f0
def w10:=0x3300330033003300
def w11:=0xaaaa0000aaaa
def w12:=0xf000f000f000f00
def w13:=0x30f030f030f030f0
def w14:=0xf0f0f000f0f0f00
def w15:=0xf000f000f000f0
def w16:=0xaaaaaa00aaaaaa00
def w17:=0xf0f00000f0f0
def w18:=0xaaa0aaa0aaa0aaa0
def w19:=0xf000f000f000f000
def w20:=0xff00f000ff00f0
def w21:=0xaaaa0000aaaa0000
def w22:=0xffffcc00ffffcc00
def w23:=0xa0a0a0a0a0a0a0a0
def w24:=0xfcf00000fcf0
def w25:=0xa8a0a8a0a8a0a8a0
def w26:=0xcccccc00cccccc00
def w27:=0xff000000ff00
def w28:=0xff000000ff0000
def w29:=0x5555550055555500
def w30:=0xff0fff00ff0fff00
def w31:=0xfffffff0fffffff0
def w32:=0xaa00aa00aa00aa
def w33:=0xf0f0f000f0f0f000
def w34:=0x33ff330033ff3300
def w35:=0x5450545054505450
def w36:=0xffff0f00ffff0f00
def w37:=0xfff00000fff0
def w38:=0xaa00aa00aa00aa00
def w39:=0xaaaa8800aaaa8800
def w40:=0xccc0ccc0ccc0ccc0
def w41:=0xf0f00000f0f0000
def w42:=0x8888888888888888
def w43:=0xccffcc00ccffcc00
def w44:=0xff00ff00ff00ff0
def w45:=0xfffffcf0fffffcf0
def w46:=0x3333330033333300
def w47:=0xff00f000ff00f000
def w48:=0xa0a0a0a0a0a0a0a
def w49:=0xfcf0cc00fcf0cc00
def w50:=0xff00fff0ff00fff0
def w51:=0xccf0ccf0ccf0ccf0
def w52:=0xfcf00000fcf00000
def w53:=0xffff00f0ffff00f0
def w54:=0xffff30f0ffff30f0
def w55:=0xf0f00000f0f00000
def w56:=0xffa0ffa0ffa0ffa0
def w57:=0xffaaff00ffaaff00
def w58:=0xc0c0c0c0c0c0c0c
def w59:=0x5550555055505550
def w60:=0xf0fff0f0f0fff0f0
def w61:=0x22aa22aa22aa22aa
def w62:=0x3330333033303330
def w63:=0x33ff30f033ff30f0
def w64:=0xcccc0000cccc
def w65:=0xcc00cc00cc00cc
def w66:=0x33f033f033f033f0
def w67:=0xf0f0c000f0f0c00
def w68:=0xa0a0aaaaa0a0aaaa
def w69:=0xaaaaa0a0aaaaa0a0
def w70:=0xc0c0c0c0c0c0c0c0
def w71:=0xfcfcfcfcfcfcfcfc
def w72:=0xfff0ff00fff0ff00
def w73:=0xfffff000fffff000
def w74:=0xcc00cc0ccc00cc0c
def w75:=0xf0faf0faf0faf0fa
def w76:=0x30f0000030f0
def w77:=0xaaaaaa00aaaaaa
def w78:=0xf0ff0f00f0ff0f0
def w79:=0xf0f0fcfcf0f0fcfc
def w80:=0xf0f0fff0f0f0fff0
def w81:=0x7700770077007700
def w82:=0xcc0ccc0ccc0ccc0c
def w83:=0xff000000ff000000
def w84:=0x5555440055554400
def w85:=0xaaaaaaa0aaaaaaa0
def w86:=0xf050f050f050f050
def w87:=0xf0000000f00
def w88:=0xffff0000ffff00
def w89:=0x88a088a088a088a0
def w90:=0xcc44cc44cc44cc44
def w91:=0xcf0fcc00cf0fcc00
def w92:=0xf0000000f0
def w93:=0x30f0000030f0000
def w94:=0x4444444444444444
def w95:=0xcccc0000cccc0000
def w96:=0xffff7700ffff7700
def w97:=0xa0aaa0aaa0aaa0aa
def w98:=0xcc00fcf0cc00fcf0
def w99:=0xf0f0c000f0f0c000
def w100:=0xfaf0faf0faf0faf0
def w101:=0xff000f00ff000f00
def w102:=0xfff00000fff00000
def w103:=0x33ff33f033ff33f0
def w104:=0x5f005f005f005f00
def w105:=0x5f5f5f005f5f5f00
def w106:=0x88aa880088aa8800
def w107:=0xcf0f0000cf0f0000
def w108:=0xeeeeeeeeeeeeeeee
def w109:=0xfcfcfcf0fcfcfcf0
def w110:=0xaa000000aa
def w111:=0xa0a00000a0a
def w112:=0xff0ff000ff0ff0
def w113:=0xf0a0f000f0a0f00
def w114:=0xfff0f000fff0f00
def w115:=0xfff0ff00fff0ff0
def w116:=0x303030f0303030f0
def w117:=0xa8a08800a8a08800
def w118:=0xa8a8a8a8a8a8a8a8
def w119:=0xcc00ccc0cc00ccc0
def w120:=0xcc0ccc00cc0ccc00
def w121:=0xcf0fcf00cf0fcf00
def w122:=0xf0f03030f0f03030
def w123:=0xfcfffcf0fcfffcf0
def w124:=0xff00ffaaff00ffaa
def w125:=0xff55f050ff55f050
def w126:=0xffccffccffccffcc
def w127:=0xfff00f00fff00f00
def w128:=0xffff00aaffff00aa
def w129:=0xa000a000a000a
def w130:=0x30f0300030f0300
def w131:=0x30ff30f030ff30f0
def w132:=0x330f3300330f3300
def w133:=0x7070707070707070
def w134:=0xa0a0aaa0a0a0aaa0
def w135:=0xaaa0aa00aaa0aa00
def w136:=0xafaa0f00afaa0f00
def w137:=0xccccccc0ccccccc0
def w138:=0xf0fff000f0fff000
def w139:=0xf8f8f8f8f8f8f8f8
def w140:=0xfc00fcf0fc00fcf0
def w141:=0xffffa0a0ffffa0a0
def w142:=0xaaa00000aaa0
def w143:=0xf0000000f0000
def w144:=0xaaaa0000aaaa00
def w145:=0xfc00fc00fc00fc
def w146:=0xf0f0ff00f0f0ff0
def w147:=0x2222222222222222
def w148:=0x3f3f3f003f3f3f00
def w149:=0x4455440044554400
def w150:=0x5450440054504400
def w151:=0x5555545055555450
def w152:=0xa0a0a8a8a0a0a8a8
def w153:=0xaaaa00aaaaaa00aa
def w154:=0xaaaaa8a0aaaaa8a0
def w155:=0xabaf8800abaf8800
def w156:=0xcc88cc00cc88cc00
def w157:=0xccc0cc00ccc0cc00
def w158:=0xccfcccfcccfcccfc
def w159:=0xf000f0f0f000f0f0
def w160:=0xf0f000f0f0f000f0
def w161:=0xf0f0fafaf0f0fafa
def w162:=0xf0ff0000f0ff0000
def w163:=0xfcfcf0f0fcfcf0f0
def w164:=0xff003300ff003300
def w165:=0xff00ffccff00ffcc
def w166:=0xff0aff0aff0aff0a
def w167:=0xff88ff88ff88ff88
def w168:=0xffaaffa0ffaaffa0
def w169:=0xfff03330fff03330
def w170:=0xfff05550fff05550
def w171:=0xfff0f0f0fff0f0f0
def w172:=0xcc000000cc
def w173:=0xaa000000aa00
def w174:=0xccf00000ccf0
def w175:=0xf0fa0000f0fa
def w176:=0xfaf00000faf0
def w177:=0xaaf0fa00aaf0fa
def w178:=0xf000fc00f000fc
def w179:=0xc0f0c000c0f0c00
def w180:=0x2222aaaa2222aaaa
def w181:=0x3322330033223300
def w182:=0x5050f0f05050f0f0
def w183:=0x50f050f050f050f0
def w184:=0x545074f0545074f0
def w185:=0x5500ff005500ff00
def w186:=0x5550fff05550fff0
def w187:=0x575f5700575f5700
def w188:=0x5f505f505f505f50
def w189:=0x7770777077707770
def w190:=0xaa00aaaaaa00aaaa
def w191:=0xaaaa2222aaaa2222
def w192:=0xaaaaaa0aaaaaaa0a
def w193:=0xcc00cccccc00cccc
def w194:=0xcc00ccf0cc00ccf0
def w195:=0xccffccf0ccffccf0
def w196:=0xf000ff00f000ff00
def w197:=0xf0a0f000f0a0f000
def w198:=0xf3f3f300f3f3f300
def w199:=0xf5f5f500f5f5f500
def w200:=0xfaaaf000faaaf000
def w201:=0xfafaf0f0fafaf0f0
def w202:=0xfcf0fc00fcf0fc00
def w203:=0xff0f0000ff0f0000
def w204:=0xff0ff000ff0ff000
def w205:=0xffaa7700ffaa7700
def w206:=0xffff0a0affff0a0a
def w207:=0xffff3300ffff3300
def w208:=0xffff50f0ffff50f0
def w209:=0xffff8888ffff8888
def w210:=0xffffaa00ffffaa00
def w211:=0xc0c00000c0c
def w212:=0xff000000ff0
def w213:=0xaaaaa000aaaaa
def w214:=0xc000c000c000c
def w215:=0xf0f00000f0f00
def w216:=0xa0aaaa00a0aaaa
def w217:=0xf0f0f000f0f0f0
def w218:=0xfc00f000fc00f0
def w219:=0xff00c000ff00c0
def w220:=0x30ffcf0030ffcf0
def w221:=0xa0aaaaa0a0aaaaa
def w222:=0xaaa0aaa0aaa0aaa
def w223:=0xc0ccccc0c0ccccc
def w224:=0xf000f0a0f000f0a
def w225:=0xf00fff00f00fff0
def w226:=0xf0c0f0c0f0c0f0c
def w227:=0xfff00f00fff00f0
def w228:=0x3030f0f03030f0f0
def w229:=0x3320332033203320
def w230:=0x3330330033303300
def w231:=0x3333333033333330
def w232:=0x4450445044504450
def w233:=0x5050505050505050
def w234:=0x5050545450505454
def w235:=0x55005f0055005f00
def w236:=0x555077f0555077f0
def w237:=0x5555ff005555ff00
def w238:=0x55ff50f055ff50f0
def w239:=0x5f5f5f505f5f5f50
def w240:=0x7777770077777700
def w241:=0x88aa88aa88aa88aa
def w242:=0xa0a0a0aaa0a0a0aa
def w243:=0xa2a2a2a2a2a2a2a2
def w244:=0xa8a0b8f0a8a0b8f0
def w245:=0xaa0aaa0aaa0aaa0a
def w246:=0xaaa0aaaaaaa0aaaa
def w247:=0xaaaa0a00aaaa0a00
def w248:=0xaaaa0a0aaaaa0a0a
def w249:=0xaaaaaa22aaaaaa22
def w250:=0xabafab00abafab00
def w251:=0xccccc0c0ccccc0c0
def w252:=0xccccc4c4ccccc4c4
def w253:=0xcccccc0ccccccc0c
def w254:=0xcccccc44cccccc44
def w255:=0xccccccf0ccccccf0
def w256:=0xcceecceecceeccee
def w257:=0xccffccfcccffccfc
def w258:=0xcf0fc000cf0fc000
def w259:=0xf0f05050f0f05050
def w260:=0xf0f0f0faf0f0f0fa
def w261:=0xf0fcf0fcf0fcf0fc
def w262:=0xf2f2f2f2f2f2f2f2
def w263:=0xf3fff3f0f3fff3f0
def w264:=0xfafaf0fafafaf0fa
def w265:=0xfafafaf0fafafaf0
def w266:=0xfcf0fcfcfcf0fcfc
def w267:=0xff005500ff005500
def w268:=0xff00ff0aff00ff0a
def w269:=0xff0cff0cff0cff0c
def w270:=0xffff0ff0ffff0ff0
def w271:=0xffff33f0ffff33f0
def w272:=0xffffc0c0ffffc0c0
def w273:=0xfffff050fffff050
def w274:=0xfffff0fafffff0fa
def w275:=0xa0a00000a0a0
def w276:=0xa0aa0000a0aa
def w277:=0xf0000000f000
def w278:=0xf0fc0000f0fc
def w279:=0xf8f80000f8f8
def w280:=0xff0a0000ff0a
def w281:=0xffa00000ffa0
def w282:=0xf00f0000f00f0
def w283:=0xffff0000ffff0
def w284:=0x55550000555500
def w285:=0xa000a000a000a0
def w286:=0xaa88aa00aa88aa
def w287:=0xf000fa00f000fa
def w288:=0xf0ccfc00f0ccfc
def w289:=0xf0f00000f0f000
def w290:=0xf0fff000f0fff0
def w291:=0xf800f800f800f8
def w292:=0xfa00f000fa00f0
def w293:=0xff000c00ff000c
def w294:=0xff0afa00ff0afa
def w295:=0xffc0f000ffc0f0
def w296:=0xa000a000a000a00
def w297:=0xa00aaaa0a00aaaa
def w298:=0xaa00aa00aa00aa0
def w299:=0xf000faa0f000faa
def w300:=0xf00afaa0f00afaa
def w301:=0xf00f0000f00f000
def w302:=0xf00ff000f00ff00
def w303:=0xf0f000c0f0f000c
def w304:=0xf0f07000f0f0700
def w305:=0xf0f30f00f0f30f0
def w306:=0xf0f3cf00f0f3cf0
def w307:=0xf0fcf000f0fcf00
def w308:=0xf0ffcf00f0ffcf0
def w309:=0xff000000ff00000
def w310:=0xfff00000fff0000
def w311:=0x222222aa222222aa
def w312:=0x2a2a2a2a2a2a2a2a
def w313:=0x300030f0300030f0
def w314:=0x3030303030303030
def w315:=0x30f0000030f00000
def w316:=0x30f0303030f03030
def w317:=0x3300333033003330
def w318:=0x330033aa330033aa
def w319:=0x33003b0a33003b0a
def w320:=0x3300ff003300ff00
def w321:=0x3303330033033300
def w322:=0x330a330a330a330a
def w323:=0x3330fff03330fff0
def w324:=0x333333f0333333f0
def w325:=0x333f3330333f3330
def w326:=0x33ff000033ff0000
def w327:=0x3f003f003f003f00
def w328:=0x4c4c4c4c4c4c4c4c
def w329:=0x505050f0505050f0
def w330:=0x5050555050505550
def w331:=0x50505f5050505f50
def w332:=0x5050f0505050f050
def w333:=0x5454545454545454
def w334:=0x5500550055005500
def w335:=0x5550550055505500
def w336:=0x55505f5055505f50
def w337:=0x55550f0055550f00
def w338:=0x5555555055555550
def w339:=0x55555f5055555f50
def w340:=0x5555fff05555fff0
def w341:=0x5757570057575700
def w342:=0x575f4400575f4400
def w343:=0x575f5450575f5450
def w344:=0x5f5f54505f5f5450
def w345:=0x5f5f57005f5f5700
def w346:=0x7050705070507050
def w347:=0x7700f7f07700f7f0
def w348:=0x7755770077557700
def w349:=0x7777707077777070
def w350:=0x8880888088808880
def w351:=0x88ff80f088ff80f0
def w352:=0x8f8f8f008f8f8f00
def w353:=0xa000a000a000a000
def w354:=0xa00aa00aa00aa00a
def w355:=0xa0a0afa0a0a0afa0
def w356:=0xa0a0ffa0a0a0ffa0
def w357:=0xa8a8a8a0a8a8a8a0
def w358:=0xaa00faf0aa00faf0
def w359:=0xaa22aa22aa22aa22
def w360:=0xaa88aa88aa88aa88
def w361:=0xaaa2aaa2aaa2aaa2
def w362:=0xaaaa0f00aaaa0f00
def w363:=0xaaaa2200aaaa2200
def w364:=0xaaaa8a0aaaaa8a0a
def w365:=0xaaaaa000aaaaa000
def w366:=0xaaaaaaf0aaaaaaf0
def w367:=0xaaaab8f0aaaab8f0
def w368:=0xaafa00f0aafa00f0
def w369:=0xabafa8a0abafa8a0
def w370:=0xafa0afa0afa0afa0
def w371:=0xafafa8a0afafa8a0
def w372:=0xb0b0b0b0b0b0b0b0
def w373:=0xb8a0b8f0b8a0b8f0
def w374:=0xbbb0bbb0bbb0bbb0
def w375:=0xc000c0f0c000c0f0
def w376:=0xc000f0f0c000f0f0
def w377:=0xc0f0c000c0f0c000
def w378:=0xc0ffc0c0c0ffc0c0
def w379:=0xc4c4c4c4c4c4c4c4
def w380:=0xcc00ce0acc00ce0a
def w381:=0xcc0cccc0cc0cccc0
def w382:=0xcc80cc80cc80cc80
def w383:=0xccc0cc0cccc0cc0c
def w384:=0xccc0ccccccc0cccc
def w385:=0xccc4ccc4ccc4ccc4
def w386:=0xcccfccc0cccfccc0
def w387:=0xccf0ccfcccf0ccfc
def w388:=0xccf4ccf4ccf4ccf4
def w389:=0xccfc00f0ccfc00f0
def w390:=0xccfcccf0ccfcccf0
def w391:=0xccffccc0ccffccc0
def w392:=0xcececececececece
def w393:=0xdcdcdcdcdcdcdcdc
def w394:=0xe0e0e0e0e0e0e0e0
def w395:=0xeaeaeaeaeaeaeaea
def w396:=0xf0000f00f0000f00
def w397:=0xf000f300f000f300
def w398:=0xf00f0000f00f0000
def w399:=0xf030f030f030f030
def w400:=0xf0f00f00f0f00f00
def w401:=0xf0f07000f0f07000
def w402:=0xf0f0f030f0f0f030
def w403:=0xf0f0f050f0f0f050
def w404:=0xf0f0f0fcf0f0f0fc
def w405:=0xf0f0faf0f0f0faf0
def w406:=0xf0f0fc00f0f0fc00
def w407:=0xf3003300f3003300
def w408:=0xf300f300f300f300
def w409:=0xf3f03300f3f03300
def w410:=0xf3f0f3f0f3f0f3f0
def w411:=0xf3f0fff0f3f0fff0
def w412:=0xf3fff0f0f3fff0f0
def w413:=0xf500f500f500f500
def w414:=0xf5f0fff0f5f0fff0
def w415:=0xf7f0f7f0f7f0f7f0
def w416:=0xfafafafafafafafa
def w417:=0xfc00fc00fc00fc00
def w418:=0xfcf00c00fcf00c00
def w419:=0xfcf0dc50fcf0dc50
def w420:=0xff00f300ff00f300
def w421:=0xff00f3f0ff00f3f0
def w422:=0xff00f500ff00f500
def w423:=0xff00ff0cff00ff0c
def w424:=0xff00ffa0ff00ffa0
def w425:=0xff0ffff0ff0ffff0
def w426:=0xff22ff22ff22ff22
def w427:=0xff30fff0ff30fff0
def w428:=0xff33f030ff33f030
def w429:=0xff50fff0ff50fff0
def w430:=0xff555500ff555500
def w431:=0xff70ff70ff70ff70
def w432:=0xffaaffaaffaaffaa
def w433:=0xffc0ffc0ffc0ffc0
def w434:=0xffccff00ffccff00
def w435:=0xfff000f0fff000f0
def w436:=0xfff0f3f0fff0f3f0
def w437:=0xfff0f5f0fff0f5f0
def w438:=0xfff0ff30fff0ff30
def w439:=0xfff0ff50fff0ff50
def w440:=0xfff0fffcfff0fffc
def w441:=0xfffafff0fffafff0
def w442:=0xfffcfff0fffcfff0
def w443:=0xffff00ccffff00cc
def w444:=0xffff0c0cffff0c0c
def w445:=0xffff3f00ffff3f00
def w446:=0xffff5f00ffff5f00
def w447:=0xffff7070ffff7070
def w448:=0xffffa0aaffffa0aa
def w449:=0xffffccf0ffffccf0
def w450:=0xfffff030fffff030
def w451:=0xfffff300fffff300
def w452:=0xfffff500fffff500
def w453:=0xfffffaf0fffffaf0
def w454:=0xffffffa0ffffffa0
def w455:=0xffffffc0ffffffc0
def w456:=0xffffffff00000000

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w243,w4],[w3,w379]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w48,w3,w4],[w58,w3,w4],[w23,w3,w4],[w3,w70,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x1302]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 4485090715960753726
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32]
def s1_QM : List Nat := [1,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w4,w262],[w392,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w48,w4,w2],[w147,w4,w2],[w4,w108,w2],[w4,w2,w416]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [786]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2170205185142300190
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16]
def s2_QM : List Nat := [1,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_1:=[[w108,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2:=[[w147,w4,w2],[w94,w3,w2],[w3,w108,w2],[w4,w108,w2],[w108,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 2 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 5 = s2_d_2.length := rfl
def s2_d_3:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 5) (nx := s2_x_2) (decHints s2_P 5 [0x10432]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 574780672900204538
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,3,1)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s3_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s3_d_3:=[[w3,w4,w75,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [6]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
def s3_d_4:=[[w32,w3,w4,w2,w0],[w334,w3,w4,w2,w0],[w38,w3,w4,w2,w0],[w3,w4,w2,w0,w432]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 1) (nx := s3_x_3) (decHints s3_P 12 [0x204200251302]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 4 = s3_d_4.length := rfl
def s3_d_5:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 4) (nx := s3_x_4) (decHints s3_P 18 [0x10073983e1021e0,0x1e125e]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 1880844493789993498
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16]
def s4_QM : List Nat := [1,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w3,w372],[w395,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w314,w3,w2],[w94,w3,w2],[w3,w70,w2],[w3,w108,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [531]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 13599952493558414524
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128]
def s7_QM : List Nat := [1,2,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w328,w2],[w133,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w94,w4,w2],[w233,w4,w2],[w42,w4,w2],[w23,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [1]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x1302]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 557328958052108220
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[1,3,0],false),(71777214294589695,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(3,[(0,0,1)]),(3,[(3,0,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7,8,9,10],[0,1,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128,256,512,1024]
def s8_QM : List Nat := [1,2,64,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 13 13 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,13,14,9,10,15,16,17],[18,11,12,19,20,21,22,23,25,26,28,29,24,27,30,31],[32,33]]
def s8_d_3:=[[w189,w4,w2,w0],[w374,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4:=[[w214,w3,w4,w2,w0],[w65,w58,w3,w2,w0],[w65,w94,w4,w2,w0],[w65,w42,w4,w2,w0],[w65,w42,w2,w0],[w65,w3,w2,w71,w0],[w145,w3,w4,w2,w0],[w58,w94,w4,w2,w0],[w58,w94,w2,w0],[w58,w42,w4,w2,w0],[w58,w3,w2,w0,w126],[w226,w3,w4,w2,w0],[w94,w4,w2,w0,w8],[w94,w2,w71,w0],[w59,w4,w2,w0,w8],[w42,w4,w2,w0,w8],[w42,w2,w0,w126],[w18,w4,w2,w0,w8],[w3,w40,w4,w2,w0],[w3,w4,w2,w261,w0],[w3,w4,w2,w0,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 38 [0x1102e5002205312,0x11068800e8a23e60,0x2120502e79]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 21 = s8_d_4.length := rfl
def s8_d_5:=[[w65,w3,w4,w2,w0],[w58,w3,w4,w2,w0],[w94,w4,w2,w0],[w42,w4,w2,w0],[w3,w4,w2,w71,w0],[w3,w4,w2,w0,w126],[w3,w4,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 21) (nx := s8_x_4) (decHints s8_P 157 [0x3b500395c3441221,0x12214004a5b2b54b,0xb9b66bb496c40033,0x1b7e20e1acb3003a,0x1b02b07b0ab9beb0,0xb00b7e12117b1bdb,0xfb0b04b3b0c06b0b,0x10138eb08006b0b,0xb04035b2e0302020,0x20010174000c0708,0x41c0031e040cb020,0xc22c21213c1dbfb0,0x334340e30904]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 7 = s8_d_5.length := rfl
def s8_d_6:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 7) (nx := s8_x_5) (decHints s8_P 26 [0x212121212b2123b1,0x438b3495b43a4b3]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 3182967604875373612
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32]
def s9_QM : List Nat := [1,2,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w4,w394],[w393,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w147,w4,w2],[w233,w4,w2],[w23,w4,w2],[w4,w108,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [1]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x1203]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 552825289704212396
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[1,3,0],false),(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,0,1)]),(4,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(0,[(2,0,1)]),(1,[(2,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128,256,512,1024]
def s10_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4,5,6,10,12,13,7,11,8,9,14,15],[16,17,20,18,19,31,32,33,21,22,23,24,25,26,27,28],[29,30,34,35,36,37,38,39,40,41,42,43,44]]
def s10_d_3:=[[w145,w118,w2,w0],[w118,w139,w71,w0],[w3,w75,w71,w0],[w3,w100,w71,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [4]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 4 = s10_d_3.length := rfl
def s10_d_4:=[[w129,w3,w4,w2,w0],[w32,w48,w4,w2,w0],[w32,w58,w3,w2,w0],[w32,w12,w3,w4,w2],[w32,w10,w3,w4,w2],[w32,w3,w4,w2,w126],[w32,w3,w4,w2,w8],[w32,w3,w2,w71,w0],[w145,w3,w4,w2,w0],[w145,w3,w2,w71,w0],[w58,w38,w3,w2,w0],[w226,w3,w4,w2,w0],[w333,w2,w71,w0],[w59,w4,w2,w0,w8],[w241,w3,w4,w2,w0],[w241,w4,w2,w0],[w97,w3,w4,w2,w0],[w118,w3,w4,w2,w0],[w118,w3,w2,w71,w0],[w118,w4,w2,w0],[w118,w2,w71,w0],[w38,w3,w4,w2,w126],[w38,w3,w4,w2,w8],[w38,w3,w2,w71,w0],[w360,w3,w4,w2,w0],[w18,w3,w4,w2,w0],[w18,w4,w2,w0],[w18,w4,w2,w0,w8],[w3,w4,w2,w75,w0],[w3,w4,w2,w262,w0],[w3,w4,w2,w410,w0],[w3,w4,w2,w100,w0],[w3,w4,w2,w0,w166],[w3,w4,w2,w0,w426],[w3,w2,w417,w71,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 4) (nx := s10_x_3) (decHints s10_P 64 [0xe4207141812b0316,0x401522b2621b4420,0xba2a24a420e4104,0x283664193722a244,0x296020]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 35 = s10_d_4.length := rfl
def s10_d_5:=[[w32,w3,w4,w2,w0],[w48,w3,w4,w2,w0],[w58,w3,w2,w0],[w12,w3,w4,w2,w0],[w147,w3,w4,w2,w0],[w10,w3,w4,w2,w0],[w38,w3,w4,w2,w0],[w3,w4,w2,w71,w0],[w3,w4,w2,w0,w126],[w3,w4,w2,w0,w8],[w3,w2,w71,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 35) (nx := s10_x_4) (decHints s10_P 236 [0x32b3317bc1022035,0x5b3b4b86b0e350b3,0x3157fc5130220119,0xe11e013e0110b311,0x2c3351e11b81b7b1,0x1150e1950e150220,0x20520d212cc10200,0x1c0c223322020200,0x20023b50012dc102,0x63315ec102203500,0x5bb5ab7bcb350e3,0x323225c23c14022,0x28b250020201012e,0x21e023227c4bab20,0xc8c5bbb00db12120,0x12020113fb3739ca,0x6c4c0e141e15150e,0xe10e046b4cbeb422,0x29b21d1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 11 = s10_d_5.length := rfl
def s10_d_6:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 11) (nx := s10_x_5) (decHints s10_P 26 [0x3735b10b3103b30,0x9b14b08b01807b6b,145]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 3241515293398019324
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s11_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12460524401540771052
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12465028069888666876
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,256,512,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 10083713430938749936
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,3,0)]),(1,[(0,0,2),(3,3,1)]),(0,[(3,0,1)]),(1,[(0,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,64,128,256,512,2048,32768]
def s14_QM : List Nat := [1,2,4,8,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,8,9,14,15],[16]]
def s14_d_3:=[[w13,w3,w5,w0],[w13,w3,w4,w0],[w3,w5,w6,w0],[w3,w4,w6,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 4 [0x6677]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := rfl
def s14_d_4:=[[w58,w3,w4,w2,w0],[w12,w3,w4,w2,w0],[w10,w3,w2,w0],[w3,w70,w4,w2,w0],[w3,w5,w4,w2,w0],[w3,w5,w2,w0],[w3,w4,w19,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 21 [0xb54302b0e20e11b,0x118a225419]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 7 = s14_d_4.length := rfl
def s14_d_5:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 7) (nx := s14_x_4) (decHints s14_P 20 [0xb3b1810b36e032e0,0x9225ba1214]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 16918030148870662856
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3:=[[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 243066767866301424
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,7,[1,3,2,4],false) := mkSlice (w := 1) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3689348814741910323,6,[4,0,3,2],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (1085102592571150095,5,[0,4,3,1],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (14355442858917939,4,[2,4,0],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (1229782938247303441,4,[4,3,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (2459565876494606882,4,[3,4,2],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (723401728380766730,4,[3,4,1],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (57421771435671756,4,[2,4,0],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (361700864190383365,3,[4,3,1],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SliceProp true s16_R s16_T (280375465148160,3,[2,1,0],true) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,7,[1,3,2,4],false),(14757395258967641292,7,[0,2,3,4],false),(3689348814741910323,6,[4,0,3,2],false),(281470681808895,6,[0,1,2,3],false),(1085102592571150095,5,[0,4,3,1],false),(17361641481138401520,4,[4,3,0,1],true),(14355442858917939,4,[2,4,0],false),(18374966859414961920,4,[4,2,1,0],true),(18446462603027742720,4,[2,3,1,0],true),(1229782938247303441,4,[4,3,2],false),(2459565876494606882,4,[3,4,2],false),(9838263505978427528,4,[2,3,4],false),(723401728380766730,4,[3,4,1],false),(868082074056920076,4,[0,4,3],false),(57421771435671756,4,[2,4,0],false),(93823560602965,4,[2,1,3],false),(187647121205930,4,[1,2,3],false),(361700864190383365,3,[4,3,1],false),(13889313184910721216,3,[4,3,0],true),(12249977906276641280,3,[4,2,1],true),(225176545447116,3,[0,2,3],false),(280375465148160,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_21
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(9,[]),(4,[]),(2,[]),(5,[]),(3,[]),(13,[]),(12,[]),(15,[]),(8,[]),(1,[]),(0,[]),(21,[]),(10,[]),(19,[]),(18,[]),(11,[]),(16,[]),(14,[]),(3,[(0,1,3)]),(17,[]),(2,[(1,0,3)]),(6,[(0,1,2)]),(20,[]),(3,[(3,1,3)]),(3,[(0,1,3),(1,4,2)]),(3,[(3,2,3)]),(9,[(1,0,2)]),(2,[(3,0,3)]),(12,[(0,0,2)]),(15,[(0,1,2)]),(1,[(1,1,3)]),(2,[(2,0,3)]),(1,[(1,2,3)]),(9,[(1,0,1)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(6,[(0,0,2)]),(2,[(0,0,3)]),(3,[(0,1,3),(3,4,2)]),(3,[(0,2,3)]),(0,[(1,1,3)]),(1,[(1,2,3),(0,0,4)]),(15,[(3,1,2)]),(14,[(0,1,2)]),(9,[(2,0,2)]),(0,[(2,1,2)]),(0,[(1,2,3)]),(0,[(3,0,1)]),(6,[(2,1,2)]),(6,[(2,0,2)]),(16,[(0,0,2)]),(1,[(1,1,2),(0,0,4)]),(1,[(3,1,3)]),(12,[(2,0,2)]),(1,[(3,2,3)]),(9,[(2,0,1)]),(13,[(2,0,1)]),(0,[(1,1,3),(3,2,4)]),(0,[(0,0,1)]),(16,[(3,0,2)]),(15,[(0,1,2),(1,3,0)]),(1,[(1,1,3),(3,2,4)]),(13,[(0,0,2)]),(1,[(3,1,3),(1,4,2)]),(1,[(2,0,3)]),(0,[(1,2,3),(0,0,1)]),(1,[(2,0,2)]),(2,[(3,3,0),(1,4,2)]),(1,[(0,0,3)]),(1,[(1,1,2),(2,4,3)]),(10,[(1,0,1)]),(11,[(1,0,1)]),(0,[(1,2,3),(3,0,1)]),(1,[(1,2,3),(3,0,4)]),(1,[(2,0,1)]),(0,[(2,1,3)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(1,[(1,1,3),(0,0,3)]),(1,[(1,2,3),(0,0,3)]),(14,[(0,0,2)]),(1,[(1,1,3),(2,0,3)]),(1,[(3,1,3),(3,4,0)]),(0,[(1,2,3),(0,1,4)]),(0,[(3,2,1),(1,4,3)]),(1,[(0,0,3),(1,4,2)]),(1,[(1,2,3),(2,0,3)]),(0,[(1,2,1),(2,4,3)]),(9,[(3,2,0),(1,3,1)]),(1,[(2,1,2)]),(6,[(1,0,1)]),(0,[(1,1,2),(3,0,1)]),(0,[(2,1,2),(0,0,1)]),(0,[(2,1,3),(1,4,2)]),(1,[(1,1,3),(0,0,4)]),(1,[(1,2,1),(0,4,3)]),(0,[(1,1,3),(0,0,1)]),(13,[(0,0,1)]),(13,[(3,0,2)]),(14,[(3,1,2)]),(1,[(1,1,2),(0,0,3)]),(1,[(1,2,1),(3,0,4)]),(1,[(2,0,1),(1,4,2)]),(1,[(2,0,3),(1,4,2)]),(1,[(2,0,3),(3,1,3)]),(14,[(2,1,2)]),(0,[(1,1,3),(2,1,2)]),(0,[(2,1,2),(3,0,1)]),(0,[(2,1,3),(0,0,1)]),(0,[(2,1,3),(3,0,1)]),(1,[(2,0,2),(1,4,3)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(2,0,2)]),(1,[(2,0,3),(3,2,3)]),(9,[(3,1,0),(1,3,2)]),(16,[(0,0,2),(3,3,1)]),(1,[(0,0,1)]),(17,[(1,0,1)]),(1,[(0,0,1),(1,4,2)]),(1,[(2,0,1),(1,4,3)]),(0,[(0,0,1),(1,2,3),(3,4,5)]),(1,[(0,0,3),(1,4,2),(1,1,2)]),(11,[(2,0,1)]),(12,[(0,1,2)]),(12,[(3,1,2)]),(14,[(3,0,2)]),(1,[(1,2,3),(0,0,1)]),(1,[(1,2,3),(2,0,1)]),(1,[(1,2,3),(2,0,4)]),(6,[(3,2,0),(3,3,1)]),(13,[(3,0,2),(1,3,1)]),(1,[(0,0,1),(1,4,2),(1,2,3)]),(1,[(1,1,2),(0,0,4),(2,4,3)]),(6,[(2,0,1)]),(10,[(3,0,1)]),(13,[(2,0,2)]),(0,[(1,2,3),(2,1,4)]),(1,[(2,0,3),(2,1,2)]),(1,[(2,1,2),(0,0,3)]),(1,[(3,2,3),(3,4,0)]),(1,[(2,0,3),(1,1,3),(0,0,5)]),(1,[(2,0,3),(1,2,3),(0,0,5)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,8,9,11,15,16,19,20,22,24,25],[0,3,10,12,13,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,128,256,512,2048,32768,65536,524288,1048576,4194304,16777216,33554432]
def s16_QM : List Nat := [1,8,1024,4096,8192,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 144 144 16383 14 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,65535]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,1,7,3,8,13,9,5,6,15,10,14,16,4,20],[17,19,18,11,26,22,12,25,23,27,21,30,31,28,29,36],[35,40,43,34,44,38,41,42,37,32,33,53,24,52,50,48],[51,62,46,49,59,47,61,58,71,39,45,55,63,60,64,56],[65,1169,67,57,54,66,68,144,211,70,74,75,72,154,179,76],[145,147,174,210,419,73,146,201,282,286,411,80,81,170,193,223],[284,77,78,79,84,160,163,173,175,194,196,279,289,302,398,83],[85,155,157,158,161,162,164,165,166,168,169,176,177,184,192,212],[227,243,262,263,264,285,293,297,415,69,86,87,88,89,103,148],[149,151,156,167,171,181,182,183,185,187,188,197,198,199,200,202],[207,208,214,215,219,229,231,241,258,268,270,271,273,288,292,361],[426,971,990,90,97,150,152,153,159,172,178,180,186,191,195,204],[213,216,218,222,224,226,228,238,239,242,245,252,255,256,265,266],[267,272,280,281,283,298,300,303,304,328,365,376,414,483,528,91],[205,209,217,221,225,230,232,233,235,236,237,240,244,248,249,253],[259,261,269,276,277,287,291,296,301,305,312,317,325,332,363,364],[396,397,403,406,408,422,482,495,504,512,514]]
def s16_d_3:=[[w24,w155,w6,w0],[w184,w52,w0,w22],[w236,w6,w0,w1],[w244,w49,w0,w1],[w39,w6,w0,w53],[w373,w43,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 6 = s16_d_3.length := rfl
def s16_d_4:=[[w76,w117,w49,w0,w1],[w76,w25,w6,w0,w1],[w76,w39,w6,w0,w1],[w11,w20,w12,w23,w4],[w11,w239,w4,w2,w0],[w174,w3,w6,w0,w1],[w17,w39,w6,w0,w1],[w24,w63,w3,w6,w0],[w24,w34,w3,w2,w0],[w24,w34,w3,w6,w0],[w24,w35,w6,w0,w22],[w24,w84,w6,w0,w22],[w24,w25,w6,w0,w22],[w24,w39,w6,w0,w1],[w24,w39,w6,w0,w22],[w24,w364,w6,w0,w1],[w24,w3,w5,w2,w30],[w24,w3,w5,w6,w30],[w24,w3,w43,w2,w0],[w24,w3,w43,w6,w0],[w24,w3,w91,w6,w0],[w24,w3,w49,w0,w22],[w24,w3,w6,w0,w54],[w37,w3,w6,w0,w22],[w215,w144,w4,w2,w0],[w144,w14,w4,w2,w0],[w15,w130,w3,w5,w1],[w15,w34,w3,w6,w1],[w15,w89,w6,w0,w1],[w15,w39,w6,w0,w1],[w15,w3,w5,w121,w1],[w28,w3,w6,w0,w54],[w112,w3,w5,w2,w1],[w112,w3,w74,w2,w1],[w93,w13,w35,w0,w1],[w130,w13,w3,w0,w1],[w130,w103,w3,w0,w1],[w220,w3,w5,w2,w0],[w220,w3,w5,w6,w0],[w179,w106,w2,w0,w1],[w67,w39,w6,w0,w1],[w14,w115,w3,w5,w1],[w305,w3,w5,w0,w1],[w306,w3,w5,w0,w1],[w78,w3,w74,w2,w0],[w78,w3,w381,w2,w0],[w78,w3,w383,w2,w0],[w308,w3,w5,w0,w1],[w44,w18,w5,w2,w1],[w115,w3,w5,w2,w1],[w115,w3,w74,w2,w1],[w13,w132,w3,w0,w1],[w13,w132,w3,w30,w1],[w13,w34,w29,w0,w1],[w13,w34,w16,w0,w1],[w13,w34,w3,w107,w0],[w13,w34,w3,w0,w54],[w13,w103,w3,w0,w1],[w13,w149,w43,w0,w1],[w13,w35,w52,w0,w1],[w13,w89,w51,w0,w1],[w13,w106,w43,w0,w1],[w13,w117,w49,w0,w1],[w13,w3,w51,w1,w7],[w13,w3,w43,w0,w54],[w13,w3,w195,w0,w1],[w13,w3,w6,w30,w1],[w13,w3,w123,w0,w1],[w131,w3,w6,w0,w1],[w66,w35,w6,w0,w1],[w66,w59,w6,w0,w1],[w66,w25,w6,w0,w1],[w66,w18,w6,w0,w1],[w66,w39,w2,w0,w1],[w63,w35,w2,w0,w1],[w63,w35,w6,w0,w1],[w63,w84,w2,w0,w1],[w63,w151,w2,w0,w1],[w63,w151,w6,w0,w1],[w63,w25,w6,w0,w1],[w63,w154,w6,w0,w1],[w63,w3,w91,w0,w1],[w63,w3,w52,w6,w0],[w34,w35,w6,w0,w1],[w34,w29,w2,w0,w207],[w34,w29,w6,w0,w1],[w34,w25,w6,w0,w1],[w34,w16,w19,w2,w1],[w34,w16,w2,w0,w207],[w34,w16,w6,w0,w1],[w34,w3,w2,w0,w54],[w34,w3,w52,w6,w0],[w103,w3,w6,w0,w1],[w149,w43,w6,w0,w1],[w150,w49,w6,w0,w1],[w35,w5,w6,w30,w1],[w35,w43,w6,w0,w1],[w35,w91,w6,w0,w1],[w35,w52,w6,w0,w22],[w35,w49,w6,w0,w1],[w35,w6,w0,w1,w54],[w184,w6,w0,w1],[w184,w6,w0,w1,w22],[w236,w5,w2,w0,w1],[w84,w52,w6,w0,w22],[w84,w49,w6,w0,w1],[w341,w26,w2,w0,w1],[w342,w6,w0,w1,w22],[w343,w5,w6,w0,w1],[w187,w5,w2,w0,w1],[w187,w5,w6,w0,w1],[w187,w4,w6,w0,w1],[w344,w5,w6,w0,w1],[w345,w4,w2,w0,w96],[w346,w89,w51,w0,w1],[w81,w89,w51,w2,w1],[w348,w43,w2,w0,w1],[w89,w51,w2,w56,w1],[w106,w43,w6,w0,w1],[w106,w2,w123,w0,w1],[w68,w5,w2,w0,w36],[w117,w49,w6,w0,w1],[w25,w5,w140,w0,w1],[w25,w5,w6,w30,w1],[w25,w5,w123,w0,w1],[w25,w4,w140,w0,w1],[w25,w43,w6,w0,w1],[w25,w91,w6,w0,w1],[w25,w52,w6,w0,w22],[w25,w49,w6,w0,w1],[w25,w6,w0,w1,w54],[w244,w6,w0,w1,w22],[w39,w5,w2,w0,w53],[w39,w98,w2,w0,w1],[w39,w51,w2,w0,w1],[w39,w99,w6,w0,w1],[w39,w52,w6,w0,w22],[w39,w49,w6,w0,w1],[w39,w6,w0,w8,w1],[w39,w6,w0,w1,w9],[w39,w6,w0,w1,w45],[w39,w6,w0,w1,w7],[w3,w194,w6,w0,w1],[w3,w98,w49,w0,w1],[w3,w43,w2,w0,w54],[w3,w121,w6,w0,w1],[w3,w52,w6,w0,w54],[w3,w6,w0,w1,w271],[w3,w6,w0,w53,w22],[w3,w6,w0,w54,w7],[w367,w5,w2,w0,w1],[w155,w2,w6,w0,w1],[w155,w6,w0,w1],[w155,w6,w0,w1,w22],[w369,w5,w6,w0,w1],[w250,w5,w6,w0,w1],[w250,w4,w6,w0,w1],[w371,w5,w6,w0,w1],[w4,w2,w0,w205,w9],[w4,w2,w56,w96],[w4,w2,w205,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 6) (nx := s16_x_3) (decHints s16_P 94 [0xf06771c0f2c1161f,0x13d05c6d5d2b6d45,0x10db2b3d2bac2b0e,0xc1e16d6d61f155f,0xf6d0c51f1b6d6d0c,0xdb115d5d1161f1b1,0x51f1145f61f0e10c,0x45f3d0cb1f10c17d,0x6d1b1b6d6d11032c,0xf11f1b380df6dc0f,0x5ca1f5c5ca1f2c11,0x1fda1f]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 161 = s16_d_4.length := by decide +kernel
def s16_d_5_0:=[[w92,w3,w5,w6,w0,w1],[w87,w20,w3,w5,w2,w1],[w87,w20,w3,w74,w2,w1],[w212,w44,w3,w4,w2,w1],[w212,w44,w3,w4,w0,w1],[w76,w24,w3,w6,w0,w1],[w76,w67,w3,w5,w0,w1],[w76,w39,w5,w2,w0,w1],[w76,w3,w5,w49,w0,w1],[w76,w3,w49,w0,w1],[w76,w3,w6,w0,w1],[w76,w3,w6,w0,w1,w22],[w173,w14,w16,w4,w2,w0],[w142,w62,w18,w2,w0,w1],[w142,w62,w3,w2,w0,w1],[w11,w32,w14,w4,w2,w0],[w11,w32,w10,w2,w0,w9],[w11,w32,w4,w2,w0,w36],[w11,w20,w12,w3,w4,w2],[w11,w20,w23,w4,w2,w0],[w11,w20,w69,w4,w2,w0],[w11,w12,w23,w4,w0,w9],[w11,w12,w3,w4,w2,w30],[w11,w14,w10,w3,w2,w0],[w11,w14,w46,w3,w2,w0],[w11,w14,w23,w4,w2,w0],[w11,w14,w242,w4,w2,w0],[w11,w14,w16,w4,w2,w0],[w11,w14,w3,w5,w2,w0],[w11,w14,w3,w26,w2,w0],[w11,w14,w3,w4,w2,w0],[w11,w44,w3,w4,w0,w1],[w11,w114,w3,w4,w2,w0],[w11,w10,w23,w2,w0,w7],[w11,w10,w69,w2,w0,w9],[w11,w10,w3,w2,w60,w0],[w11,w10,w3,w2,w0,w53],[w11,w10,w3,w2,w0,w36],[w11,w10,w3,w2,w0,w73],[w11,w10,w2,w56,w1],[w11,w62,w18,w2,w0,w1],[w11,w46,w23,w2,w0,w7],[w11,w46,w16,w2,w0],[w11,w66,w3,w2,w0,w1],[w11,w34,w3,w2,w0],[w11,w105,w4,w2,w0,w7],[w11,w23,w4,w2,w0,w36],[w11,w23,w4,w2,w0,w31],[w11,w97,w4,w2,w0,w36],[w11,w3,w5,w19,w2,w7],[w11,w3,w5,w2,w60,w0],[w11,w3,w5,w2,w0,w53],[w11,w3,w5,w2,w0,w36],[w11,w3,w5,w2,w0,w73],[w11,w3,w5,w2,w30],[w11,w3,w4,w2,w138,w0],[w11,w3,w51,w2,w0,w1],[w11,w3,w43,w2,w0],[w11,w4,w86,w2,w0,w7],[w11,w4,w2,w0,w125],[w11,w4,w2,w0,w125,w9],[w11,w4,w2,w0,w56,w9],[w11,w4,w2,w0,w168,w9],[w11,w4,w2,w56,w7],[w64,w14,w16,w4,w2,w0],[w174,w3,w5,w2,w0,w1],[w174,w3,w51,w2,w0,w1],[w17,w12,w18,w4,w0,w1],[w17,w67,w3,w5,w0,w1],[w17,w14,w10,w3,w0,w1],[w17,w14,w3,w5,w0,w1],[w17,w61,w3,w6,w0,w1],[w17,w10,w16,w2,w0,w1],[w17,w35,w5,w6,w0,w1],[w17,w35,w4,w6,w0,w1],[w17,w25,w5,w2,w0,w1],[w17,w25,w5,w6,w0,w1],[w17,w25,w4,w6,w0,w1],[w17,w18,w5,w2,w0,w1],[w17,w18,w40,w2,w0,w1],[w17,w39,w5,w2,w0,w1],[w17,w16,w5,w2,w0,w1],[w17,w3,w5,w418,w0,w1],[w17,w3,w5,w6,w0,w9],[w17,w3,w74,w2,w0,w9],[w17,w3,w6,w0,w1,w22],[w175,w10,w3,w2,w0,w1],[w175,w3,w5,w2,w0,w1],[w176,w10,w3,w2,w0,w1],[w176,w3,w5,w2,w0,w1],[w24,w28,w3,w5,w2,w0],[w24,w28,w3,w5,w6,w0],[w24,w28,w3,w4,w2,w0],[w24,w28,w3,w4,w6,w0],[w24,w93,w3,w5,w2,w0],[w24,w93,w3,w5,w6,w0],[w24,w41,w3,w5,w2,w0],[w24,w41,w3,w5,w6,w0],[w24,w61,w3,w6,w0,w1],[w24,w13,w3,w6,w0,w1],[w24,w35,w5,w2,w0,w1],[w24,w35,w5,w6,w0,w1],[w24,w35,w4,w2,w0,w1],[w24,w35,w4,w6,w0,w1],[w24,w25,w5,w2,w0,w1],[w24,w25,w5,w6,w0,w1],[w24,w25,w4,w2,w0,w1],[w24,w25,w4,w6,w0,w1],[w24,w3,w5,w2,w0,w9],[w24,w3,w5,w2,w0,w45],[w24,w3,w5,w2,w0,w7],[w24,w3,w5,w6,w0,w9],[w24,w3,w5,w6,w0,w45],[w24,w3,w5,w6,w0,w7],[w24,w3,w4,w6,w0,w7],[w24,w3,w2,w6,w0,w22],[w24,w3,w6,w0,w1,w22],[w24,w3,w6,w0,w22],[w27,w14,w16,w4,w2,w0],[w37,w44,w3,w4,w2,w1],[w37,w13,w3,w5,w0,w1],[w37,w13,w3,w4,w0,w1],[w37,w3,w5,w19,w2,w1],[w37,w3,w5,w2,w0,w22],[w37,w3,w5,w2,w0,w9],[w37,w3,w5,w6,w0,w1],[w37,w3,w40,w19,w2,w1],[w37,w3,w40,w6,w0,w1],[w213,w62,w3,w2,w0,w1],[w282,w78,w3,w4,w2,w0],[w215,w88,w3,w4,w2,w0],[w283,w3,w4,w2,w0],[w284,w88,w4,w2,w0],[w216,w158,w2,w0,w1],[w144,w88,w4,w2,w0],[w144,w4,w2,w0,w7],[w77,w15,w4,w2,w7],[w77,w14,w4,w2,w0,w7],[w77,w4,w33,w2,w0,w7],[w177,w10,w3,w2,w0,w1],[w177,w3,w5,w2,w0,w1],[w15,w14,w3,w5,w4,w1],[w15,w14,w3,w5,w2,w1],[w15,w14,w3,w5,w1],[w15,w61,w3,w6,w0,w1],[w15,w13,w3,w5,w1,w7],[w15,w34,w3,w5,w2,w1],[w15,w234,w4,w79,w0,w1],[w15,w35,w5,w6,w0,w1],[w15,w35,w4,w6,w0,w1],[w15,w89,w5,w2,w0,w1],[w15,w89,w51,w2,w0,w1],[w15,w152,w4,w79,w0,w1],[w15,w25,w5,w2,w0,w1],[w15,w25,w5,w6,w0,w1],[w15,w25,w4,w6,w0,w1],[w15,w39,w5,w2,w0,w1],[w15,w3,w5,w2,w1,w36],[w15,w3,w5,w6,w8,w1],[w15,w3,w5,w6,w1,w7],[w15,w3,w4,w6,w1,w7],[w15,w3,w51,w6,w0,w1],[w15,w3,w6,w0,w1,w22],[w178,w152,w4,w2,w0,w1],[w289,w88,w3,w4,w2,w0],[w28,w44,w3,w4,w2,w1],[w28,w13,w3,w5,w0,w54],[w28,w13,w3,w4,w0,w54],[w28,w13,w3,w6,w0,w1],[w28,w35,w5,w6,w0,w1],[w28,w35,w4,w6,w0,w1],[w28,w25,w5,w6,w0,w1],[w28,w25,w4,w6,w0,w1],[w28,w3,w5,w2,w0,w54],[w28,w3,w4,w2,w0,w54],[w20,w112,w3,w4,w2,w1],[w20,w12,w23,w3,w4,w1],[w20,w12,w21,w3,w4,w2],[w20,w12,w3,w5,w2,w1],[w20,w12,w3,w74,w2,w1],[w20,w78,w3,w4,w2,w0],[w20,w115,w3,w4,w2,w1],[w20,w13,w3,w5,w0,w1],[w20,w13,w3,w74,w0,w1],[w20,w13,w3,w4,w0,w1],[w20,w235,w3,w4,w2,w1],[w20,w104,w3,w4,w2,w1],[w20,w42,w21,w4,w2,w0],[w20,w3,w5,w6,w0,w1],[w20,w3,w74,w266,w0,w1],[w20,w3,w252,w2,w0,w1],[w20,w3,w4,w122,w0,w1],[w20,w3,w4,w2,w101,w1],[w20,w3,w4,w79,w0,w1],[w20,w3,w4,w6,w0,w1],[w20,w3,w4,w266,w0,w1],[w294,w3,w4,w2,w0,w1],[w112,w3,w4,w2,w47,w1],[w112,w3,w4,w2,w0,w1],[w112,w3,w4,w2,w1],[w295,w3,w4,w2,w0,w1],[w88,w14,w3,w4,w2,w0],[w88,w29,w4,w2,w0],[w88,w16,w4,w2,w0],[w88,w3,w4,w33,w2,w0],[w93,w13,w3,w6,w0,w1],[w93,w35,w5,w6,w0,w1],[w93,w25,w5,w6,w0,w1],[w130,w3,w5,w2,w0,w1],[w130,w3,w5,w6,w0,w1],[w298,w44,w3,w4,w0,w1],[w179,w3,w5,w2,w0,w1],[w179,w3,w43,w2,w0,w1],[w12,w10,w3,w2,w124,w1],[w12,w10,w3,w2,w57,w1],[w12,w181,w3,w2,w57,w1],[w12,w68,w5,w2,w0,w1],[w12,w135,w4,w2,w0,w1],[w12,w16,w4,w2,w57,w1],[w12,w3,w5,w55,w0,w9],[w12,w3,w5,w2,w30,w1],[w12,w3,w5,w2,w57,w1],[w12,w3,w120,w2,w30,w1],[w12,w3,w156,w2,w57,w1],[w12,w3,w2,w49,w0,w1],[w224,w3,w5,w2,w0,w1],[w299,w3,w4,w2,w0,w1],[w301,w78,w3,w4,w2,w0],[w113,w16,w4,w2,w0,w1],[w113,w3,w5,w2,w0,w1],[w113,w3,w5,w2,w57,w1],[w113,w3,w156,w2,w0,w1],[w41,w13,w3,w6,w0,w1],[w41,w35,w5,w6,w0,w1],[w41,w25,w5,w6,w0,w1],[w41,w3,w5,w2,w0,w36],[w304,w3,w4,w2,w0,w96],[w67,w84,w5,w2,w0,w1],[w67,w84,w4,w2,w0,w1],[w67,w39,w5,w2,w0,w1],[w67,w39,w4,w2,w0,w1],[w67,w3,w5,w397,w2,w1],[w67,w3,w5,w2,w30,w1],[w67,w3,w5,w0,w1,w9],[w67,w3,w5,w0,w1,w45],[w67,w3,w6,w0,w1,w22],[w14,w146,w3,w4,w0,w1],[w14,w115,w3,w4,w0,w1],[w14,w116,w3,w26,w0,w1],[w14,w116,w3,w4,w0,w1],[w14,w13,w3,w5,w0,w1],[w14,w13,w3,w4,w0,w1],[w14,w10,w29,w2,w0,w1],[w14,w10,w21,w3,w2,w0],[w14,w10,w16,w2,w0,w1],[w14,w46,w29,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 161) (nx := s16_x_4) (decHints s16_P 549 [0xd7f014f04fe1f11b,0x9bf621dfe5fd3f9b,0xc39b0e30abfb1f2c,0x9b3113310cc0f6,0xb1fab11b0c51fab3,0x61f0670f675aa30c,0x76e80df561f675b6,0xbaa1baa5aa1b761f,0x1cd0e029c61c5b51,0xb20e6cd6cd116161,0xe0b61e0bf80df65,0x5ca1d00665cbd66a,0xca0045f58899d66a,0x7f66a1c1ca660021,0x6a1ca1c1e066a0e8,0x5665cd7b5577eb56,0x5c5c6760e75c7565,0x55f0027c9965c1e6,0x51f2b0c128f55f30,0x7f30030a7f19bf2b,0xa2fa5f0b2f0a3f3a,0xfb3fa2f93fb3fb5f,0xc11d3f031b11b193,0x75f51f112b1121f0,0xf065f0b7f0e02b11,0x9b73f30e0c7f0065,0x1f75f1e09b9b110e,0x5f009bc3f63f83f2,0xdf3752b3085f3008,0x7222b8e3f0248eb0,0xdb66766111dfb667,0xd6db2e676677e3f6,0xe00e677f3f66dbf,0x90609f3f0e60e099,0xf71f2b2d5f232f66,0xf6c56f11b11ba622,0xe2b1095f022f2b71,0x1e7fac1e7f2b2b10,0xc8bf611df2b11e2b,0x22f95f09b302c2f1,0x2b9b37f0e7f00308,0xf66f0312b00c2f9b,0xbfd2f3d0f344fd2,0x49fe6ff6f5d12b5d,0x2f27fac7bf812bac,0x3e2f32f61f14f2bd,0xb30336afe2f88f5f,0x2b0302b00e2b5b5,0x76622f3f22b04f03,0x81f11bab2267227,0x5dd8fc6f09f570df,0x1bac59f07fa9ff7f,0xb13f11b22f31f021,0x4fc5f02222f31f09,0x29f081f11bab2369,0xf1dbf5dd8f11c6f1,0x75b094fac59f1107,0x2124fdb1c13da5b0,0x6c31fd5f24f9b0e0,50]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1:=[[w14,w46,w21,w3,w2,w0],[w14,w46,w16,w2,w0,w1],[w14,w34,w3,w2,w0,w1],[w14,w29,w5,w2,w0,w1],[w14,w29,w26,w2,w0,w1],[w14,w29,w4,w2,w0,w1],[w14,w42,w21,w4,w2,w0],[w14,w38,w21,w4,w2,w0],[w14,w21,w16,w4,w2,w0],[w14,w21,w3,w5,w2,w0],[w14,w21,w3,w26,w2,w0],[w14,w16,w5,w2,w0,w1],[w14,w16,w95,w4,w2,w0],[w14,w16,w26,w2,w0,w1],[w14,w16,w4,w2,w83,w0],[w14,w16,w4,w2,w0,w1],[w14,w192,w4,w2,w0,w1],[w14,w249,w4,w2,w0,w1],[w14,w3,w5,w19,w2,w1],[w14,w3,w5,w2,w0,w1],[w14,w3,w5,w2,w30,w1],[w14,w3,w5,w6,w0,w1],[w14,w3,w5,w0,w1,w9],[w14,w3,w120,w2,w0,w1],[w14,w3,w82,w2,w0,w1],[w14,w3,w90,w2,w0,w1],[w14,w3,w26,w2,w0,w1],[w14,w3,w26,w109,w0,w1],[w14,w3,w253,w2,w0,w1],[w14,w3,w254,w2,w0,w1],[w14,w3,w43,w2,w0,w1],[w146,w3,w4,w33,w0,w1],[w146,w3,w4,w2,w0,w1],[w146,w3,w4,w0,w1],[w307,w3,w4,w2,w0,w1],[w78,w3,w5,w2,w0],[w78,w3,w5,w2,w0,w9],[w78,w3,w4,w396,w2,w0],[w78,w3,w4,w2,w47,w0],[w78,w3,w4,w2,w0,w425],[w309,w44,w3,w4,w2,w1],[w44,w59,w4,w0,w1],[w44,w354,w3,w4,w0,w1],[w44,w18,w4,w2,w0,w1],[w44,w18,w4,w2,w1],[w44,w18,w4,w0,w1],[w44,w3,w5,w2,w8,w1],[w44,w3,w5,w2,w1],[w44,w3,w40,w2,w1],[w44,w3,w4,w398,w2,w1],[w44,w3,w4,w2,w162,w1],[w44,w3,w4,w2,w102,w1],[w44,w3,w4,w2,w1,w36],[w44,w3,w4,w2,w1,w270],[w44,w3,w4,w2,w1,w7],[w44,w3,w4,w0,w1,w270],[w44,w3,w4,w0,w1,w9],[w114,w29,w4,w2,w0,w1],[w114,w16,w4,w2,w0,w1],[w114,w3,w5,w2,w1,w7],[w115,w3,w4,w2,w0,w1],[w61,w66,w3,w2,w0,w1],[w61,w3,w98,w2,w0,w1],[w61,w3,w51,w2,w0,w1],[w61,w3,w6,w0,w8,w1],[w61,w3,w6,w0,w1,w9],[w61,w3,w6,w0,w1,w45],[w61,w3,w6,w0,w1,w7],[w313,w3,w43,w2,w0,w1],[w116,w3,w157,w0,w72,w1],[w116,w3,w26,w33,w0,w1],[w316,w3,w119,w0,w50,w1],[w13,w131,w3,w5,w0,w1],[w13,w131,w3,w4,w0,w1],[w13,w34,w3,w2,w0,w1],[w13,w34,w3,w0,w1],[w13,w34,w3,w0,w1,w7],[w13,w35,w6,w0,w1],[w13,w59,w5,w0,w8,w1],[w13,w29,w5,w0,w1,w7],[w13,w29,w4,w0,w1,w7],[w13,w25,w2,w6,w0,w1],[w13,w25,w6,w0,w1],[w13,w18,w5,w0,w8,w1],[w13,w18,w4,w0,w8,w1],[w13,w16,w5,w0,w1,w7],[w13,w16,w4,w0,w1,w7],[w13,w3,w5,w107,w0,w7],[w13,w3,w5,w121,w0,w1],[w13,w3,w5,w2,w30,w1],[w13,w3,w5,w60,w0,w1],[w13,w3,w5,w0,w50,w1],[w13,w3,w5,w0,w30,w1],[w13,w3,w5,w0,w72,w1],[w13,w3,w5,w0,w1,w53],[w13,w3,w5,w0,w1,w31],[w13,w3,w5,w0,w54,w7],[w13,w3,w5,w30,w1],[w13,w3,w98,w0,w1],[w13,w3,w120,w0,w30,w1],[w13,w3,w4,w107,w0,w7],[w13,w3,w4,w121,w0,w1],[w13,w3,w4,w60,w0,w1],[w13,w3,w4,w0,w30,w1],[w13,w3,w4,w0,w1,w31],[w13,w3,w4,w0,w54,w7],[w13,w3,w51,w0,w1],[w13,w3,w43,w2,w0,w1],[w13,w3,w43,w0,w1],[w13,w3,w107,w6,w0,w1],[w13,w3,w52,w6,w0,w1],[w13,w3,w49,w0,w1],[w13,w3,w6,w0,w8,w1],[w13,w3,w6,w0,w1,w54],[w13,w3,w6,w0,w1,w9],[w13,w3,w6,w0,w1,w45],[w13,w3,w6,w0,w1,w7],[w131,w3,w5,w2,w0,w1],[w131,w3,w4,w2,w0,w1],[w10,w105,w3,w2,w0,w1],[w10,w134,w2,w0,w1],[w10,w38,w21,w2,w0,w9],[w10,w135,w2,w0,w1],[w10,w18,w2,w0,w1],[w10,w18,w2,w56,w1],[w10,w21,w3,w2,w0,w36],[w10,w21,w3,w2,w0,w73],[w10,w16,w33,w2,w0,w1],[w10,w16,w2,w0,w1],[w10,w16,w2,w0,w1,w9],[w10,w85,w2,w0,w1],[w10,w3,w136,w2,w0,w1],[w10,w3,w2,w200,w0,w1],[w10,w3,w2,w0,w125,w1],[w318,w3,w2,w0,w1],[w319,w3,w2,w0,w1],[w322,w3,w2,w0,w1],[w132,w3,w5,w2,w0,w1],[w132,w3,w5,w2,w30,w1],[w132,w3,w5,w2,w1],[w229,w18,w2,w0,w1],[w181,w16,w2,w0,w1],[w230,w135,w2,w0,w1],[w62,w18,w2,w0,w1],[w62,w246,w2,w0,w1],[w62,w85,w2,w0,w1],[w62,w3,w2,w0,w170,w1],[w46,w29,w33,w2,w0,w1],[w46,w105,w3,w2,w0,w1],[w46,w21,w16,w2,w0],[w46,w16,w33,w2,w0,w1],[w46,w16,w2,w0,w1],[w46,w85,w2,w0,w1],[w46,w3,w2,w199,w0,w1],[w231,w85,w2,w0,w1],[w324,w3,w26,w2,w0,w1],[w325,w3,w2,w0,w1],[w66,w59,w5,w2,w0,w1],[w66,w59,w2,w0,w1],[w66,w18,w5,w2,w0,w1],[w66,w18,w2,w0,w1],[w66,w3,w2,w0,w1,w22],[w66,w3,w6,w0,w8,w1],[w66,w3,w6,w0,w1],[w63,w3,w2,w6,w0,w1],[w63,w3,w2,w0,w1,w22],[w63,w3,w2,w0,w1,w45],[w63,w3,w6,w0,w1],[w63,w3,w6,w0,w1,w9],[w63,w3,w6,w0,w1,w45],[w34,w29,w5,w2,w0,w1],[w34,w29,w4,w2,w0,w1],[w34,w29,w2,w0,w1],[w34,w16,w5,w2,w0,w1],[w34,w16,w4,w2,w0,w1],[w34,w16,w2,w0,w1],[w34,w3,w375,w2,w0,w1],[w34,w3,w19,w2,w1,w7],[w34,w3,w33,w2,w0,w1],[w34,w3,w2,w263,w0,w1],[w34,w3,w2,w6,w0,w1],[w34,w3,w2,w0,w1,w22],[w34,w3,w2,w0,w207,w7],[w34,w3,w6,w0,w1],[w34,w3,w6,w0,w1,w7],[w103,w3,w5,w2,w0,w1],[w103,w3,w4,w2,w0,w1],[w103,w3,w2,w0,w1],[w103,w3,w2,w0,w1,w9],[w148,w29,w4,w2,w0,w1],[w148,w16,w4,w2,w0,w1],[w232,w5,w51,w2,w0,w1],[w232,w51,w2,w0,w1],[w149,w5,w43,w2,w0,w1],[w149,w43,w2,w0,w1],[w331,w3,w4,w2,w0,w1],[w150,w5,w2,w49,w0,w1],[w150,w4,w2,w49,w0,w1],[w150,w2,w49,w0,w1],[w35,w5,w55,w6,w0,w1],[w35,w5,w2,w0,w1,w45],[w35,w5,w52,w6,w0,w1],[w35,w5,w6,w0,w8,w1],[w35,w5,w6,w0,w1,w9],[w35,w5,w6,w0,w1,w45],[w35,w5,w6,w0,w1,w7],[w35,w4,w55,w6,w0,w1],[w35,w4,w52,w6,w0,w1],[w35,w4,w6,w0,w1,w7],[w35,w2,w6,w0,w1,w22],[w35,w6,w0,w1,w22],[w59,w5,w6,w0,w8,w1],[w59,w4,w2,w0,w169,w1],[w59,w51,w2,w0,w1],[w336,w3,w4,w2,w0,w1],[w186,w42,w4,w2,w0,w1],[w186,w3,w4,w2,w0,w9],[w337,w3,w4,w2,w0,w36],[w84,w5,w2,w0,w1,w45],[w84,w2,w6,w0,w1,w22],[w84,w6,w0,w1,w22],[w151,w5,w2,w0,w1,w45],[w151,w5,w6,w0,w1,w45],[w29,w5,w19,w2,w1,w7],[w29,w5,w6,w0,w1,w7],[w29,w26,w33,w2,w0,w1],[w29,w4,w2,w138,w0,w1],[w29,w4,w2,w198,w0,w1],[w29,w4,w6,w0,w1,w7],[w29,w43,w2,w0,w1],[w339,w3,w4,w2,w0,w1],[w237,w16,w4,w2,w0],[w340,w3,w4,w2,w0,w9],[w188,w18,w4,w2,w0,w1],[w188,w3,w40,w2,w0,w1],[w105,w3,w5,w2,w0,w1],[w105,w3,w26,w2,w0,w1],[w239,w3,w4,w2,w0,w1],[w133,w18,w4,w0,w8,w1],[w81,w18,w4,w2,w8,w1],[w81,w21,w4,w2,w0,w9],[w81,w21,w4,w2,w8,w1],[w81,w3,w4,w2,w50,w1],[w81,w4,w2,w56,w1],[w347,w3,w4,w2,w0,w1],[w189,w18,w4,w2,w0,w1],[w240,w21,w4,w2,w0,w7],[w42,w21,w4,w2,w0,w31],[w42,w4,w2,w57,w8,w1],[w89,w3,w51,w2,w0,w1],[w89,w5,w51,w2,w0,w1],[w89,w51,w2,w0,w1],[w106,w5,w43,w2,w0,w1],[w106,w43,w2,w0,w1],[w106,w43,w2,w0,w1,w7],[w351,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 161) (nx := s16_x_4) (decHints s16_P 823 [0x2f3f0e20e675b0e2,0xe200e2029b013f3e,0xf22553db0df33000,0x31e030c34f222b34,0x32f305fb0303fb56,0xb12c11b11b102032,0x15c1b111f01b12c1,0xf0b01b1027f1ca1b,0xdf203c50dfd0f44,0xf36f31fc1f31f6ae,0xf16f0e05c5c1e026,0xc1bf5d2b0e11b006,0x570df5d0c1b1b110,0x106f100f2b1570df,0xdfac2b2e1b60df1b,0xb1bacac1b151f211,0x16f1b30f12b530f2,0xf13f026f7d5cfd15,0xf33d0f81f6c31f71,0xb4fc1f1b1331b138,0xf6c9b81f0036f2c3,0x6c003300f2fe4f87,0x51306c3230fb5c3,0xc48f0034e0fb43,0xfd0f627f2056f003,0xc46f5af6c66f6cd0,0x81f11bab3e080f6,0x39b0570df221df30,0xe00cec0df336c30,0x3b4f1b19b33001b1,0x44f031f301b113f,0x1a61162b0e12b020,0x262b211a12630f21,0x11a1621630f211a1,0x1a62b211a2db6db2,0xb2b0012b6880df00,0x2b02011b001a2b12,0xbf2f2b650f1ca38f,0x2b87f1d2b2b222b2,0x67c21221a221ae4f,0xfd02a4e2a2630f22,0x60b221e60b0bdba6,0x60e20b660b1e20b6,0xf76f1b1ba6000b,0x68f11226a225d00f,0xa7af2e2ac30f30f,0xf033e0113076f68f,0xf0e030058f86f3bb,0x118af0a70df0a70d,0x2c2c96f42f3ab1e0,0x65f88f98f065fa8f,0xb223d606fa6f5b1b,0xb1226a6b8f223d60,0xb60b22db616fcafd,0xe2b6fa6a26baf22d,0x95fa9c0232b0b6f0,0xfbaf1e0a9c0b7f60,0xaaf4e0e1f31100b8,0xf95f05c5c011f54f,0xe0a6fcaf1e0c7fda,0x8fc1f002c1feaf0,0xa1b1b0c2b122a600,0x1aa1b1b2b2b1ea2b,0xa5b1ba3d3d46ffaf,0x8aa3d2d1b1b1ea1c,0xc1b51b11b0cc8f14,0x2d0cc8f0c0c1c0e0,0xf78f1c164f5b5b0c,0x58face8fbc0df164,0x21df1b96fa9f196f,0x9f1b12b12b54f5db,0xc2d0c721df2b15db,0xe8fcbfc4f2e1b110,0xe12b0e5d0c64f21f,0xe22b2b6a2ba276f0,0xd0df621df6952b92,0x11b311df1b0c0c1c,0xe3d0c3bf63f2bf1e,0x6f3d188f18af0e11,0x26a1caa1f1b3d12a,0xf2e20e60b0e23d62,0x23fa1f1a1f30f145,0x11ac100b1fdd9f2c,0xa1f11a1f77c9f7ac,0xf0e5bdba1f112202,0x2b1b1a023011b70d,0xf6bfd6f2baa1148f,0xb2bac112b0e12b5b,0xaadb1dbdb5af74f1,0xdb1c11c5f84fdb1c,0x2db1401df0e]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2:=[[w352,w3,w4,w2,w0,w1],[w23,w4,w2,w0,w96],[w68,w3,w4,w2,w0,w36],[w68,w5,w19,w2,w0,w1],[w68,w4,w2,w0,w36],[w355,w3,w4,w2,w0,w1],[w117,w5,w2,w49,w0,w1],[w117,w4,w2,w49,w0,w1],[w117,w2,w49,w0,w1],[w25,w5,w55,w6,w0,w1],[w25,w5,w2,w0,w8,w1],[w25,w5,w2,w0,w1,w9],[w25,w5,w2,w0,w1,w45],[w25,w5,w2,w0,w1,w7],[w25,w5,w52,w6,w0,w1],[w25,w5,w6,w0,w8,w1],[w25,w5,w6,w0,w1,w9],[w25,w5,w6,w0,w1,w45],[w25,w5,w6,w0,w1,w7],[w25,w4,w55,w6,w0,w1],[w25,w4,w52,w6,w0,w1],[w25,w4,w6,w0,w1,w7],[w25,w2,w6,w0,w1,w22],[w25,w6,w0,w1,w22],[w357,w26,w2,w0,w1,w7],[w18,w5,w19,w2,w8,w1],[w18,w5,w2,w0,w1,w9],[w18,w5,w6,w0,w8,w1],[w18,w4,w19,w0,w1,w9],[w18,w4,w122,w0,w8,w1],[w18,w4,w2,w0,w127,w1],[w18,w4,w2,w0,w169,w1],[w18,w4,w2,w0,w170,w1],[w18,w4,w2,w0,w1,w36],[w18,w4,w2,w0,w1,w73],[w18,w51,w2,w0,w1],[w21,w3,w5,w19,w2,w7],[w21,w3,w5,w2,w0,w36],[w21,w3,w5,w2,w0,w73],[w21,w3,w4,w2,w47,w31],[w21,w4,w2,w0,w96],[w362,w3,w4,w2,w0,w9],[w363,w4,w2,w0,w96],[w39,w5,w99,w2,w0,w1],[w39,w5,w2,w0,w8,w1],[w39,w5,w2,w0,w1,w9],[w39,w5,w2,w0,w1,w45],[w39,w5,w2,w0,w1,w7],[w39,w4,w2,w0,w8,w1],[w39,w2,w6,w0,w1],[w39,w2,w6,w0,w1,w22],[w39,w6,w0,w1],[w39,w6,w0,w1,w22],[w69,w3,w4,w2,w0,w36],[w154,w5,w2,w0,w1,w9],[w154,w5,w2,w0,w1,w45],[w154,w5,w6,w0,w1,w45],[w16,w5,w19,w2,w1,w7],[w16,w5,w33,w2,w0,w1],[w16,w5,w2,w0,w1,w9],[w16,w5,w6,w0,w1,w7],[w16,w26,w33,w2,w0,w1],[w16,w4,w2,w138,w0,w1],[w16,w4,w2,w198,w0,w1],[w16,w4,w2,w0,w53],[w16,w4,w2,w0,w208],[w16,w4,w6,w0,w1,w7],[w16,w43,w2,w0,w1],[w85,w5,w2,w0,w1,w9],[w85,w4,w2,w47,w0,w1],[w3,w136,w5,w2,w0,w1],[w3,w136,w4,w2,w0,w9],[w3,w377,w43,w2,w0,w1],[w3,w5,w194,w2,w0,w1],[w3,w5,w51,w2,w1,w7],[w3,w5,w195,w2,w0,w1],[w3,w5,w258,w0,w1,w9],[w3,w5,w91,w0,w1,w45],[w3,w5,w121,w2,w0,w1],[w3,w5,w19,w2,w30,w1],[w3,w5,w19,w2,w57,w1],[w3,w5,w19,w2,w1,w31],[w3,w5,w159,w6,w0,w1],[w3,w5,w197,w2,w57,w1],[w3,w5,w99,w0,w1,w9],[w3,w5,w99,w0,w1,w45],[w3,w5,w33,w6,w0,w1],[w3,w5,w33,w0,w1,w9],[w3,w5,w2,w263,w0,w1],[w3,w5,w2,w200,w0,w1],[w3,w5,w2,w140,w0,w1],[w3,w5,w2,w52,w0,w45],[w3,w5,w2,w202,w0,w1],[w3,w5,w2,w6,w30,w1],[w3,w5,w2,w123,w0,w1],[w3,w5,w2,w47,w1,w31],[w3,w5,w2,w0,w204,w1],[w3,w5,w2,w0,w125,w1],[w3,w5,w2,w0,w127,w1],[w3,w5,w2,w0,w1,w271],[w3,w5,w2,w0,w1,w208],[w3,w5,w2,w0,w1,w449],[w3,w5,w2,w0,w1,w273],[w3,w5,w2,w0,w1,w274],[w3,w5,w2,w0,w53,w22],[w3,w5,w2,w0,w36,w9],[w3,w5,w2,w0,w54,w7],[w3,w5,w60,w6,w0,w1],[w3,w5,w140,w6,w0,w1],[w3,w5,w52,w6,w0,w9],[w3,w5,w52,w6,w0,w45],[w3,w5,w52,w6,w0,w7],[w3,w5,w202,w6,w0,w1],[w3,w5,w6,w123,w0,w1],[w3,w5,w6,w0,w50,w1],[w3,w5,w6,w0,w30,w1],[w3,w5,w6,w0,w72,w1],[w3,w5,w6,w0,w1,w53],[w3,w5,w6,w0,w1,w31],[w3,w5,w6,w30,w1],[w3,w74,w55,w2,w0,w9],[w3,w74,w2,w60,w0,w1],[w3,w119,w6,w0,w50,w1],[w3,w194,w2,w0,w1],[w3,w380,w2,w0,w1,w9],[w3,w98,w2,w0,w1,w22],[w3,w120,w109,w0,w30,w1],[w3,w82,w2,w60,w0,w1],[w3,w82,w60,w0,w1],[w3,w156,w197,w2,w0,w1],[w3,w157,w6,w0,w72,w1],[w3,w40,w2,w0,w127,w1],[w3,w40,w2,w0,w170,w1],[w3,w40,w2,w30,w1],[w3,w40,w6,w0,w102,w1],[w3,w26,w255,w2,w0,w1],[w3,w26,w33,w2,w0,w1],[w3,w26,w33,w109,w0,w1],[w3,w26,w2,w199,w0,w1],[w3,w137,w33,w2,w0,w1],[w3,w4,w258,w0,w1,w9],[w3,w4,w91,w0,w1,w45],[w3,w4,w121,w2,w0,w1],[w3,w4,w400,w2,w0,w36],[w3,w4,w401,w2,w0,w96],[w3,w4,w33,w109,w0,w1],[w3,w4,w2,w406,w0,w1],[w3,w4,w2,w47,w50,w1],[w3,w4,w2,w47,w56,w1],[w3,w4,w2,w47,w168,w1],[w3,w4,w2,w421,w0,w1],[w3,w4,w79,w0,w50,w1],[w3,w4,w140,w6,w0,w1],[w3,w4,w52,w6,w0,w7],[w3,w4,w202,w6,w0,w1],[w3,w4,w6,w0,w50,w1],[w3,w4,w6,w0,w30,w1],[w3,w4,w6,w0,w72,w1],[w3,w4,w6,w0,w1,w53],[w3,w4,w6,w30,w1],[w3,w4,w109,w0,w30,w1],[w3,w255,w2,w0,w1],[w3,w386,w2,w0,w1],[w3,w51,w2,w0,w1,w22],[w3,w387,w2,w0,w1],[w3,w388,w2,w0,w1],[w3,w390,w2,w0,w1],[w3,w43,w33,w2,w0,w1],[w3,w43,w2,w6,w0,w1],[w3,w43,w2,w123,w0,w1],[w3,w43,w6,w0,w1],[w3,w391,w2,w0,w1],[w3,w195,w2,w0,w1],[w3,w91,w2,w6,w0,w1],[w3,w91,w6,w0,w1],[w3,w99,w6,w0,w1,w22],[w3,w2,w52,w6,w0,w22],[w3,w2,w49,w6,w0,w1],[w3,w2,w419,w0,w1],[w3,w2,w6,w0,w1,w54],[w3,w52,w6,w0,w22],[w3,w49,w6,w0,w1],[w3,w49,w6,w0,w1,w22],[w3,w6,w0,w8,w1,w22],[w3,w6,w0,w1,w54],[w3,w6,w0,w1,w22,w9],[w3,w6,w0,w1,w22,w45],[w3,w6,w0,w1,w22,w7],[w366,w4,w2,w0,w1],[w4,w2,w0,w430,w7],[w4,w2,w0,w205,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 161) (nx := s16_x_4) (decHints s16_P 621 [0xf0e7c9fac75b0e70,0x5b5c5b5c5c5b101d,0xc0df39f1b12b94f6,0x1c0c0c1c1c17151e,0xc0e1c1c0f139f11c,0xf12dac30f5b117f9,0x86f5d69f117f9c4b,0xdf142f09f142fac,0x9f112b12baaf5cef,0x11b11c51f12b15c1,0x17f75f69fbf0df3e,0xf0df0e12b0eac51f,0xb522168f1b34f2ba,0xdf7001e22b2ba2a2,0xbdbdb5b0b77db480,0xb77db480df70b0b5,0x11c0b0b5bdbdb5b0,0xf7afd1f7f0df103f,0xf19ca4f5b52f0c99,0xe10c2e17c1fd460d,0x99f6ddbc2fd1fdb1,0xf52f03fdbdb6da7f,0x7e1f8f2e11c24fb1,0xf52f6ddbc2fd1fdb,0xdf16ddba4fdb6d73,0x9f83f79f1b2e16f0,0xa4f0edb6db1f52f8,0xb6f98f1b1b116ddb,0x1baa22db2cafdb1b,0x2db622a6a1cfd1db,0xb656fa003e1f22b2,0xaf0e06af2b1b12b2,0x31c32f71f2013f09,0x32023e5f9b18f62,0xf681fa1c031b1a5f,0xbbf204f0d0f1b1a2,0xe037f8bf2b1b1002,0x1c003ae0dfb4f2c0,0xa8fa8f3349f6044f,0x1e6f331b1daf0b5f,0x2b2b309b44fd0f1b,0xeaf1b102b37f31b1,0xc87f9bd8f59f6d6d,0xf93f0e9b2b2b81f6,0xa6009bf003e1f3f5,0x2b8a61b231b12233,0x5b5b71e022b02b22,0x301b10307bf20510,0xd03301b1302b9b30,0x2b9b8887f9b882b6,0x1df00a60e0889b2b,0x3e0a2b00a2b20a61,0xfa3f623a1c100a2b,0xf1174f1a3f0a1c84,0x39b80f9b0bff6ffa,0xa6a2b00b2f9b3e0,0x11002b600a6a2b1e,0xb9b0e07d9bc6f07f,0xc12d03fb3f9b0e02,0x32d110c0e130c1,0xbf79fe8f69f11033,0x139f1fc9b003c9b2,0xb1e03364f17fc8f1,0xf09b3bf89f1b19b9,0x85f9bd1f1b139bc3,0x12c2c1bf211df39b,0x2fb4f00d3f221df1,0xb152f30699f3300d,0x21e01b1a4f33c9b1,0xb2e15b1e763d1e62,0xb723fdbd9f115b15,0x75b7d]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 703 = s16_d_5.length := by decide +kernel
def s16_d_6_0:=[[w110,w12,w3,w4,w2,w0,w1],[w110,w14,w3,w4,w2,w0,w1],[w110,w10,w3,w2,w0,w1],[w110,w46,w3,w2,w0,w1],[w172,w14,w3,w4,w2,w0,w1],[w172,w3,w4,w33,w2,w0,w1],[w92,w14,w3,w4,w2,w0,w1],[w92,w14,w3,w4,w0,w1],[w92,w16,w4,w2,w0,w1],[w92,w3,w5,w2,w0,w1],[w92,w3,w26,w4,w2,w0,w1],[w92,w3,w26,w2,w0,w1],[w111,w20,w3,w4,w2,w0,w1],[w111,w10,w3,w2,w0,w1],[w111,w3,w5,w2,w0,w1,w9],[w111,w3,w4,w2,w47,w0,w1],[w211,w20,w3,w4,w2,w0,w1],[w87,w20,w3,w4,w2,w0,w1],[w87,w20,w3,w4,w2,w1],[w87,w23,w3,w4,w2,w0,w1],[w87,w21,w3,w4,w2,w0,w9],[w87,w69,w3,w4,w2,w0,w1],[w87,w3,w5,w2,w0,w1,w9],[w76,w13,w3,w5,w0,w1],[w76,w3,w5,w2,w0,w1],[w76,w3,w5,w2,w0,w1,w22],[w276,w12,w3,w4,w2,w0,w1],[w173,w16,w4,w2,w0,w7],[w142,w18,w4,w2,w0,w8,w1],[w142,w3,w4,w2,w0,w8,w1],[w11,w17,w10,w3,w2,w0,w1],[w11,w17,w3,w5,w2,w0,w1],[w11,w27,w10,w3,w2,w0,w1],[w11,w27,w3,w5,w2,w0,w1],[w11,w32,w12,w4,w2,w0,w1],[w11,w32,w10,w2,w0,w1],[w11,w32,w4,w2,w0,w9],[w11,w32,w4,w2,w0,w7],[w11,w15,w12,w3,w4,w0,w1],[w11,w15,w10,w3,w2,w0,w1],[w11,w15,w3,w5,w2,w0,w1],[w11,w28,w12,w3,w4,w2,w0],[w11,w28,w10,w3,w2,w0],[w11,w28,w3,w5,w2,w0],[w11,w28,w3,w4,w19,w2,w0],[w11,w20,w3,w4,w2,w0],[w11,w20,w3,w4,w2,w0,w1],[w11,w20,w3,w4,w2,w0,w9],[w11,w12,w41,w3,w4,w2,w0],[w11,w12,w10,w3,w2,w0,w1],[w11,w12,w23,w4,w2,w0,w1],[w11,w12,w97,w4,w2,w0,w1],[w11,w12,w3,w5,w2,w0,w1],[w11,w12,w3,w4,w2,w162,w0],[w11,w12,w3,w4,w2,w0,w36],[w11,w12,w3,w4,w2,w0,w9],[w11,w12,w3,w4,w2,w0,w7],[w11,w12,w3,w4,w0,w8,w1],[w11,w41,w10,w3,w2,w0],[w11,w41,w3,w5,w2,w0],[w11,w41,w3,w4,w2,w0,w8],[w11,w14,w3,w4,w2,w0],[w11,w14,w3,w4,w2,w0,w1],[w11,w14,w3,w4,w2,w0,w7],[w11,w10,w23,w2,w0,w1],[w11,w10,w3,w19,w2,w0,w1],[w11,w10,w3,w2,w0,w8,w1],[w11,w10,w3,w2,w0,w1,w9],[w11,w10,w3,w2,w0,w1,w7],[w11,w10,w3,w2,w0,w9],[w11,w10,w3,w2,w0,w7],[w11,w62,w3,w2,w0,w8,w1],[w11,w46,w3,w2,w0,w7],[w11,w23,w4,w2,w0,w8,w1],[w11,w23,w4,w2,w0,w9],[w11,w23,w4,w2,w0,w7],[w11,w18,w4,w2,w0,w8,w1],[w11,w69,w4,w2,w0,w9],[w11,w16,w4,w2,w0,w7],[w11,w3,w5,w19,w2,w0,w1],[w11,w3,w5,w2,w0,w8,w1],[w11,w3,w5,w2,w0,w1,w9],[w11,w3,w5,w2,w0,w1,w7],[w11,w3,w5,w2,w0,w9],[w11,w3,w5,w2,w0,w7],[w11,w3,w40,w2,w0,w8,w1],[w11,w3,w26,w2,w0,w7],[w11,w3,w4,w19,w2,w0,w7],[w11,w3,w4,w19,w0,w8,w1],[w11,w3,w4,w33,w2,w0,w7],[w11,w3,w4,w2,w80,w0,w1],[w11,w3,w4,w2,w60,w0],[w11,w3,w4,w2,w101,w0,w1],[w11,w3,w4,w2,w47,w0,w1],[w11,w3,w4,w2,w47,w0,w9],[w11,w3,w4,w2,w0,w50,w1],[w11,w3,w4,w2,w0,w30],[w11,w3,w4,w2,w0,w8,w9],[w11,w3,w4,w2,w0,w53],[w11,w3,w4,w2,w0,w36],[w11,w3,w4,w2,w0,w73],[w11,w3,w4,w2,w0,w31],[w11,w4,w86,w2,w0,w1],[w11,w4,w2,w0,w56,w1],[w64,w20,w3,w4,w2,w0,w1],[w64,w14,w3,w4,w2,w0,w1],[w64,w14,w3,w4,w2,w0,w7],[w64,w59,w4,w2,w0,w8,w1],[w64,w29,w4,w2,w0,w7],[w64,w18,w4,w2,w0,w8,w1],[w64,w16,w4,w2,w0,w7],[w64,w3,w4,w33,w2,w0,w7],[w64,w3,w4,w2,w0,w50,w1],[w17,w27,w10,w3,w2,w0,w1],[w17,w27,w3,w5,w2,w0,w1],[w17,w32,w10,w3,w2,w0,w1],[w17,w32,w3,w5,w2,w0,w1],[w17,w20,w3,w4,w2,w0,w1],[w17,w20,w3,w4,w2,w0,w9],[w17,w12,w3,w5,w2,w0,w1],[w17,w12,w3,w4,w0,w8,w1],[w17,w41,w3,w5,w2,w0],[w17,w14,w3,w4,w2,w0,w1],[w17,w14,w3,w4,w0,w1],[w17,w61,w3,w5,w2,w0,w1],[w17,w13,w3,w5,w0,w1],[w17,w10,w38,w3,w2,w0,w1],[w17,w10,w3,w2,w0,w1,w7],[w17,w81,w3,w4,w2,w0,w1],[w17,w38,w3,w5,w2,w0,w1],[w17,w18,w4,w2,w0,w8,w1],[w17,w18,w4,w2,w0,w1],[w17,w16,w4,w2,w0,w1],[w17,w3,w5,w98,w2,w0,w1],[w17,w3,w5,w2,w6,w0,w1],[w17,w3,w5,w2,w101,w0,w1],[w17,w3,w5,w2,w0,w50,w1],[w17,w3,w5,w2,w0,w8,w1],[w17,w3,w5,w2,w0,w1],[w17,w3,w5,w2,w0,w1,w22],[w17,w3,w5,w2,w0,w1,w9],[w17,w3,w5,w2,w0,w1,w7],[w17,w3,w5,w2,w0,w9],[w17,w3,w5,w6,w0,w1],[w17,w3,w119,w2,w0,w50,w1],[w17,w3,w119,w2,w0,w1],[w17,w3,w90,w2,w0,w1],[w17,w3,w40,w2,w0,w8,w1],[w17,w3,w40,w2,w0,w1],[w17,w3,w26,w2,w0,w1],[w17,w3,w4,w2,w80,w0,w1],[w17,w3,w4,w2,w164,w0,w1],[w17,w3,w4,w2,w47,w0,w1],[w17,w3,w4,w2,w47,w0,w9],[w17,w3,w4,w2,w0,w165,w1],[w17,w3,w4,w2,w0,w167,w1],[w17,w3,w4,w79,w0,w1],[w17,w3,w4,w80,w0,w1],[w17,w3,w4,w6,w0,w1],[w175,w3,w4,w2,w0,w1],[w278,w3,w4,w2,w0,w1],[w279,w3,w4,w2,w0,w1],[w176,w3,w4,w2,w0,w1],[w24,w3,w5,w2,w6,w0,w1],[w24,w3,w5,w2,w0,w1],[w24,w3,w5,w6,w0,w1],[w24,w3,w4,w2,w6,w0,w1],[w24,w3,w4,w2,w0,w1],[w24,w3,w4,w6,w0,w1],[w27,w15,w3,w5,w2,w1],[w27,w20,w3,w4,w2,w1],[w27,w48,w10,w3,w2,w0,w1],[w27,w48,w3,w5,w2,w0,w1],[w27,w48,w3,w4,w2,w0,w7],[w27,w14,w3,w4,w2,w0,w1],[w27,w14,w3,w4,w2,w0,w7],[w27,w10,w23,w3,w2,w0,w1],[w27,w10,w3,w2,w0,w1,w9],[w27,w332,w3,w4,w2,w0,w1],[w27,w29,w4,w2,w0,w7],[w27,w23,w3,w5,w2,w0,w1],[w27,w23,w3,w4,w2,w0,w7],[w27,w134,w4,w2,w0,w1],[w27,w18,w4,w2,w0,w1],[w27,w16,w4,w2,w0,w1],[w27,w16,w4,w2,w0,w7],[w27,w3,w5,w2,w0,w1,w9],[w27,w3,w4,w86,w2,w0,w1],[w27,w3,w4,w33,w2,w0,w1],[w27,w3,w4,w33,w2,w0,w7],[w27,w3,w4,w2,w75,w0,w1],[w27,w3,w4,w2,w264,w0,w1],[w27,w3,w4,w2,w50,w1],[w27,w3,w4,w2,w56,w1],[w280,w3,w4,w2,w0,w1],[w281,w3,w4,w2,w0,w1],[w37,w143,w3,w4,w2,w0],[w37,w28,w3,w4,w2,w0],[w37,w48,w3,w4,w2,w0,w1],[w37,w58,w3,w4,w2,w0,w1],[w37,w12,w3,w4,w2,w0,w1],[w37,w41,w3,w4,w2,w0],[w37,w10,w3,w2,w0,w1],[w37,w62,w3,w2,w0,w1],[w37,w59,w4,w2,w0,w1],[w37,w42,w3,w4,w2,w0,w1],[w37,w23,w3,w4,w2,w0,w1],[w37,w38,w3,w4,w2,w0,w1],[w37,w18,w3,w4,w2,w0,w1],[w37,w18,w4,w2,w0,w1],[w37,w3,w70,w4,w2,w0,w1],[w37,w3,w5,w4,w2,w0,w1],[w37,w3,w5,w2,w0,w1],[w37,w3,w40,w4,w2,w0,w1],[w37,w3,w40,w2,w0,w1],[w37,w3,w4,w19,w2,w0,w1],[w37,w3,w4,w19,w2,w8,w1],[w37,w3,w4,w2,w0,w1],[w37,w3,w4,w2,w0,w9],[w37,w3,w4,w2,w0,w7],[w37,w3,w4,w2,w0,w31],[w129,w10,w3,w2,w0,w1],[w129,w62,w3,w2,w0,w1],[w213,w3,w4,w2,w0,w8,w1],[w143,w62,w3,w2,w0,w1],[w143,w3,w40,w2,w0,w1],[w216,w15,w4,w2,w0,w1],[w32,w14,w3,w4,w2,w0,w1],[w32,w10,w3,w86,w2,w0,w1],[w32,w10,w3,w2,w75,w0,w1],[w32,w10,w3,w2,w0,w1,w9],[w32,w3,w5,w2,w0,w1,w9],[w32,w3,w4,w19,w2,w1,w7],[w32,w3,w4,w2,w0,w1,w36],[w32,w3,w4,w2,w0,w1,w73],[w286,w4,w2,w0,w1],[w77,w15,w4,w2,w0,w1],[w77,w10,w3,w2,w0,w1],[w77,w10,w2,w0,w1],[w77,w3,w4,w2,w0,w8,w1],[w77,w3,w4,w2,w0,w7],[w77,w5,w2,w0,w1],[w77,w4,w2,w0,w8,w1],[w77,w4,w2,w0,w7],[w177,w3,w4,w2,w0,w1],[w65,w14,w3,w4,w2,w0,w1],[w65,w3,w4,w2,w60,w0,w1],[w65,w3,w4,w2,w30,w1],[w15,w28,w12,w3,w4,w2,w1],[w15,w12,w3,w5,w2,w1],[w15,w12,w3,w4,w2,w162,w1],[w15,w12,w3,w4,w2,w1,w36],[w15,w12,w3,w4,w2,w1,w7],[w15,w12,w3,w4,w0,w1,w9],[w15,w12,w3,w4,w8,w1],[w15,w14,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 703) (nx := s16_x_5) (decHints s16_P 3461 [0xf2bd4f503db271df,0x2612df280df2da1d,0x11a60e2322b23af1,0x21b280df26280df2,0xb0e2322b2722dfa,0x1df9d3220b660b22,0xf2b813dffb557f1a,0x1df2b0a1df9d0b1d,0x4e21b1df681df2ca,0xc7c22c43dfa0e20b,0x2df0b0e2fb211227,0xdf211221b1b1e20d,0xf60e232b03df9d2,0x22026b02b11b233c,0xdf713df211221b1b,0x220b0e2813df2133,0x12be41df10f451df,0xe10011712df2b10,0x2b0e12b9c102202b,0xc2dabc03df2b12b,0x51df6ba06b70f11b,0x2b51f02b651df031,0xb0e8751dff31df8,0xb2df81592dfb1f2b,0xf2df65c2df81a669,0x331b1b313351f029,0xbe1df02f1df3c311,0x6c0e321f3c3ab303,0x33c311331b1b3133,0xe321f33cab302203,0xfababd03df11b6c2,0xe77ba7f363f0c65,0xb776a7cc0b7a7db,0x5f0bfd0bdb0b0baa,0xa73f125f0b2df777,0xb170b83f125f17b7,0x11b1f0f15b3bd315,0x60602602c11b32d3,0x3f506a16060260a1,0x1101270df10e0179,0x1cd120f270df1610,0xa2f6270df1160e16,0x71e50e751e7990e6,0xba2f2cbc0df48f0e,0x70e090e0966775b5,0x96746f0e70075007,0xdf270df65b1e6975,0xbd2d2f77d7f66770,0x12d2cb08f61e5f21,0xf04fa4b38f36f612,0x669cbda9c7a560d,0x1b61b6f5f370dfa0,0x6a9ca80f9c1ea31f,0xa1b61b61e066a1c6,0x1c1c1eae2fc1f80f,0x7a26fcda0e80f66a,0xa5b5ba55650e6a7b,0xea66ab2f0b0b99a,0x65915b51217b2a3f,0xbab3f2c43f57a0b,0xbd0d3f575971f77b,0xcba5f15b0561df01,0x7eb0dfdc881d60df,0x12d0734f50e0c3f,0xf0b77b004bf2f11b,0x7b934ff4f0e0560d,0xa3f5c3f90b75447,0x1560dfc60df26f7a,0x60df33669cbdcb9c,0xfcbcb1b5b1bcbcba,0xcd9c4b7d9cbdaaf0,0xe1b4b33664b0c66,0x16fa4b2c4b4b7d4b,0xe7d662d1c1c7d4ba,0xf7d5790ba57b7cb0,0xf0e59debeb55a60d,0xdf3f990b0b5b5b22,0x50aa85fe7fd7f9d9,0xf7a9d0beb0b91581,0xb0e1cd0be3fc2f95,0xcd5b1ac0e12b0e1c,0x1c5f615b19ccd0e1,0x1bd09c14f9ccd62e,0xbd22102cbb5f15b0,0x11b132baa5b1636f,0x4b022002cb5b1cb3,0xcbcb43f43fa5b166,0xf0f335b1b33bdbd3,0xdcd43f43f2c2c43f,0xf1b1bf7fa2ff0fc,0x6615f15faacbcbf,0xc15fa005b1b00bda,0xa66a14fc1fa15fa5,0x2283faa85faa1b1b,0x15faa5b24f1222df,0xb00b00b0b060b0b,0x66ad5f0b5caa5b1e,0xbcd0ba0b0b18f0ba,0x1ad7b180bae3f0b0,0x55af2e5799728fcd,0x5b5bcd2c52c7b7b5,0xc799b2f28f75c3f5,0x67a75cc557ac2e75,0xf0e5cdb0df2e756f,0x3f28fd5f5b5b5c14,0x4f150b2df221277f,0xec0df557577997a2,0xb772c0bf7f2c0e57,0x7a0e7db77997b3f0,0xbaa0b799a7cc0b0e,0x795f0b18f0b5c0b0,0x2f4b06f11b012d07,0x2daae5f1b12d2213,0x24b1b14b1b11b12d,0x4bacb1b10e602200,0x70f1b1b332c2c34b,0x2c2c70f70f0e2c1b,0x2cf0f0e2c70f1b1b,0x5ca0e066aa4b4b2c,0xaa5c5ca001b1b0e0,0x5ca1b1baa6260df6,0x7faa32ff5fa5ca0e,0x5b1b1413df221aae,0xb000b0b0e060baa,0xb1b0b0b66a5c000b,0xbac2f0b5b0b5caa0,0xfcd32f770df7a000,0x71fcd5a75d2f0204,0x70e90b0b5152810b,0xdf77b57b5577b5e,0x1fe2f5b5b470df47,0xb1501a0a0baa993,0x7553f0b951501a09,0xb15157b2210ba53f,0x67a755770e90b0b5,0xa16fa87f575650e7,0x71f0bd3fa5ba5b1e,0xba43f2c55747b799,0xe544550e24450b90,0xb0b08f38f1e50b60,0xe08800eb0ba0b995,0xf4ff4feb0df00550,0xba5ff2f0b550b93f,0x40050b9971f0b5b0,0x50bfb0e500550e04,0xb1e95b0bb5f06f0e,0xb66a28f50b550b60,0xb5b0b0baa50b550,0x15d2e10ba0b71f5b,0x6995595bb1e1cd15,0xb60e162e1746f0e5,0xe51161c5f62e1517,0x697756f761175af1,0x41df151df206b097,0x2b03080300b003f,0x462df221b5866f6b,0x60b0b11f5b1b35f1,0xb5c5b1e0b3d0e0b,0xf0b5b0b0b0e3d01f,0xda2df80b7b0be70d,0x70d10d1bfa2df221,0x5c7c1e0bdb0e0b1e,0xbdb0b0b0edb7c0b,0xbe70df37766f0b7c,0x6b0204723df0b306,0xcb3606026000b30,0x20c2399f23606026,0x1df2009200f2352f,0xd0f46b8f3243c305,0xe4b330c33b1df4b3,0x2260b846334b4b30,0xf131b158f76f4488,0x1330e03386f0ec1d,0x332f1df3c30131b,0xe33c3ab303be1df0,0x220021a03a03360,0x2df058f300f68f4b,0x282df05b11b0448,0xdf11b03a03c90b33,0x571d0f30f42f5ea2,0xf88ac220e5152b11,0x885d0f530f88f530,0x20b7710b7c117717,0x70b768f9af70bdb2,0xed9b3033c39b0337,0x2330254f330c96f,0x31b130c88f2f2df3,0xc4b3022033033c01,0x3ab00d03df63e33,0x4b3644f3a6f0c98f,0xf3cb0c9af0220026,0x54f04b0e32c34b76,0x33c0311b1b14b1e3,0x3df0eda8f021f3c,0xf86f3cab54f0c0f2,0x63ca6f1e37afcd0d,0x3033c0131b130236,0x7163e33cab302203,0xfb0220770fb3c017,0x13df77fb733fb3c7,0x32b0131b130c42f3,0x881e33c880220330,0x60b00b3c010b1b16,0x4b0b0b330b0b0220,0x23df006b4857eb0b,0xf02900b33c375046,0x390220800b40323d,0x11780df435022002,0xd1d883723df1d300,0x80060b0b2b4433c1,0xe303131b1441e68,0x8803b23df0ed306b,0x333c33c78f8af33c,0x421403301441993c,0x5188aafb6f880220,0x8802204004044015,0x404401441886b6b,0xb3c775b788022040,0x330144170b8870b5,0xaffb788022040040,0xb003c3070b88bafc,0x9f5bf64f1bf2bf69,0x11b1b1c8f4bfc6f1,0x2039b0e03c3033c0,0xc3cdd0e3cab4bf02,0xef0df9b0bf09f9b3,0xc003c11b1b1ae0df,0xf09b9b021f3c55f3,0xf3cab29f0c0f203d,0xd3c64f3cf8f3bfe8,0xb3c3c6bf401df3cd,0xaf101df9bd8f29f9,0xdfaf0df9300330d,0x44015511e83cdd6f,0x88022040b0e00b40,0x1eaf0b0b880bdd3c,0x6b3dd3003c11b1b,0x3c8803b23df09b9b,0xdd3c7f0dfbf0dfdd,0x6f9b889b3cdddd3c,0x662d20060060fafd,0x6228860b1e0660e0,0x9010610601060e06,0x5b1106074f806840,0x1406060630203606,0xb20b60b0b690b465,0x61b110604e2a520,0xb12b6117710217ac,0x7767660e7677688f,0x277588512b611571,0xb611771722766772,0x6677227760b60b10,0x760b0e722770b70b,0x4f2fd2db2e2a1272,0x6051606602066227,0xb046409090b4640,0x608068650805824,0x161700662260b446,0xf7767ac722774433,0x19966250df250d,0x6220220088003301,0x400403301001226,0xdf262270b6622022,0x222b82282e277311,0x5502e28221e07726,0x660b004403003301,0x662b8221e844778,0x220300311b610dd6,0x2262b6dd60edd220,0x2030836a683f3063,0xf6522886dd662202,0x226588562b61b525,0xb6022880e625f226,0x5060b5110b611500,0xb1551155160b1505,0x7588512b61156160,0x80df680df6a22722,0x60b00b6022881e66,0x60b39fdd03300330,0x3003036011b61dd,0x9f6dd94f7bf22022,0x330226e6f649f65,0x11b61dd60bdd0330,0x7f22022030030360,0x22886f6f62b66dd0,0xf6f60b49f4000b60,0x40040330155184f,0xb847722886622022,0xe82be6f040b2440,0xb2000b20e077822,0x20b60b0e285e200,0x12812df2b1e283e2,0x1a6260e22b2b02df,0xdfa21b2b21262b21,0x221226260e282f12,0xdf2b29a69f17b17b,0x22dfa225ba22c22,0x1b1b22a62260e282,0x2282233df2b21122,0xb1222b8a662513df,0xe511559bf1d51517,0xe60e5665cd956960,0xd7f29a1df2b82520,0x22e50df222b5d0c2,0x512df22b270f00f3,0xf27f2df2f0f20a2f,0xf5bcc60df02c1f2d,0x252eb0b06b6b770d,0xbc20b2bc0b0393f5,0xe11e01e10e0100fb,0xb13e01e7ee06b001,0x669063e06b060617,0x15e079f60e062e09,0x15e0611b21e0312b,0x5e061cb11e0bd1bd,0xe061cb11e0bd1bd1,0x17b2213e06cbcb6e,0x71e0a73e06b07b16,0xa0a0e0a7671e0a7a,0xe01e11e01e11e090,0x61613e064b4b601f,0x6006b67e07b67b1,0x77b71e096690061e,0x3df7b7603f71e07b,0x1f079f1e06bce0d4,0x330044090089f66d,0x7571782022042140,0x91f803099f52f755,0xb4b2723080224b22,0xf82322a69292e284,0x3fb1df03403531d,0x2c1df630e0dbf23e,0xfb86c1df04c1df03,0x2c50df8c1df4305,0xcc1df200e23e0202,0x2e1f08a1df2b]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1:=[[w15,w14,w3,w4,w0,w1],[w15,w44,w3,w4,w0,w1],[w15,w61,w3,w5,w2,w0,w1],[w15,w13,w3,w5,w0,w1],[w15,w68,w4,w2,w0,w1],[w15,w18,w4,w2,w0,w1],[w15,w18,w4,w2,w8,w1],[w15,w16,w4,w2,w0,w1],[w15,w3,w5,w4,w2,w1,w7],[w15,w3,w5,w51,w2,w0,w1],[w15,w3,w5,w2,w6,w0,w1],[w15,w3,w5,w2,w0,w1],[w15,w3,w5,w2,w0,w1,w22],[w15,w3,w5,w2,w0,w1,w9],[w15,w3,w5,w2,w8,w1],[w15,w3,w5,w2,w1,w7],[w15,w3,w5,w6,w0,w1],[w15,w3,w193,w2,w0,w1],[w15,w3,w90,w2,w0,w1],[w15,w3,w40,w2,w0,w1],[w15,w3,w40,w2,w8,w1],[w15,w3,w26,w2,w0,w1],[w15,w3,w4,w2,w60,w0,w1],[w15,w3,w4,w2,w83,w7],[w15,w3,w4,w2,w0,w171,w1],[w15,w3,w4,w2,w0,w1,w36],[w15,w3,w4,w2,w0,w1,w209],[w15,w3,w4,w2,w0,w1,w22],[w15,w3,w4,w79,w0,w1],[w15,w3,w4,w75,w0,w1],[w15,w3,w4,w60,w0,w1],[w15,w3,w4,w139,w0,w1],[w15,w3,w4,w6,w0,w1],[w15,w3,w4,w163,w0,w1],[w15,w3,w51,w2,w0,w1],[w287,w3,w4,w2,w0,w1],[w178,w3,w4,w2,w79,w0,w1],[w178,w3,w4,w2,w0,w1],[w288,w3,w4,w2,w0,w1],[w217,w3,w5,w2,w0,w1],[w290,w3,w4,w2,w0,w1],[w291,w3,w4,w2,w0,w1],[w292,w3,w4,w2,w0,w1],[w218,w3,w4,w2,w163,w0,w1],[w218,w3,w4,w2,w0,w1],[w28,w13,w3,w5,w2,w0,w1],[w28,w13,w3,w5,w0,w1],[w28,w13,w3,w4,w2,w0,w1],[w28,w13,w3,w4,w0,w1],[w28,w3,w5,w2,w6,w0,w1],[w28,w3,w5,w6,w0,w1],[w28,w3,w82,w2,w0,w1],[w28,w3,w40,w2,w0,w1],[w28,w3,w4,w19,w2,w8,w1],[w28,w3,w4,w2,w6,w0,w1],[w28,w3,w4,w2,w0,w53],[w28,w3,w4,w6,w0,w1],[w293,w3,w4,w2,w0,w1],[w219,w3,w4,w2,w0,w1],[w219,w3,w4,w2,w0,w1,w272],[w20,w48,w3,w4,w2,w0,w1],[w20,w58,w3,w4,w2,w0,w1],[w20,w12,w3,w4,w2,w0,w1],[w20,w12,w3,w4,w2,w1],[w20,w10,w3,w2,w0,w1],[w20,w10,w3,w2,w0,w1,w9],[w20,w42,w3,w4,w2,w0,w1],[w20,w23,w3,w4,w2,w0,w1],[w20,w21,w3,w4,w2,w0],[w20,w21,w3,w4,w2,w0,w9],[w20,w69,w3,w4,w2,w0,w1],[w20,w3,w70,w4,w2,w0,w1],[w20,w3,w5,w4,w2,w0,w1],[w20,w3,w5,w2,w0,w1],[w20,w3,w5,w2,w0,w1,w9],[w20,w3,w74,w4,w2,w0,w1],[w20,w3,w74,w2,w0,w1],[w20,w3,w74,w2,w0,w1,w9],[w20,w3,w251,w4,w2,w0,w1],[w20,w3,w4,w19,w2,w0,w1],[w20,w3,w4,w55,w2,w0,w9],[w20,w3,w4,w2,w60,w0,w1],[w20,w3,w4,w2,w47,w0,w1],[w20,w3,w4,w2,w0,w1],[w20,w3,w4,w2,w0,w1,w9],[w20,w3,w4,w2,w8,w1],[w20,w3,w4,w2,w1,w7],[w20,w3,w4,w2,w1,w31],[w20,w3,w257,w2,w0,w1],[w20,w3,w257,w2,w0,w1,w9],[w88,w3,w4,w2,w0],[w88,w3,w4,w2,w0,w7],[w93,w3,w5,w2,w6,w0,w1],[w93,w3,w5,w6,w0,w1],[w93,w3,w4,w6,w0,w1],[w297,w12,w3,w4,w2,w0,w1],[w48,w12,w3,w5,w2,w0,w1],[w48,w10,w3,w2,w0,w1,w7],[w48,w46,w3,w2,w0,w1,w7],[w48,w3,w5,w2,w0,w8,w1],[w48,w3,w5,w2,w0,w1,w9],[w48,w3,w5,w2,w0,w1,w7],[w48,w3,w26,w2,w0,w1,w7],[w48,w3,w4,w2,w47,w0,w1],[w48,w3,w4,w2,w0,w1,w36],[w221,w10,w3,w2,w0,w1],[w222,w10,w3,w2,w0,w1],[w58,w29,w4,w2,w0,w1,w7],[w58,w16,w4,w2,w0,w1,w7],[w58,w3,w4,w2,w0,w30,w1],[w58,w3,w4,w60,w0,w1],[w223,w3,w2,w0,w8,w1],[w12,w300,w3,w4,w2,w0,w1],[w12,w225,w3,w4,w2,w0,w1],[w12,w41,w3,w5,w2,w0,w1],[w12,w44,w3,w4,w2,w1],[w12,w10,w21,w3,w2,w0,w1],[w12,w59,w4,w0,w8,w1],[w12,w29,w4,w2,w0,w1,w7],[w12,w23,w3,w5,w2,w0,w1],[w12,w23,w3,w4,w0,w8,w1],[w12,w23,w3,w4,w0,w1,w9],[w12,w68,w3,w4,w2,w0,w1],[w12,w68,w4,w2,w0,w1],[w12,w190,w3,w4,w2,w0,w1],[w12,w18,w3,w4,w2,w0,w1],[w12,w18,w4,w2,w0,w1],[w12,w18,w4,w0,w8,w1],[w12,w21,w3,w5,w2,w0,w1],[w12,w21,w3,w4,w2,w0,w36],[w12,w21,w3,w4,w2,w0,w9],[w12,w21,w3,w4,w2,w0,w7],[w12,w247,w3,w4,w2,w0,w1],[w12,w69,w3,w4,w2,w0,w1],[w12,w16,w3,w4,w2,w0,w1],[w12,w16,w4,w2,w0,w1],[w12,w16,w4,w2,w0,w1,w7],[w12,w3,w370,w4,w2,w0,w1],[w12,w3,w136,w4,w2,w0,w1],[w12,w3,w5,w55,w2,w0,w1],[w12,w3,w5,w2,w0,w1,w9],[w12,w3,w4,w55,w0,w9],[w12,w3,w4,w2,w0,w124,w1],[w12,w3,w4,w2,w0,w50,w1],[w12,w3,w4,w2,w0,w30,w1],[w12,w3,w4,w2,w0,w56,w1],[w12,w3,w4,w2,w0,w57,w1],[w12,w3,w4,w2,w0,w127,w1],[w12,w3,w4,w2,w0,w72,w1],[w12,w3,w4,w2,w0,w1,w128],[w12,w3,w4,w2,w0,w1,w53],[w12,w3,w4,w2,w0,w1,w141],[w12,w3,w4,w2,w0,w1,w448],[w12,w3,w4,w2,w30,w1],[w12,w3,w4,w2,w57,w1],[w224,w3,w4,w2,w0,w1],[w225,w3,w4,w2,w0,w1],[w113,w3,w4,w2,w0,w57,w1],[w113,w3,w4,w2,w0,w1],[w41,w13,w3,w5,w2,w0,w1],[w41,w13,w3,w5,w0,w1],[w41,w13,w3,w4,w0,w1],[w41,w3,w5,w19,w2,w0,w1],[w41,w3,w5,w2,w6,w0,w1],[w41,w3,w5,w6,w0,w1],[w41,w3,w82,w2,w0,w1],[w41,w3,w40,w2,w0,w1],[w41,w3,w4,w2,w0,w36],[w41,w3,w4,w6,w0,w1],[w303,w3,w4,w2,w0,w1],[w67,w3,w5,w2,w0,w1],[w67,w3,w5,w2,w0,w1,w22],[w67,w3,w4,w2,w0,w1],[w67,w3,w4,w2,w0,w1,w22],[w14,w10,w3,w2,w0,w1],[w14,w10,w3,w2,w0,w1,w7],[w14,w46,w3,w2,w0,w1],[w14,w46,w3,w2,w0,w1,w7],[w14,w29,w4,w2,w0,w1],[w14,w29,w4,w2,w0,w1,w7],[w14,w42,w3,w4,w2,w0,w1],[w14,w23,w3,w4,w2,w0,w1],[w14,w242,w3,w4,w2,w0,w1],[w14,w38,w3,w4,w2,w0,w1],[w14,w21,w3,w4,w2,w0],[w14,w21,w3,w4,w2,w0,w7],[w14,w16,w3,w4,w2,w0,w1],[w14,w16,w4,w2,w0,w1],[w14,w16,w4,w2,w0,w1,w7],[w14,w3,w5,w4,w2,w0,w1],[w14,w3,w5,w2,w0,w1],[w14,w3,w5,w2,w0,w1,w7],[w14,w3,w95,w4,w2,w0,w7],[w14,w3,w26,w4,w2,w0,w1],[w14,w3,w26,w2,w0,w1],[w14,w3,w26,w2,w0,w1,w7],[w14,w3,w4,w19,w2,w0,w1],[w14,w3,w4,w33,w2,w0,w1],[w14,w3,w4,w2,w83,w0,w7],[w14,w3,w4,w2,w0,w30,w1],[w14,w3,w4,w2,w0,w1],[w14,w3,w4,w2,w0,w1,w36],[w14,w3,w4,w2,w0,w1,w7],[w14,w3,w4,w0,w8,w1],[w14,w3,w4,w0,w1,w9],[w14,w3,w4,w0,w1,w31],[w78,w3,w4,w2,w0],[w78,w3,w4,w2,w0,w9],[w44,w3,w4,w2,w0,w8,w1],[w44,w3,w4,w2,w0,w1],[w44,w3,w4,w2,w8,w1],[w44,w3,w4,w2,w1],[w44,w3,w4,w0,w8,w1],[w44,w3,w4,w0,w1],[w227,w3,w4,w2,w0,w1],[w227,w3,w4,w2,w0,w1,w9],[w114,w3,w4,w2,w0,w1],[w114,w3,w4,w2,w0,w1,w7],[w311,w3,w26,w2,w0,w1,w7],[w180,w3,w4,w2,w0,w8,w1],[w180,w3,w4,w2,w0,w7],[w61,w3,w5,w2,w0,w8,w1],[w61,w3,w5,w2,w0,w1,w9],[w61,w3,w5,w2,w0,w1,w7],[w61,w3,w4,w2,w0,w8,w1],[w61,w3,w2,w6,w0,w1],[w61,w3,w6,w0,w1],[w116,w3,w26,w2,w0,w1,w7],[w116,w3,w4,w2,w0,w1,w7],[w228,w3,w4,w0,w8,w1],[w315,w13,w3,w5,w0,w1],[w13,w3,w5,w107,w2,w0,w1],[w13,w3,w5,w107,w0,w1],[w13,w3,w5,w55,w0,w1],[w13,w3,w5,w2,w0,w8,w1],[w13,w3,w5,w2,w0,w1,w54],[w13,w3,w5,w2,w0,w1,w9],[w13,w3,w5,w2,w0,w1,w7],[w13,w3,w5,w0,w8,w1],[w13,w3,w5,w0,w1,w54],[w13,w3,w5,w0,w1,w9],[w13,w3,w5,w0,w1,w7],[w13,w3,w4,w107,w0,w1],[w13,w3,w4,w2,w0,w1,w7],[w13,w3,w4,w0,w8,w1],[w13,w3,w4,w0,w1,w54],[w13,w3,w4,w0,w1,w9],[w13,w3,w4,w0,w1,w7],[w13,w3,w2,w6,w0,w1],[w13,w3,w6,w0,w1],[w10,w59,w2,w0,w8,w1],[w10,w29,w2,w0,w1,w7],[w10,w104,w3,w2,w1],[w10,w23,w38,w2,w0,w1],[w10,w23,w3,w2,w0,w1,w7],[w10,w68,w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 703) (nx := s16_x_5) (decHints s16_P 4079 [0x3320b1e2781df2,0x20022abf2a4fa62a,0x262021e06b020525,0x11b121b21e020e06,0x3131b10027ffc1df,0xc3ee1df303af1df0,0x57b1013f1e030036,0x8855115592f2b511,0x2a26885665cd9569,0xe25211220d2b221,0x1e281e2530f52726,0x12a2282258251228,0x1e2fb211227c7c22,0x2fbfd77220d2df0b,0x6b0d9f4b6b2fb1e,0xbfa621df2b0a4f30,0x3ac4f002b020033e,0x4c02121b202023f3,0x20022e062620200,0x2df24b8f2df333df,0x20231dfab9f4b25f,0x2e02b2020f2df2b0,0xf22a620023323f22,0x64b1e260e200ad2d,0x221df0013fc9f22a,0xb1b100abf2e1f0e2,0x9b023f004c0ebf11,0x9f27f09bc0f503df,0x231df3003037fa,0x20121b20c9f0023f,0x9262023e0433df0,0xf020121b2020022e,0x4e07262023e0533d,0x4c020121b202002,0x20024e06262023e,0x262002338222e022,0x23e0633df020121b,0xdf2b0022e0620b20,0x22020e0202bcf03,0x200e22e02279f0a0,0xb2eb0b06b21e02b,0x205b1b1002dbfeb2,0xb0b06bc70df3720b,0x1106b5fb4b20b24,0xbbfcbf30b082e03,0x3322fb2110e2123e,0xdfc50df0e2720022,0x2233a690e2bc2013,0x3e033082e0301100,0x3083e06b030131b1,0xfb21df309b3e23df,0x800331e031e00cb4,0x9082e030110d9f00,0x23e0a2a20e031e09,0xebfa721df6260e,0x3201242620320032,0x420b0e20210e0223,0x28a331df1e0380e2,0xb2025e0402012520,0x551d5111d0200420,0x1e0343328e040301,0x634b27e0131b1003,0x1556511604b633e0,0x12425e040b229e0,0xe02920b2025e0402,0x223320124202022,0x280e29240e20210e,0x402012520281e036,0x20202009242025e0,0x1df3bf1df32502df,0x1df3fbf60cf36cae,0xdf06c11b1b136c8d,0x31df0fbf0e06ccf1,0x2006c2e080f6c6c6,0xc6f1df40342602df,0xd1df46b9e31df046,0x1e0306b0155146c9,0xc6c731df06b0e06c,0x833df006c2e080f6,0xf22e2df9bbf2df9b,0xfbfa1cae2df2ee2d,0x9b11b1b1ae0df60,0xdf9b103df9ba33df,0xfb31df6d1e09bcf2,0xe0fbf080f9b931d,0x2009b0daf9b0e09b,0x3df221e03020125,0xa60e024422013dff,0xdf020121b20024e0,0xa60e0232821e0b33,0x3531df48030024e0,0x9006ba7328238830,0x27760e240e2a2eaf,0x6b06b011b1b11e02,0x1e09b823df8831e0,0xf9ba31dfc31df6b,0xaf9b0e06b0e06b08,0xe090201252009b0f,0x21e0a62e0242821,0x242821e090201252,0x202003021e0a62e0,0xf880302308813125,0xf22b241df003cc1d,0xb2200341df2b81c,0xba3f141df8041df8,0x121b2b42df10f282,0xf10fa023022022b0,0x622b2a62a610f210,0x51025b02b20c42df,0x1315027b2b41df03,0x5041dfb2fa41df27,0x699665b5b660e565,0xdf2e6ab41df66a0e,0x5025262c02f75141,0x3f6941df21060df1,0xe2b22b03022b0b,0xb210fe9f251df023,0xb0c33dfbd2df2121,0xdf2cfa6026022024,0xb62241df2210f641,0x51df210f0351f202,0xf0310f2121b2e9f3,0xdfa602602202903d,0x341df0e2741dfd41,0xb2030230b1f20362,0xf48803df32808032,0x2022903df2b8441d,0x3320125288406b82,0xa60240220280e022,0x2e2820ab30b280e2,0x8222b8a622000e20,0xb6000e202e20b1e2,0x2e20b281e20b6220,0xa2a220b281e20b60,0x6230e2322b2010f2,0x22b210f622a6a10f,0xa6611df72b26bab6,0x1df6431df1e078bf,0x600fe0a7a75e0621,0xf270e021e07603f7,0x5e0a51df2a22b51d,0x51df22c51df206b2,0xfababd33df11b209,0xf6d51df2d1c0de2d,0xc9b119b0e1b9b1c8,0x3df9b0ab9be33dff,0xb9b009b9b703df30,0xbe51dff51df6dfc9,0x9b2b2bd51dffc7d9,0x1881b1b819bd8f1e,0xdf808800886b3801,0xc9b80088f23dfc23,0xb2b9b887d9b882bf,0x17b017b09b0e89b2,0xf22111b00c021b0,0x1922df222b5b11c0,0xc31b10220025b9c,0x1021b11b11b14b0c,0x13df2219c1b10c22,0x525188015031b1a,0x1b102203130e1013,0x33611631330e1361,0x619c11e031323e0,0x2df221b19c00313e,0xc2df2215b1b3d137,0xe4f3020287c1db5f,0x982290e822b87830,0x8470df82f2bc50df,0x82f2b2bc50df838,0x4000e515161337e,0x3044301966941e,0xe50df6b71df2091f,0x505040604cf861df,0x2c1df04c1df042e0,0x6d02df10312df2e0,0x5282882bdb0661df,0x3ddb272df3e26a2a,0xc3f47511b1ab60df,0x2df185110a0041df,0xe8182b1187b1929,0xdf9988492dfeb885,0x10a0eb860e82b861,0x18a1a0185110401a,0x81b2df85822182b1,0xbd0f828282baca87,0x2df065e2a1282882,0xe0f9f65b2df106d,0x141df49697d2df09,0xb1f4f10eb0fd50bc,0xa075c2df8110a00e,0xb11aa1dbeb1aa110,0x70b0b7fbfb221dbd,0xf2fb2fb0edba61df,0x3084188fddb5ec2d,0x71df2f2df0eb10,0x4b0204b9f2df3cf3,0x4880e48241df03cf,0x1dffb0e8433cf445,0xb4cfbc0230443056,0xbfb0230384402302,0x44230661dff9f0ed,0x70b0230547f4480,0xb804600b060b505,0x878505070b700b07,0xdfd3feb98bc8222b,0xfbfb221e1002be61,0xbebdba61dfdbdb99,0x144761dff61dfe,0xf085002202208301,0x30061551222b171d,0xb200220400401e,0xdf471df42eb1e436,0x10e22b771df671,0xf900802202208301,0x11babeb8222b571d,0xab6c30af09e1dfab,0xfcfc0116c0e1b6c1,0x6c1f1dfce1df6c00,0xd0e6c9b0af33006c,0x30116c1e5146c337,0xb1e406c7f1df003,0x2df392df0c3fc554,0x33df11b60fd2df0f,0xc0de2df06ab0ab0d,0xb9b10bf69b0af2d1,0x33dffc9b0119b0e1,0x9b9bab9b0e09b9be,0xb703df303df9b0e0,0x1df6dfc9b9b009b9,0xaffc7d9b971dfa7,0xe519bc6f1e9b2b2b,0x4402204603301161,0x1b1b814464364355,0xdf28088082b01188,0x62b87d6380082513,0x2df292df0e860e83,0x77f13df800880049,0x81b1b81442bb71df,0x1e80e0886b380118,0x88f23dfc23df80e0,0xb887d9b882bfc380,0x55810b0e89b2b2b9,0x402208808901188,0x1b10b8662b87d640,0xab481df064b011b,0x181df24b2281df,0x2b2bfcfc7d7d3006,0xdf304b6044f381df,0x1df581dfd71dff71,0x8808901851a7f48,0x82bfc7d7d4004022,0xce71df081df4600b,0x11b1b102b2b00b8f,0x1f2e2b3003022022,0xf2b2285f6cf2b2b9,0x225cf33fea1df358,0x220229caa2b302b3,0xb2b91f0e2b300b30,0x30b0b22e3f091df2,0x522f81df191df57f,0x25221b5b5b1b579d,0xf7cf1e9d50b0b552,0x91dfd4f50b0b225c,0x15085b022f81df4,0x22f815f3f81a8cf3,0xba791dfa871508a0,0xdeb99665b5b55ebe,0xd791df9d8cfebeb9,0x9d9cf666cf991df9,0x118a16091dfa91df,0xaa195f9cfeba81aa,0x7fb22db2217c7c11,0xf1f75f9cfaa70b0b,0xb0b2266fc91df33f,0xd91df9dfb74f1af0,0xe13df074f22191df,0x2bb81df84b033008,0xfed2df011b1b1a4f,0x4b24a1df0220061d,0x991df300602a1df2,0xb2ba81df5a1dfe7f,0xcfabf2e1f22a1df2,0x1df7cff1f30276fa,0x86b02bc91df0e229,0x1b1981df806b6b00,0x602202206b8c011b,0xba1dfc2fa91df600,0xb0b222b91f881df,0xb491dfd91df813df,0xe20822a1df00e22,0x28951df21af89f0,0x10e22b7a1df4a1df,0x40220220830185,0xb8222b91f71feb4,0x591dfd4f40b28408,0x820082083222b57f,0x840e80b6e2a62200,0x2282bacf0beb0482,0x20b5e20b602880b8,0xdf371df1e41e31e5,0xe41e35b1df17f7b1,0x1e33b1df31e41e51,0xf58850e4844551e4,0x1df8484388334b1d,0xdf00200441df886b,0x4002303eb1df5bb1,0xb90e0404be01551,0x1df4e0550455490b,0xf40e04040031e0fb,0x1df06c1df0648c1d,0x88cb1df851e02253,0x383080c1df80585,0x301e5884f83c1df0,0x5c1df8b1df004403,0x51e403301c1df61f,0x1e01e4303040401e,0xf2522db1df2a0e02,0x2626206b25e09b1d,0x65e0ab1df55261df,0x2f565e0645f7c1df,0x44003301551be05d,0x1e43655024002200,0x48221e015514408,0xc1df025e004feb5e,0x6b0bc1df9c1dfa,0x19c1b11b22160b02,0x72e05b01b11b22,0x2e07b7007b7007b7,0xf1b11b221905b15f,0xc1b11b1dc1df0d1d,0xb221611f021d1df2,0x109c3d1df1b15c01,0x3e1005b06b1b1322,0xb5e11b001b1b0e13,0x7f0d1df0e011b001,0xe06d86f1d1df6d02,0x1b110011001b2e12,0x11b110011001b5e1,0xdf6d027f0d1df00e,0xd03d1df06de8f2d1,0xdf31b18c226b60b6,0xb22490b0881df6d1,0x613e0981df430516,0x1b133994033e0511,0xde1df0ff1dfed313,0xab1e36c39b3fc303,0xfcab0df1df11b33,0xb9bdf1df3309e1df,0x1b6c1b16c36c36ca,0xfc0fc07d6c1b16c1,0xdfce1df6c0fcfc33,0x7e1df33006c6c1f1,0x36c303303039b36c,0xff1df3ed0311b13,0x20fc303de1df01e3,0x43df03033ecf1b10,0xc0ab033102df6333,0xaf2df20fc3fcffcf,0x2df1b1ed2df2236,0xf3ccf313f0ad1df4,0xf10e030e0ecfa81d,0x1bed1df1b11b12a,0xc94fccf6c3033030,0x6c3843dfab102df6,0xb11b12c2c6cfc6c3,0x1dfab0ab0abab331,0x41df0ccf0631df0f,0xd2dffc66abfcf336,0xab0331b11b12c2cc,0xf33641df0ccf0ab0,0xdf0f1df13f00402d,0x11f8e1df3ccf37e1,0xb11b15e1df15c5c0,0xcd1df2e01bfd1df1,0x4006c06c0e0bd1df,0x6c10e51446c46c0e,0xf1df03fc30300e51,0xb06c4f1df4406c7,0x4306b51e13df2249,0xe042e04b81df4dcf,0x1e00e51514e1df10,0x39fdcf6c40333e03,0x5151556c46c2e46c,0x31df9f1df30303ab,0xdf492e4e9f0dcf07,0x30303ab515155c13,0x1df06b44e9f0dcf0,0xf1df4dcf44f1df9f,0xf51516e1df15c5c5,0x6c0e036b7e050e1d,0x3343df4e011006c0,0xf0e00c1e1df311b1,0x11000af3fcf303ec,0xf3003ecf2e01131b,0x1df21f3843df102d,0xdd1df1b11bbcf1df,0xecf001b11b1011b0,0x64f302dfef1df003,0xbfbf0402df0d51df,0xb562df22b20e2ba2,0x22b6ab02df2a2a62,0xfa01f26260e22b0e,0x572df201f601f201,0x25cf2200f3af2a6a,0x1313110fe0261e26,0xe1ac1ac1e39c19c,0x1a112b02df11acac,0x19c5b0e12b161122,0x114f702df221021c,0xf0e12bbd110bd05b,0x10220312b0e1cb92,0x1bd161cd12b1311b,0x61cb]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2:=[[w10,w68,w2,w0,w1],[w10,w97,w3,w2,w0,w1],[w10,w38,w21,w2,w0,w1],[w10,w38,w3,w2,w0,w1,w9],[w10,w190,w3,w2,w0,w1],[w10,w245,w3,w2,w0,w1],[w10,w18,w3,w2,w0,w1],[w10,w18,w2,w0,w8,w1],[w10,w18,w2,w0,w1],[w10,w21,w3,w19,w2,w0,w1],[w10,w21,w3,w2,w0,w9],[w10,w21,w3,w2,w0,w7],[w10,w153,w3,w2,w0,w1],[w10,w248,w3,w2,w0,w1],[w10,w69,w3,w2,w0,w1],[w10,w69,w3,w2,w0,w1,w9],[w10,w16,w3,w2,w0,w1],[w10,w16,w2,w0,w1],[w10,w16,w2,w0,w1,w7],[w10,w3,w33,w2,w0,w1,w7],[w10,w3,w2,w161,w0,w1],[w10,w3,w2,w80,w0,w1],[w10,w3,w2,w75,w0,w1],[w10,w3,w2,w60,w0,w1],[w10,w3,w2,w100,w0,w1],[w10,w3,w2,w201,w0,w1],[w10,w3,w2,w47,w0,w1,w9],[w10,w3,w2,w0,w124,w1],[w10,w3,w2,w0,w50,w1],[w10,w3,w2,w0,w166,w1],[w10,w3,w2,w0,w30,w1],[w10,w3,w2,w0,w56,w1],[w10,w3,w2,w0,w57,w1],[w10,w3,w2,w0,w171,w1],[w10,w3,w2,w0,w72,w1],[w10,w3,w2,w0,w1,w128],[w10,w3,w2,w0,w1,w53],[w10,w3,w2,w0,w1,w206],[w10,w3,w2,w0,w1,w36],[w10,w3,w2,w0,w1,w141],[w10,w3,w2,w0,w1,w210],[w10,w3,w2,w0,w1,w73],[w10,w3,w2,w0,w1,w9,w7],[w10,w3,w2,w0,w1,w31],[w10,w3,w2,w56,w1],[w317,w3,w2,w0,w50,w1],[w321,w3,w2,w0,w30,w1],[w229,w3,w2,w0,w56,w1],[w181,w3,w2,w0,w57,w1],[w230,w3,w2,w0,w72,w1],[w62,w59,w2,w0,w8,w1],[w62,w59,w2,w0,w1],[w62,w18,w3,w2,w0,w1],[w62,w18,w2,w0,w8,w1],[w62,w18,w2,w0,w1],[w62,w3,w2,w0,w102,w1],[w62,w3,w2,w0,w1,w31],[w323,w3,w4,w2,w0,w1],[w46,w29,w2,w0,w1],[w46,w29,w2,w0,w1,w7],[w46,w23,w3,w2,w0,w1,w7],[w46,w21,w3,w2,w0,w7],[w46,w16,w3,w2,w0,w1],[w46,w16,w2,w0,w1],[w46,w16,w2,w0,w1,w7],[w46,w3,w33,w2,w0,w1,w7],[w46,w3,w2,w0,w1,w31],[w231,w3,w2,w0,w1,w31],[w66,w3,w5,w2,w0,w8,w1],[w66,w3,w5,w2,w0,w1],[w66,w3,w2,w0,w8,w1],[w66,w3,w2,w0,w1],[w63,w3,w5,w2,w0,w1],[w63,w3,w5,w2,w0,w1,w9],[w63,w3,w4,w2,w0,w1],[w63,w3,w4,w2,w0,w1,w9],[w34,w3,w5,w2,w0,w1],[w34,w3,w5,w2,w0,w1,w7],[w34,w3,w4,w2,w0,w1,w7],[w34,w3,w2,w0,w1],[w34,w3,w2,w0,w1,w7],[w148,w3,w4,w2,w0,w1],[w148,w3,w4,w2,w0,w1,w7],[w329,w16,w4,w2,w0,w1],[w234,w4,w2,w79,w0,w1],[w330,w4,w2,w80,w0,w1],[w182,w38,w4,w2,w0,w1],[w182,w3,w5,w2,w0,w1],[w183,w3,w5,w2,w0,w1],[w35,w5,w2,w6,w0,w1],[w35,w5,w6,w0,w1],[w35,w4,w2,w6,w0,w1],[w35,w4,w6,w0,w1],[w235,w3,w4,w2,w0,w1,w9],[w185,w3,w5,w2,w1],[w185,w3,w4,w2,w8,w1],[w335,w4,w2,w0,w72,w1],[w59,w5,w4,w2,w0,w8,w1],[w59,w5,w2,w0,w8,w1],[w59,w40,w2,w0,w8,w1],[w59,w40,w2,w0,w1],[w59,w4,w19,w0,w8,w1],[w59,w4,w2,w0,w1,w31],[w186,w3,w4,w2,w0,w1],[w84,w5,w2,w0,w1,w22],[w84,w4,w2,w0,w1,w22],[w29,w70,w4,w2,w0,w1,w7],[w29,w5,w4,w2,w0,w1,w7],[w29,w5,w2,w0,w1,w7],[w29,w95,w4,w2,w0,w7],[w29,w26,w4,w2,w0,w1,w7],[w29,w26,w2,w0,w1],[w29,w26,w2,w0,w1,w7],[w29,w4,w19,w2,w0,w1,w7],[w29,w4,w33,w2,w0,w1,w7],[w29,w4,w2,w83,w0,w7],[w29,w4,w2,w0,w1,w31],[w338,w4,w2,w0,w1,w31],[w237,w3,w4,w2,w0,w7],[w238,w3,w4,w2,w0,w1],[w238,w3,w4,w2,w0,w1,w9],[w104,w3,w4,w2,w0,w56,w1],[w104,w3,w4,w2,w0,w1,w9],[w104,w3,w4,w2,w1,w7],[w188,w3,w4,w2,w0,w8,w1],[w105,w3,w4,w2,w0,w1],[w105,w3,w4,w2,w0,w1,w7],[w133,w3,w4,w2,w0,w1,w7],[w133,w3,w4,w0,w8,w1],[w81,w23,w4,w2,w0,w1],[w81,w21,w4,w2,w0,w1],[w81,w3,w4,w2,w0,w1,w9],[w81,w3,w4,w2,w8,w1],[w189,w3,w4,w2,w0,w8,w1],[w349,w3,w4,w2,w0,w1,w9],[w240,w3,w4,w2,w0,w1,w7],[w350,w18,w4,w2,w0,w8,w1],[w42,w18,w4,w2,w0,w8,w1],[w42,w21,w4,w2,w0,w8,w1],[w42,w21,w4,w2,w0,w9],[w42,w21,w4,w2,w0,w7],[w42,w3,w4,w2,w0,w50,w1],[w42,w3,w4,w2,w0,w1,w53],[w42,w3,w4,w2,w0,w1,w31],[w42,w4,w2,w0,w56,w1],[w42,w4,w2,w0,w57,w1],[w23,w38,w4,w2,w0,w8,w1],[w23,w18,w4,w2,w0,w8,w1],[w23,w3,w5,w2,w0,w8,w1],[w23,w3,w5,w2,w0,w1,w9],[w23,w3,w5,w2,w0,w1,w7],[w23,w3,w40,w2,w0,w8,w1],[w23,w3,w26,w2,w0,w1,w7],[w23,w3,w4,w2,w80,w0,w1],[w23,w3,w4,w2,w47,w0,w1],[w23,w3,w4,w2,w0,w1,w36],[w23,w3,w4,w2,w0,w1,w31],[w23,w4,w2,w161,w0,w1],[w23,w4,w2,w100,w0,w1],[w23,w4,w2,w267,w0,w1],[w152,w4,w2,w79,w0,w1],[w152,w4,w2,w0,w1],[w134,w3,w4,w2,w80,w0,w1],[w134,w4,w2,w80,w0,w1],[w134,w4,w2,w0,w1],[w68,w3,w4,w2,w0,w8,w1],[w68,w5,w2,w0,w1],[w68,w4,w19,w2,w0,w1],[w68,w4,w2,w0,w8,w1],[w356,w3,w4,w2,w0,w1],[w97,w3,w4,w2,w0,w8,w1],[w97,w3,w4,w2,w0,w1,w36],[w25,w5,w2,w6,w0,w1],[w25,w5,w2,w0,w1],[w25,w5,w6,w0,w1],[w25,w4,w2,w6,w0,w1],[w25,w4,w2,w0,w1],[w25,w4,w6,w0,w1],[w38,w21,w4,w2,w0,w9],[w38,w21,w4,w2,w0,w7],[w38,w3,w5,w2,w0,w1,w9],[w38,w3,w4,w2,w0,w1,w53],[w38,w4,w86,w2,w0,w1],[w38,w4,w2,w0,w56,w1],[w38,w4,w2,w0,w57,w1],[w358,w3,w4,w2,w0,w1],[w135,w4,w2,w0,w72,w1],[w135,w4,w2,w0,w1],[w18,w5,w4,w2,w0,w8,w1],[w18,w5,w2,w0,w8,w1],[w18,w5,w2,w0,w1],[w18,w40,w2,w0,w8,w1],[w18,w40,w2,w0,w1],[w18,w4,w19,w2,w0,w8,w1],[w18,w4,w19,w2,w0,w1],[w18,w4,w19,w2,w8,w1],[w18,w4,w19,w0,w8,w1],[w18,w4,w2,w100,w0,w1],[w18,w4,w2,w0,w56,w1],[w18,w4,w2,w0,w8,w1],[w18,w4,w2,w0,w1],[w18,w4,w2,w0,w1,w9],[w18,w4,w2,w0,w1,w7],[w18,w4,w2,w0,w1,w31],[w246,w4,w2,w0,w8,w1],[w361,w4,w2,w0,w8,w1],[w21,w16,w4,w2,w0,w7],[w21,w3,w5,w19,w2,w0,w1],[w21,w3,w5,w2,w0,w9],[w21,w3,w5,w2,w0,w7],[w21,w3,w26,w2,w0,w7],[w21,w3,w4,w19,w2,w0,w7],[w21,w3,w4,w33,w2,w0,w7],[w21,w3,w4,w2,w47,w0,w9],[w21,w3,w4,w2,w0,w8,w9],[w21,w3,w4,w2,w0,w53],[w21,w3,w4,w2,w0,w36],[w21,w3,w4,w2,w0,w73],[w21,w3,w4,w2,w0,w9,w31],[w21,w3,w4,w2,w0,w31],[w153,w3,w4,w2,w0,w7],[w247,w3,w4,w2,w0,w1,w36],[w191,w3,w4,w2,w0,w8,w1],[w191,w3,w4,w2,w0,w7],[w39,w5,w2,w0,w1],[w39,w5,w2,w0,w1,w22],[w39,w4,w2,w0,w1],[w39,w4,w2,w0,w1,w22],[w365,w3,w4,w2,w0,w1,w73],[w69,w3,w5,w2,w0,w1,w9],[w69,w3,w4,w2,w47,w0,w1],[w69,w3,w4,w2,w0,w8,w1],[w69,w3,w4,w2,w0,w1,w31],[w16,w70,w4,w2,w0,w1,w7],[w16,w5,w4,w2,w0,w1,w7],[w16,w5,w2,w0,w1],[w16,w5,w2,w0,w1,w7],[w16,w95,w4,w2,w0,w7],[w16,w26,w4,w2,w0,w1,w7],[w16,w26,w2,w0,w1],[w16,w26,w2,w0,w1,w7],[w16,w4,w19,w2,w0,w1],[w16,w4,w19,w2,w0,w1,w7],[w16,w4,w33,w2,w0,w1],[w16,w4,w33,w2,w0,w1,w7],[w16,w4,w2,w265,w0,w1],[w16,w4,w2,w83,w0,w7],[w16,w4,w2,w0,w57,w1],[w16,w4,w2,w0,w8,w1],[w16,w4,w2,w0,w1],[w16,w4,w2,w0,w1,w9],[w16,w4,w2,w0,w1,w7],[w16,w4,w2,w0,w1,w31],[w192,w4,w2,w0,w1],[w192,w4,w2,w0,w1,w7],[w249,w4,w2,w0,w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 703) (nx := s16_x_5) (decHints s16_P 5261 [0x1e2b92f12b92fbd1,0xb1cb62b92f1d60e1,0xcd61cb1bd161cd12,0x19e02e6cb2b62b66,0x2b619c12e010322b,0xe1db1db19c00101,0xe16161213af116db,0x6902df61122130f0,0xa0a1902dfa0a00e,0x22cbd80df0e1a10a,0x2a1011b0022031a1,0x22330e131030612,0x1223161a10220013,0x29c0d0e1aa110a06,0x61a1012321030012,0x1d50dfa12211a1a1,0xb2df22b21e2ba61a,0xb0e22b5b2aa262b3,0xd1a0da126260e22,0xd62b0d0d60e11e2b,0xdfa2c02df21a1a10,0x2b62b22ac61a1d50,0x1412df02626630f,0x2ff0fcb02f6e02df,0xf0fcb02f02f4b2c0,0xbf0f902df00fcb33,0x5c12fa612f1e61b1,0x1b3e600a64b612f6,0x12b19e0666cf65b6,0x30e0160062611e03,0x203130e1330e1310,0x19c00f131619c102,0xe1f0f10060df033,0x20312b0e19c060df,0x19cf0f112b613102,0x110a012bf7f1b3cb,0x31a1227c7c0e1aa,0x1a221a1a16001022,0xb7cdb7c1a7ca161a,0x7c6db7c7c60e17cd,0x22db61a1a221a1a1,0x2626668f112df6db,0xd2df27c67c27c7ca,0x3f22f02df5b2aa63,0x2df733df261e2623,0x2b02b2b222b00ff0,0x12b12b12b2b112b0,0xbd2b112b313cb2b,0xdf619e035b1b3022,0x661e05b61b16802,0x2b01b01e2b36231e,0xf00f3030112b2b11,0x6aaf2b602201e200,0x2b4b2b2b02b01e2b,0x1fcb1b11b12b9c2b,0xae03300220661e23,0xa323b02dfa1a12b1,0xb02b2b6bafa66e0a,0x3130e12b2b112b02,0x2b2633602206611,0x960df12121960dfa,0x223561df20201216,0x2320e3062060e22b,0x231b221a233b03df,0xdfa062060e20203,0x1216860df1212186,0x626222b0202b2020,0xb250f4b250f50fa2,0x2b2a61b221650f4,0x2133200326222b02,0xd50df2a0e2133121,0x223662020b02df21,0xa262626262202033,0xe21605f12112105f,0x1df26620203af210,0x200626222b22366,0x1e0661e01b11b19e,0xa2334b2320e32336,0x235b21b22a02df21,0x60df200626220203,0x601b06070df119cf,0x2022632b3601b011,0xf630303360e30e20,0x22303033611b108,0x70df119c00f0e202,0x100f9c9c000f09c9,0x2b31b32b2b611b0e,0x5fd02df7e0112020,0x2b3232b2b1b11b1a,0xe130303311335e0,0x7e01120203e3611b,0x1b3afa1616100a9c,0x2df00fe02b3a3662,0x321e31b11b1b5fe0,0x2b3f0f112df4b5e0,0xb62b22b2ba022020,0x212df21a6c33df22,0x31260e22b5b21b22,0x31313e30e12e310e,0xa1d50dfa22c02df1,0x2e32236c5f1d50df,0x22a3302322332626,0xa262660e2322323a,0x250f4b250f2250f,0x32b2a6a22a2a650f,0x20e3262326222b22,0x12df210e21021223,0xe2322323662a22c,0x211212205fa26266,0xd12df210e21605f0,0xb223761df2662a22,0x330230e262626222,0x35b2a22e12df2aa2,0x82b2626262232232,0x6af12df2a1b22b22,0xb5ba26260e280e28,0x5b225b2b2b882ba2,0x22a5b88a62b5b61b,0x82200f5b6a5b5b6a,0x2b03a32626800f86,0x220308322110daa,0xa22aa8830f683fa6,0xa122b2282b624fa6,0xb26260e280e285b2,0x20d2b2b882b0daa2,0xa8830f62b0d610d2,0x82230f673fa6a22a,0x31d3662626830f86,0x880383669fa661d0,0xa6233df22b4e2020,0xe285b2a22122df2a,0x6e03060e01551260,0x5b5ba0e060090b29,0x5b0b61b5b223e5ba,0x6a22a5ba5ba5b60b,0x22b60df5b60b5b0b,0x20b2660b0b6b60df,0x2a60b1b201f60b0e,0x81df22322df722df,0x236b2120b1e20b2f,0x12f5b9cd5f422df2,0xb0b65c6612fa0,0x5b6a66522df6a1e6,0xa366091df66360df,0x225c7c117caa7c03,0xa0b5b6a022032ba3,0xdf6aa22aa9ca9c60,0x7caa618f0ba0b522,0x7c0b617c224e7caa,0x6a22aa9ca9c7c60b,0x22fd6fd0b0b522df,0xfd0b2fd660b0b6fd,0xb2a0b6127c60b0e2,0xb2191df22622df5,0x2df813dffd20b1e2,0xb60b1e22b322df62,0x22df2a0b6133df22,0xe20b0e22b5b2a228,0x2a22df2a0b6022b0,0x20e020b0e285b2a2,0x3232dfd22dff22df,0xf3039e02131b1303,0xe0dc1dfa0633f2d,0x2df0e03300332df3,0x1e02030303006013,0xe22df2a22032df2a,0x4e32626221e0203,0xfa602205e300222e,0x20201e30022006e5,0xabab632df11b1b1,0x3ab00220066c4b0,0x2dfab2c2caba70df,0xdf10f0eab732df43,0x2df06ab6c6cab532,0x15516cab632df83,0x6c800ab00ab3810f,0xcab10f0440022008,0x10f10fabab10f2c2,0xab10f084ab6c6cab,0x8e2df30211b1b16c,0xca6e01d1e03061df,0x42df005c5c011f09,0x1dfad1df00742df4,0xf060e0542df2e0bd,0x2df00201d0e0221d,0xd1df842dfa32dfd3,0xdf0e020201d001dc,0xb020e01db32dfe32,0xd342df1d9caa1d06,0xf1d6002200042df1,0x60220a9ca9c0e040,0xcb602206f5fcbacb,0xdf0201d2002006cb,0x32df2aa6a21e0642,0x2142dfc32df2a22f,0x2060291df22242df,0x302b0e015510e00e,0xe02b5c5c5e048240,0x2b0d42dfe42df022,0xa7a22a3e17c1a11a,0xe1a0e11e71d2df7,0xb1b1e181b1ba1175,0xbf8112b1b5180e11,0xdf85b858a85d1d8b,0x1b2b86f50df18f50,0x8586688688662b88,0xe1770e5221e18685,0x1e170e530f11750,0x6334b33022011011,0x61e31e14b0c2e11b,0x2df37e04c0300e12,0x2e11e1b3e011634f,0xd1df0c1b11b11b1b,0x1b162df2b1b0c1bd,0xdf5d37fa52df5d11,0x971df7afb52df752,0x1bf852df2d5baa5d,0xe1b0e11b10e1b12d,0x1b135f1b1bdd1df9,0x52df5d1b1b1262df,0xc52df952df5d37fa,0xdd52df5de51dff8f,0x1b2e180e1b931df5,0x1b8135f81b18811b,0x5d111b2b2b1b8518,0xb878f8e52df8b4f8,0x1b186f0df87b8585,0x81b17e1b0e11b10e,0x5f1b11b1b135f1b1,0xf85d1b1b135f1b13,0xd87f0df8f52df8b4,0x90ba31df5d062df5,0x106fe0941df05020,0x604064b4b69e05e,0x25990063e0611610,0x5b221b21b2255125,0x62727225225255b2,0xb35f35f460df5812,0x62df6a12a5b221b2,0xf2d22df22bed1df3,0x260e25d0e20ce22d,0xb22b222b86a12a26,0xe1b26260e280e285,0xe1b61b221b1b882,0xb221e1b81b81b1b6,0x868220c61b1b65b1,0xe252b5525262680c,0x2a6a229b1df25281,0x85b22b221b21b227,0x3301556216260e2,0x9960b26902201001,0x862df3e625f762df,0xfb62df1b1e11b0e6,0xd11b101f0e1bc62d,0xdf0ca62df0c2d1b2,0x10b11a5ba0e3dd71,0x10b101f1b1b01f1e,0xb50b1b10b1b0b10b,0xb0b5b0b3de71df50,0xb1bd42df2250e1a0,0xf0b60e1df472df15,0x5b221b3d601fb32d,0xd1df072df12a6a2a,0xdf2a32df3d6201ff,0x7cf220c2f62dfc32,0xb0b7767b261e262,0x776d70df5b65b5e6,0x1b01f220b65b0b61,0x1b60b1b0b61b226e,0x3d60b0b65b1b224e,0xb20b2660b0b63d22,0x5b201f0b62212a60,0x20b2491df22172df,0xdf3df62dffb20b1e,0x72dffb3d9c1dfb60,0xf6a22591df322df1,0x3d1e23d62766d43d,0x60b22a51df2620b2,0x221b21b22c43df2a,0x20b0e2591df5b25b,0xb221b21b2212a60b,0x600b20b0e285b22,0x772df6766a3d992e,0x8003301582992e67,0x20aa770440022008,0x37b02090b13031e1,0x11710e7090a41df0,0x2004436b2e0c60df,0x743a72df5972df10,0x482403301559d21,0x9d779d9d71001022,0x202702dfb72df1e7,0xdfc72df9d7db0df1,0x1092df22490b0422,0x72df10e042e04305,0xb2e15b4033e0511e,0x77192df75b118815,0xe1382dfac11b0e1,0xbac460df5b2e15b7,0xb0e15b1e1e43df15,0x60df0e1778b2df75,0xf115b2e15b711db4,0x37db7082dfdb182d,0x82dff82df08090b3,0xa00fb044e0ab1b10,0x1f72df1a1f460df0,0xb6b0a1f182dfa1f1,0xf020e022006b3e06,0x2205b0a1f5b582d,0xdf85b05b7682df0e,0x1b582dff72df2e72,0x2df2e72df820d10d,0xd10d5582df221f7,0xf1882df5b1182df3,0x82df5b1660df762d,0x31e7082df7550e77,0x5b5b02f2cfbfb553,0xa0e7b41df782df77,0xe75b682df0e7db7,0x12f5b5b1edb12f3d,0x2df2778cf782df5b,0x600b030155b02028,0x51782df5b02051fb,0xf0e1382dfac4e130,0x2e1870df3117250d,0xb2e11e7113e30e13,0xdb2e105f17fd0e1d,0x33db882df305f0e1,0xdf30f15ad250e711,0x1b1e50df30f15972,0xf2210211b2c2d1e3,0x9c1b15c260dfb72d,0xdf2210231b1a72df,0x51352df31b15cc72,0xb0b150423df027b0,0xdf51eb0dfeb10b1e,0x4d8181315128fd72,0x81588fb58112b0e1,0x88585112b0e1ad81,0xe17116117b17b17,0xe7ac70e57b1188ac,0xbf8112b4e1580e10,0xd878331df8ac1d8c,0x8fb1e192f07fe181,0xdf1851e787878fb,0xb1812b858f50dff5,0x6878687688688662,0xfb1e1802df07fe18,0x17b2211e78787868,0xe1cb06fe192f1518,0x4b6861df66392df1,0xf512b1517b12e64b,0x895bc98855cd392d,0x7b87b181815bc856,0x92f82b18181662b8,0x601178689851e868,0x2102204004033010,0xdf250df7767ac717,0xb6b0514221266250,0xb4e15134f5151eb0,0xf1bcf1e1df1e11b1,0xc0e16a2df2b11e1d,0x992dfaca9ff92dfa,0xca71dfcd0df0a2df,0x2df1cacc4fa92dfa,0xe10d08fe11c2bfc9,0xf1cacc4fa92dfac1,0xd92df1c1c96fb92d,0x1bcf7e11b5e11cac,0xfac0e17a2df110d1,0xdfe92dfaca9ff92d,0x2dfacf51df3bf1a2,0xe1584e1b31dfac2a,0xe12b2b183e10d82,0xf83a2df8b21df8ac,0xaf0df878fb8ac88a,0xfb8fb1e10d09fe18,0xae11b5e11e787878,0xac0e10d110d2e10d,0xdf84a2df8b21df8,0x31dfac5a2dfac8bf,0x55775577552c0e7c,0x766775b5b902df2c,0xb2e60e77b6767a0e,0x77791df66dbfd65,0x600b060b1b12ca0a,0x51e25d11754e1516,0x51e21752120e1227,0x7b2120e12771e252,0x270e25db2e212117,0x2040040330244127,0x252552aa55078002,0x5e12df230f221212,0x12727272247f2252,0xa02df1229e12126e,0x727757547f2251e1,0xd0d30f4e1df81b2,0xba2df1b2a0d2212b,0x32df2f22df22b2af,0x260e2ac0e29a2df0,0xc1e10dae1226e126,0x6688faa2df6ac22a,0xd22b222b81b2a262,0x6e126260e280e280,0x2ac1e10d122ae122,0x2df52626842f8682,0x82bb1df30fac2b9a,0xcac512b10e5a51a1,0x228752b2df58822a,0xf85220e855ca2df8,0x81e22b2b2588cb1d,0xe160e2db1df2ac2,0x7822a8a11a4e1818,0x12217210e20e1878,0x2df2122121c02df2,0x272770e2822525c1,0x22b22121222b8525,0xe126270e280e280d,0xe1b02df1228e1226,0x1772727858582251,0x1812baa2df2b8718,0x2ac1e8788ca2df2b,0xb27221210e728528,0xd22b221215c7227,0xb2aa6271e2728225,0xd22b22121222b87,0x52a22121260e2822,0x2df22b22121222b8,0x2126290e280e2802,0x2000d27e0521b221,0x767db0e7262721e0,0x1e656767a7772df6,0xf0779cf6522df65c,0xb2df00e2df019e2d,0xe4b332c4b4b2df66,0x2c1b1b70f0e2c0c0,0x60e0a2e62c2ccb0e,0x1b0e6a66adb66006,0x2dfcb65c60e5c1b6,0xb0b66991df664b,0x61b61b1e6adb661e,0xb066a91df65b65c6,0x60df5ebfd4b2df5d,0x862df97b2df66eb3,0x24450b96602f2c57,0xb6650b0e565fb552,0x88000b0b669965,0x2df551edb962dfeb,0x99eb65b5bd02df5b,0xfb5fb5500440050b,0xb5be02df6b2df0e5,0x2f2c57872df1e95,0xdf660b0b67b2dfeb,0x5b1e656550e6a782,0x1e0993e00e6eb5b6,0xb0b50eb7060e067,0xb0660df1b11b2211,0xf11f71e011f73e05,0xf03fe17012f3e012,0xe17c3e13c2df1c2d,0xf1cdbb9fcb2dfdb1,0xfb2dfdb1c98fdb2d,0xc2df11b1b2e11cdb,0x1c0e17c0e14c2df2,0x65feb2dfbb2df1c1,0xdbfb2df0edbf71df,0xe17c5e17c02fe11c,0x15e7dbfb0c2dffb1,0xb0e17c117c50b0e,0x81df0b0bfb0b3e1,0xb5051170b7db0bdb,0x50170f2c1b34b150,0x2df221150523df02,0x672df6060df15166,0xdf2215060df1510b,0x1df2d2df1b7c1e42,0x1db67ce32df0b76e,0x17cbe12126e17c22,0xafbc2df6db22db1e,0xdf1b2aa6a2262669,0xdfdb627c5e1dfcc2,0xf29c2dff32df2d32,0x261e262f1f22ac2d,0x1e6fd67670b760e7,0x71b77c91df67c6db,0x226e17c220b67c0b,0xb22db1e17c1228e1,0xa0b620b2660b0b6d,0x2df7c27c0b6221b2,0xb1e20b2d91df22dc,0xdbdbfb1db1a1a120,0x22fb70b0b7dbfb22,0xc1dffddb9c2df5fb,0xffb17c10ea1a1dba,0xb22fb22f02dfac2d,0xdf50b0b2270b0b7d,0xe122d4f622dfdc2,0x5e7a22a11a2e1a1a,0xfd2db1e2db72703f,0xb51df27271af22db,0x212117210e20e122,0xdf2d12df21221212,0x2722471df22fba61,0xfd52a22121a22727,0xfb7c27c2212122fd,0x6e120b270e2db0e2,0xfb1e13af1228e122,0x7171772722e7db22,0xb10b7112dfbc2df,0xb2db0b1e70b777c1,0x10b722520e70b720,0xd4f22fb7c27c2212,0x62252a0b6271e272,0x2d4f7c27c221210b,0x1228e1226e120b2e,0x7727272e42241e13,0x1210b72252522121,0x2720a1df22432322,0xe05272212177271e,0xe01a1df22fb7c27,514]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3:=[[w85,w4,w2,w0,w8,w1],[w85,w4,w2,w0,w1],[w85,w4,w2,w0,w1,w9],[w85,w4,w2,w0,w1,w7],[w85,w4,w2,w0,w1,w31],[w3,w368,w4,w2,w0,w1],[w3,w136,w4,w2,w0,w1],[w3,w376,w5,w2,w0,w1],[w3,w70,w4,w2,w0,w30,w1],[w3,w70,w4,w60,w0,w1],[w3,w378,w4,w2,w0,w1],[w3,w5,w98,w2,w0,w1],[w3,w5,w4,w2,w60,w0,w1],[w3,w5,w4,w2,w0,w50,w1],[w3,w5,w4,w2,w0,w30,w1],[w3,w5,w4,w2,w0,w72,w1],[w3,w5,w4,w2,w0,w1,w53],[w3,w5,w4,w2,w0,w1,w31],[w3,w5,w4,w2,w30,w1],[w3,w5,w51,w2,w0,w1],[w3,w5,w43,w2,w0,w1],[w3,w5,w91,w2,w0,w1],[w3,w5,w19,w2,w0,w1,w9],[w3,w5,w19,w2,w8,w1],[w3,w5,w19,w2,w1,w7],[w3,w5,w159,w2,w0,w1],[w3,w5,w196,w2,w1],[w3,w5,w86,w2,w0,w1],[w3,w5,w55,w2,w6,w0,w1],[w3,w5,w55,w2,w0,w9],[w3,w5,w55,w6,w0,w1],[w3,w5,w160,w2,w0,w1],[w3,w5,w259,w2,w0,w1],[w3,w5,w99,w2,w0,w1],[w3,w5,w99,w2,w0,w1,w22],[w3,w5,w33,w2,w0,w1],[w3,w5,w33,w2,w0,w1,w7],[w3,w5,w2,w161,w0,w1],[w3,w5,w2,w80,w0,w1],[w3,w5,w2,w75,w0,w1],[w3,w5,w2,w60,w0,w1],[w3,w5,w2,w412,w0,w1],[w3,w5,w2,w100,w0,w1],[w3,w5,w2,w201,w0,w1],[w3,w5,w2,w52,w6,w0,w1],[w3,w5,w2,w49,w0,w1],[w3,w5,w2,w6,w0,w8,w1],[w3,w5,w2,w6,w0,w1,w9],[w3,w5,w2,w6,w0,w1,w45],[w3,w5,w2,w6,w0,w1,w7],[w3,w5,w2,w47,w0,w1,w9],[w3,w5,w2,w0,w124,w1],[w3,w5,w2,w0,w50,w1],[w3,w5,w2,w0,w166,w1],[w3,w5,w2,w0,w30,w1],[w3,w5,w2,w0,w56,w1],[w3,w5,w2,w0,w57,w1],[w3,w5,w2,w0,w171,w1],[w3,w5,w2,w0,w72,w1],[w3,w5,w2,w0,w8,w1],[w3,w5,w2,w0,w8,w1,w22],[w3,w5,w2,w0,w8,w1,w9],[w3,w5,w2,w0,w1,w128],[w3,w5,w2,w0,w1,w53],[w3,w5,w2,w0,w1,w206],[w3,w5,w2,w0,w1,w36],[w3,w5,w2,w0,w1,w54],[w3,w5,w2,w0,w1,w141],[w3,w5,w2,w0,w1,w210],[w3,w5,w2,w0,w1,w22,w9],[w3,w5,w2,w0,w1,w22,w45],[w3,w5,w2,w0,w1,w22,w7],[w3,w5,w2,w0,w1,w73],[w3,w5,w2,w0,w1,w9],[w3,w5,w2,w0,w1,w9,w45],[w3,w5,w2,w0,w1,w9,w7],[w3,w5,w2,w0,w1,w9,w31],[w3,w5,w2,w0,w1,w45],[w3,w5,w2,w0,w1,w7],[w3,w5,w2,w0,w1,w31],[w3,w5,w2,w30,w1],[w3,w5,w2,w57,w1],[w3,w5,w52,w6,w0,w1],[w3,w5,w6,w0,w8,w1],[w3,w5,w6,w0,w1,w9],[w3,w5,w6,w0,w1,w45],[w3,w5,w6,w0,w1,w7],[w3,w74,w2,w0,w1,w9],[w3,w119,w4,w2,w0,w50,w1],[w3,w119,w2,w0,w50,w1],[w3,w193,w2,w0,w8,w1],[w3,w98,w4,w2,w0,w1],[w3,w120,w4,w2,w0,w30,w1],[w3,w120,w2,w0,w30,w1],[w3,w82,w2,w0,w203,w1],[w3,w82,w2,w0,w8,w1],[w3,w82,w2,w0,w1,w53],[w3,w82,w2,w0,w1,w9],[w3,w82,w2,w0,w1,w7],[w3,w90,w86,w2,w0,w1],[w3,w90,w2,w75,w0,w1],[w3,w90,w2,w0,w8,w1],[w3,w90,w2,w0,w1,w9],[w3,w90,w2,w0,w1,w7],[w3,w382,w2,w0,w56,w1],[w3,w156,w2,w0,w57,w1],[w3,w157,w4,w2,w0,w72,w1],[w3,w157,w2,w0,w72,w1],[w3,w40,w4,w2,w0,w102,w1],[w3,w40,w19,w2,w8,w1],[w3,w40,w55,w2,w0,w1],[w3,w40,w2,w0,w102,w1],[w3,w40,w2,w0,w8,w1],[w3,w40,w2,w0,w1,w9],[w3,w40,w2,w0,w1,w7],[w3,w40,w2,w0,w1,w31],[w3,w40,w6,w0,w8,w1],[w3,w384,w2,w0,w8,w1],[w3,w385,w2,w0,w8,w1],[w3,w95,w4,w33,w2,w0,w7],[w3,w252,w2,w0,w1,w9],[w3,w26,w4,w33,w2,w0,w1],[w3,w26,w4,w2,w0,w1,w31],[w3,w26,w33,w2,w0,w1],[w3,w26,w33,w2,w0,w1,w7],[w3,w26,w2,w109,w0,w1,w7],[w3,w26,w2,w0,w8,w1],[w3,w26,w2,w0,w1,w9],[w3,w26,w2,w0,w1,w7],[w3,w26,w2,w0,w1,w31],[w3,w253,w2,w0,w1,w7],[w3,w254,w2,w0,w1,w7],[w3,w137,w2,w0,w8,w1],[w3,w137,w2,w0,w1,w9],[w3,w137,w2,w0,w1,w7],[w3,w137,w2,w0,w1,w31],[w3,w4,w389,w2,w0,w1],[w3,w4,w91,w2,w0,w1],[w3,w4,w19,w2,w60,w0,w1],[w3,w4,w19,w2,w0,w124,w1],[w3,w4,w19,w2,w0,w30,w1],[w3,w4,w19,w2,w0,w57,w1],[w3,w4,w19,w2,w0,w1,w128],[w3,w4,w19,w2,w0,w1,w31],[w3,w4,w19,w2,w102,w8,w1],[w3,w4,w19,w2,w8,w1,w7],[w3,w4,w19,w0,w8,w1,w9],[w3,w4,w159,w0,w8,w1],[w3,w4,w196,w2,w8,w1],[w3,w4,w86,w2,w0,w1,w7],[w3,w4,w86,w0,w8,w1],[w3,w4,w197,w2,w0,w57,w1],[w3,w4,w55,w2,w47,w0,w9],[w3,w4,w55,w6,w0,w1],[w3,w4,w160,w0,w1,w9],[w3,w4,w122,w2,w0,w1,w7],[w3,w4,w122,w0,w8,w1],[w3,w4,w122,w0,w1,w9],[w3,w4,w99,w2,w0,w1,w22],[w3,w4,w33,w2,w83,w0,w7],[w3,w4,w33,w2,w0,w1,w7],[w3,w4,w33,w2,w0,w1,w31],[w3,w4,w33,w0,w8,w1],[w3,w4,w33,w0,w1,w9],[w3,w4,w33,w0,w1,w31],[w3,w4,w402,w2,w0,w1,w7],[w3,w4,w403,w2,w0,w1,w7],[w3,w4,w2,w260,w0,w1],[w3,w4,w2,w260,w0,w1,w7],[w3,w4,w2,w404,w0,w1,w7],[w3,w4,w2,w405,w0,w1],[w3,w4,w2,w79,w0,w1,w7],[w3,w4,w2,w80,w0,w1],[w3,w4,w2,w75,w0,w1,w7],[w3,w4,w2,w138,w0,w1],[w3,w4,w2,w138,w0,w1,w7],[w3,w4,w2,w411,w0,w1],[w3,w4,w2,w198,w0,w1,w7],[w3,w4,w2,w414,w0,w1],[w3,w4,w2,w199,w0,w1,w7],[w3,w4,w2,w415,w0,w1],[w3,w4,w2,w139,w0,w1,w7],[w3,w4,w2,w200,w0,w1],[w3,w4,w2,w264,w0,w1],[w3,w4,w2,w265,w0,w1],[w3,w4,w2,w52,w6,w0,w1],[w3,w4,w2,w49,w0,w1],[w3,w4,w2,w6,w0,w1,w7],[w3,w4,w2,w109,w0,w1,w7],[w3,w4,w2,w101,w0,w50,w1],[w3,w4,w2,w101,w0,w1,w9],[w3,w4,w2,w101,w1,w7],[w3,w4,w2,w164,w0,w1,w9],[w3,w4,w2,w164,w1,w7],[w3,w4,w2,w47,w0,w1,w9],[w3,w4,w2,w47,w0,w1,w31],[w3,w4,w2,w47,w8,w1],[w3,w4,w2,w47,w1,w7],[w3,w4,w2,w47,w1,w31],[w3,w4,w2,w420,w0,w1,w9],[w3,w4,w2,w422,w0,w1,w9],[w3,w4,w2,w0,w268,w1],[w3,w4,w2,w0,w268,w1,w9],[w3,w4,w2,w0,w423,w1,w9],[w3,w4,w2,w0,w424,w1],[w3,w4,w2,w0,w165,w1,w9],[w3,w4,w2,w0,w50,w1],[w3,w4,w2,w0,w50,w1,w9],[w3,w4,w2,w0,w204,w1],[w3,w4,w2,w0,w204,w1,w9],[w3,w4,w2,w0,w427,w1],[w3,w4,w2,w0,w428,w1,w9],[w3,w4,w2,w0,w429,w1],[w3,w4,w2,w0,w125,w1],[w3,w4,w2,w0,w125,w1,w9],[w3,w4,w2,w0,w431,w1],[w3,w4,w2,w0,w167,w1,w9],[w3,w4,w2,w0,w56,w1,w9],[w3,w4,w2,w0,w168,w1],[w3,w4,w2,w0,w168,w1,w9],[w3,w4,w2,w0,w102,w31],[w3,w4,w2,w0,w435,w1],[w3,w4,w2,w0,w127,w8,w1],[w3,w4,w2,w0,w127,w1],[w3,w4,w2,w0,w169,w8,w1],[w3,w4,w2,w0,w169,w1],[w3,w4,w2,w0,w170,w8,w1],[w3,w4,w2,w0,w436,w1],[w3,w4,w2,w0,w437,w1],[w3,w4,w2,w0,w438,w1],[w3,w4,w2,w0,w439,w1],[w3,w4,w2,w0,w8,w1,w36],[w3,w4,w2,w0,w8,w1,w209],[w3,w4,w2,w0,w8,w1,w141],[w3,w4,w2,w0,w8,w1,w22],[w3,w4,w2,w0,w8,w1,w73],[w3,w4,w2,w0,w440,w1],[w3,w4,w2,w0,w441,w1],[w3,w4,w2,w0,w442,w1],[w3,w4,w2,w0,w1,w53],[w3,w4,w2,w0,w1,w36],[w3,w4,w2,w0,w1,w54],[w3,w4,w2,w0,w1,w445],[w3,w4,w2,w0,w1,w208],[w3,w4,w2,w0,w1,w446],[w3,w4,w2,w0,w1,w447],[w3,w4,w2,w0,w1,w96],[w3,w4,w2,w0,w1,w73],[w3,w4,w2,w0,w1,w450],[w3,w4,w2,w0,w1,w273],[w3,w4,w2,w0,w1,w274],[w3,w4,w2,w0,w1,w451],[w3,w4,w2,w0,w1,w452],[w3,w4,w2,w0,w1,w453],[w3,w4,w2,w0,w1,w45],[w3,w4,w2,w0,w1,w454]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 703) (nx := s16_x_5) (decHints s16_P 4875 [0x121222b852a22121,0x280e28122df22b22,0x28e1226e120b270e,0x7822fb1e1212df12,0x2df7181772727878,0xdf1e8782b1812b4d,0x72212177872825d2,0xf22b221210b72252,0x271e272822fb822d,0x22b221212252a0b6,0x214120b0e28a22df,0x9249022001100330,0xeb1edb0101665566,0x9022018210330eb,0xd2df312df6d2df90,0x33033c0311b1eb7,0xb261e33c034b0022,0x72f7730e4f2b0202,0x399222b2b88470df,0x902b080f80f51513,0xc2e02b5e042840e0,0xc0e31b11b1ec1df3,0xd03df332f1df33c3,0x22039b0e03c33c,0x6f1df89b9b03cab,0x3030c50df602df08,0xdf3020334b23df2b,0x50f222b7f1dfc23,0x20334d23df1b1302,0x600b060b4e23df30,0x42dfdcf81b130303,0xba1ca1c7730202ba,0x8f23df8e4f2287f4,0xf50fe4f992b2be4f,0x6350f32234b50fe4,0xdf10fc1dfa064b4b,0x1bf42df1b11b1a82,0xaf1df3004c2b0020,0x2b4e060333df0e0,0x2b066af5f2df62e,0x2df101ca00ad2df0,0xb1b152df1b11b1c8,0x3df833df002080f4,0xe0cf1dfbf1df00a3,0x1dfee2df360e04b2,0x11b1004bae04b336,0xfd33dffc667d4b1b,0xdf06650f0efce33d,0xb24b0e0fcfcabdd2,0x64b4b30060050f24,0xc9a2df0c301e2df3,0x1dfeb1df02032e00,0xa49f1e2df6300fb,0x2df9c2df32f4b2df,0xf06020142df4e0f6,0x2a1df1e2dfbc1d,0x30ae2df00c3311b1,0xb00220220e32e2df,0x1c5e04b4b6322034,0x6fe064b4b62d1c2d,0xc1e10101164b4b60,0x2202231e101010c0,0xf0c1c22636f2df30,0x32c39b3c3c30143d,0x3cf33b1df4b1df4e,0x92df1b11b16ded63,0x543df9bed0752df9,0x3c0e9b1e39b09b0,0x11b11e9b09b403df,0x6006263be04c3003,0x1010243df3103e13,0x31b1b3302201131e,0x34b0311b1332d363,0x302204e3ed3304b,0xb0cbb2df34e2df60,0x135e2dffcf33df04,0xe2df30ce2df0311b,0x2260030220220e36,0x2df0cac2df37e2df,0x12d0e10e291f2024,0xd112b11010112d3e,0x16161b1b302202d2,0xe06606ae01b61b16,0xe10101166230061,0xf602201e22b11010,0x11b11c1c6b6f7f2d,0xe1dfbf2dfe2f4b1b,0xb2b502df0ee2df0a,0x1034b00220661e22,0xab0abab2c4b1b11b,0x201e64b4b2b2bab0,0x121e1a0e1034b002,0x105e16cafa6de0a,0x34b6022066112b11,0x143dfef1df2d1c6,0xdf2df03c09b043df,0x1c0c1c6be2df3c9b,0xdf1b11b1692df10c,0x3df143dfed31b452,0x61e3ff1df3eded54,0xb0b7f30ed0364b4b,0xa92df600602204b4,0x20023f03ecf1b1a,0xdf0fcfab70fb92df,0xab009f4b9b54f432,0xf1b1852dfc92df60,0xbe2dffc432df302d,0x2df1b1ad92df64bf,0xe2dfc9f0442df040,0x205a1dfc0f603df6,0x1df22ce2dfef0df6,0x10201210fe2df206,0x1df223612df2120e,0xf1b221062060e217,0x2332323be1df203d,0x121062060e20203,0xc2812df2120e102,0x22a262660e21b020,0x1df303dfa61b221a,0xdfcb2912df250fce,0x2291f0204cf22fd2,0x210e20e120062626,0x23321321e1620201,0x20e1262660e20203,0x20121260df21221,0x20e2dfcb2121e162,0x2622571df223f9f2,0x69e01b11b1200626,0x22121a2234b61e06,0x3de1df403df1b21b,0x626220203233232,0x22e01b21b2212120,0xf1b1262621e02003,0xb132df743dfacb2d,0xfaa2df2324b59f4,0x1e12020e6f4b2037,0xdf310101161e1010,0x8f60e202022637f2,0xee1df503df611b13,0x605f2df068f2df33,0x10e202022604b033,0x30c0c10109c6e10c,0x5b2df1120201b31b,0xfdbf8e01b11b1f2f,0x91f323b71df9f2d,0xdfab1b11b12c2c5e,0xab33abab843df343,0xb06c36c3ab0ab0ab,0xcfaf2df6c604b0a,0xe3101036e1332020,0x1a100112020634b0,0x7e06121e160e10e0,0x70fdb2df5e01c3a3,0x4e2df532df0943df,0xfeb2df30ab0381df,0x32dfa43df1b1a62d,0xdf33c481df5e2df5,0x42dfb43df1b1afb2,0x106f6b2df0e02005,0x624b0e37e01b11b,0xabab1b11b12c4b5e,0x200e6363ab0ab033,0xdfab70f6c2df3320,0xdf009f381df9b632,0xacf7e2dfcb70fbc2,0xdf70f4d2df022020,0xe6f2fe2dfacfc42,0x1b11b17c2df12c2c,0xb2b2babab1bd62df,0x81dffc9b9b632dfa,0x21a6024bf3c20204,0x20cb24e01b21b221,0xa6002020e091f223,0xf603df1b21b22121,0xb42df2942df22bcc,0x1c260e291f21e2df,0xb6a22aa1ca1ca1ca,0xde2dfe4f616f4ba4,0x1df9e1dfe4f703df,0xb6cbb12dfa12df1f,0x4a1df22fd2df64b4,0x1229e1262664b4b6,0xe1cb8e14b11260df,0x4b6671df223e2df1,0xb11b16ded262664b,0x9bed0952dfe92df1,0x1dfed9b09b0543df,0x443df9bed97fedef,0xb09b403df03c0e9b,0xf2df0e9bef2df9b9,0xdff92df0d1df09bf,0xf1b11b1ba2df1a52,0x2df0e0ecf01b362d,0xf0e0743df332df23,0xf603df9b23f1e023,0xa2df1d1dfab9b7b,0xb1b11b12c2cb52df,0xab943df2b2bfcfa,0x32df832dfab0abab,0xb04b0619f6df2df7,0xc2cf0603df069b0a,0x1a2df2d1dfab54f3,0x18c2df12c2cc52df,0xdfab1be62df1b11b,0xababa43df2b2b302,0xbef2df732df932df,0xf0603df00e9b29f9,0x2df3d1df029f3c2c,0x15c5c011fd52df2a,0x72df1b11b1cc2df,0xb43df0e0402df01b,0x9f0742df842df1e0,0x3df101dfff2dfc,0xe0161dfc0f603df,0xb11b12c2c009b09b,0xdfab0ab034babab1,0x3c20200e6b8f6803,0x22130234b23dfb8f,0x23227d1dfa03df1b,0x1062060e20203233,0x327e01b21b2212,0x33c5151262921e02,0x430e03c40434003c,0xc333c3300b800220,0x4b7f1df033df9b33,0xb2212a50f0224b32,0x24b3f1dfe03dfa61,0xe61df23250f224b,0x1200626227a1df02,0x3036430e51610e5,0x12e20200e40400e3,0x200329e05252212,0x643515155262621e,0x24040446430300e3,0xb435151550e20202,0x60e4c50df4303034,0x522121a644202064,0x8a1df224329e052,0xc1e101011002020e,0x2202231e1010170,0x100e101011221e7,0x211e702201e22b11,0x200327e01b21b221,0xab717177262721e0,0x7fb77ab0ab034bab,0x1217702fb720200e,0xfb20cb29e01b2722,0x1002020e09a1df22,0xe1620201210e20e,0xe202032332132122,0x1210e20e1262660,0xdf23212212116202,0x2771df22113dff61,0x4d23df1b12006262,0x1b21b22121a23023,0x3323225d1df213df,0x9b2006262202032,0x88303097f92b903,0xf6f8000c1df80208,0xd30304c32b0311b1,0xb18360e802202e3e,0x2b06697f613df611,0xe202088030362b30,0x322e01b21b221212,0x12c2c262621e0200,0x82b08034b2b81b18,0x21a6028320201e86,0x20cb29e01b21b221,0x21a6002020e08223,0x22b222b81b21b221,0x2b0260e2828c22df,0xe0801b81b1818188,0xdf81e080e02b6b80,0x21b22121807f8613,0x2921e0200327e01b,0x27e01b21b2212126,0x70df262721e02003,0x1b8718181778863d,0x801e8782b0802bab,0x3df406b087e41df0,0x2031b16b06b0412,0xdf6b08c01b11b16b,0x22022336d1df913,0xfdc2df0b0b226006,0xa8a2df2257f3172d,0xba1df913df2b01b1,0x221216b228c0b620,0x1e0200327e01b21b,0x1b10b10b4b20b262,0x60e0b4bab00b034b,0x1210b60b0b20200b,0x13df322e01b21b22,0xb6002020e057f228,0x2df221b21b221210,0xb620b0e257f32b2,0x224327e052522121,0x177002020e0ca1df,0x2fb327e01b272212,0x21002020e0da1df2,0x200327e01b21b221,0x1810b2c20b2621e0,0x1e80b82b08034b1b,0xb221210b680b2020,0x22b13df327e01b21,0x21210b6002020e08,0xe28322b221b21b2,0x32e04300515120b,0x7d4b51510092496e,0xf4bfc50f680904b0,0xe0fc88d13df06650,0x8224b4b40040220,0x830fd2df2271df30,0xebeb300e2dffb028,0x1e2df5fb700b070b,0x5fb83c1dfcc1df30,0xa2df4bc86c1df300,0x3227250bc28c1dfc,0x7290e24000e23224,0xf8900802081e00e8,0x12233eb224315146,0xe212243652212,0x13df3e2df5fb0e24,0x846b1df0e28eb231,0xf3a2df311b13ed0e,0x3ed30306b330e52d,0x3d23df03c39b339b,0x4840e36440b0b880,0x2240b3005144000b,0x51da2df140b2b1df,0x550b0b42e035e040,0xb0b484003ab4411,0x8ed06b5fb44f41df,0xbc51df0e20d1f40b,0xdf5fb2283813df5f,0x24322520b1df3b13,0xe2df550b1e24001e,0x20bbc0b480e40e37,0xdf220b61e20b6442,0x120b1e21b1df2fa1,0x2243151228224305,0x1e22b110105e1228,0x2b19d14784022078,0x24222b01b1822422,0x789e083e180e182,0xb38301b1a747841e,0x8518181822223df0,0x140b241e00b89e05,0xbc5151822fb22b15,0x2df9e022845e026f,0x1810026b0272dfec,0x6e0600384e058518,0x2372dffc2df80b29,0x9de0585121810300,0x22dfa13df57280b2,0x384e058512818819,0x9203051780b897e0,0xfb01015fb822fb0b,0x2df9e2df3030fb55,0x9009022055121441,0x112b11010101011,0x121e180e18789022,0x789022011a110108,0x88030360397f7b78,0x792df10c331c880b,0x4b01e35552df5151,0xb363634b34604340,0x22034b0340ed0434,0x30e06b1b1a780090,0x782230b908383d9f,0x8123df2b0e01b1a,0x81e4308226b0b92,0xb00b0b051df0902,0xb0ab375000b02044,0xb0b00851df08036,0xb1d0b1e00b3e06b,0xd2df082000b020e0,0xdf6b02bfe2df53f5,0xb880e0208088651,0x80bbc0b0e00e0bbc,0xb7b2df000b020e08,0xb751df8551df5e80,0xf10820806b0ab380,0x201210820803ab53,0x82321020200e210,0x823ab052070e2802,0x1212020023ab2820,0x3210202032122020,0x39072070e2020424,0x3020202252212020,0xb200b0e202042432,0x2982323df3ab00,0x303030f2df0e5151,0x200420200e404044,0xe020325e05221408,0xe212233020b2922,0x4323020202265525,0x53f720b292202012,0xbc0df1e7508053f7,0x813030512df1f2df,0x21248f2441202082,0x22e020325e05250e,0xaf82020843520b29,0xb0b92423df43ab35,0x201210e20e12027,0x2243210202022172,0x3abec0df82729228,0x620250b92523df84,0xe280e281e22b822a,0x2fe05151311df260,0x313df5ea2df22490,0x3032f2df51514403,0x92020440400e430,0x297f462dffa2df20,0xd5e01d51510e01d0,0xb2df223397e06031,0xa51222df413df7b0,0x3895e0386e05181a,0x387e05851281882,0xe05252212125895e,0x5220b2922e020325,0x3020202252522121,0xf20b292202012432,0x40beb26b0f4f1b2d,0xb275b0a1f31b1242,0xb120b270b7315120,0xb4b06b06b50c2df1,0xc023052b2df23230,0x252212120b2bc0bb,0x21232920e0325e05,0x3230202022525221,0x252212120b290e28,0x520b2920e0325e05,0x404430303651515,0x1510beb0e2020224,0x1555e08424885e05,0xb0e430803ab44515,0xe31df0b0b4040400,0x6b51510b5c442020,0xe084242b0b30b7e0,0x3034f2df5181555,0x44202070b4040443,0x70b5e050b5127177,0xb445181555e08424,0xb40404430800e3a,0xdf77005b74420207,0x50b512715b1e78b2,0x8470b0b730b9e05b,0xe45e05151557e084,0x36b5151555e0421,0x5442020404044308,0x300e36f2df51815,0x4420200b74241443,0x802b7f2df508077,0x1510b5c872020883,0xe55e082841e36e05,0x5530b7e00e512711,0x2818177885e08284,0x872020883080aa85,0x2bab585181810b2c,0x20200e80b8308080,0x22525221217780b,0x272282243230202]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4:=[[w3,w4,w2,w0,w1,w455],[w3,w4,w2,w0,w1,w31],[w3,w4,w2,w0,w128,w7],[w3,w4,w2,w0,w53,w7],[w3,w4,w2,w0,w36,w9],[w3,w4,w2,w0,w96],[w3,w4,w2,w165,w1,w7],[w3,w4,w2,w50,w1,w7],[w3,w4,w2,w30,w8,w1],[w3,w4,w2,w167,w8,w1],[w3,w4,w2,w56,w1,w7],[w3,w4,w2,w57,w8,w1],[w3,w4,w79,w0,w8,w1],[w3,w4,w79,w0,w1,w9],[w3,w4,w80,w0,w1,w9],[w3,w4,w75,w0,w8,w1],[w3,w4,w60,w0,w8,w1],[w3,w4,w139,w0,w8,w1],[w3,w4,w52,w6,w0,w1],[w3,w4,w6,w0,w1,w9],[w3,w4,w6,w0,w1,w45],[w3,w4,w6,w0,w1,w7],[w3,w4,w163,w0,w8,w1],[w3,w256,w2,w75,w0,w1],[w3,w51,w2,w0,w8,w1],[w3,w51,w2,w0,w1],[w3,w158,w2,w0,w203,w1],[w3,w158,w2,w0,w1,w53],[w3,w43,w2,w0,w1],[w3,w43,w2,w0,w1,w7],[w3,w2,w407,w0,w1],[w3,w2,w409,w0,w1],[w3,w2,w49,w0,w1],[w3,w2,w6,w0,w1,w22],[w3,w6,w0,w1,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 703) (nx := s16_x_5) (decHints s16_P 969 [0x327e0525221210b6,0x221210b600208224,0xe283230202022525,0x22001e21210020b0,0xf2a77020010e2070,0x2242422001e20d2d,0xdf77020040e200b0,0xb4002b9f2df85c2,0xe040040800800e84,0xe05b5b75b192df71,0x5b5b70bab2df73,0xb023df1e05bbe05b,0x220b61e0c71df0b0,0xb60021e020e024e0,0xe201e24220b61e20,0xb8a60e2720b22000,0xe2022513df22b222,0xe2122990e2002280,0x22a724e020024e00,0xf580df0e2156f1e7,0x24323225c722580d,0xa882df272211e292,0xdfb70df660e2122,0x2eb0e242212122b7,0x4e0818188292210e,0xb1d880b884e08008,0x884880802bab110,0xb60e83151df88004,0x8004088482b8660,0x2122380e2180b808,0x727220200102080e,0x2080e22b2238a622,0x18822990e2020080,0xed84e080084e0818,0x2df4a2df1b11b16d,0xfed309b06b9b30f5,0xdf03c0e9b97f9b97,0x3df89b9b0e803d23,0x812c2c882bab9b92,0x880ab2b2bab881b1,0x880808088986b830,0x882bab83251df080,0x881b81b181812c2c,0xb8308080ab2b2bab,0xc251df0801e89b86,0xf062df5a2df6b083,0x1b12d2df15c5c011,0xe06b01b472df1b1,0x3dfd9f06b6b6e06b,0xe0838a23dfd6f92,0x84e081181009b09b,0x103e18984e080e06,0xe702201e22b1104e,0xa223b2df2aa2a2b1,0x1e0202b02b562df2,0x82df2626221e0203,0x3052dfa2bab82df9,0xb3636fa6022032ba,0x81f2b600222e04c2,0x2020632b30022006,0x30360e59bf62e533,0xe5332e20202e402e,0x2022401e4302e363,0xfa1cad82df1c0e20,0xb60220a1ca1c252d,0x3df8d2df6c1f4ba4,0x22004d1df461df93,0x4b60221e04b4b600,0x6ae82df20020064b,0x72df2a223d2df2aa,0x2733df1e060204b5,0x10e00e2060ea1df2,0xe35e0611b17e0313,0xb600f669c5e3ae01,0x63e300e30ce36cbc,0xc892df1c30c0c31e,0xc661c652df0c1c0,0x43df143df364b4b6,0x3071df363edc7f35,0x6033604b64b34b4b,0x2df1b11b12e64b4b,0xf2c2df0e1162df6a,0x3df0e0b62df11c2d,0xf943df9b0231df74,0x3a43dff33df39ba6,0x3df00581df21f63f,0x4b4b143df65bf604,0x1b11b7a2df13e063,0x111b11011b0262df,0x1b3c2df4c2df111b,0xf743df0c62df1b11,0x43df443df9b0231d,0x643df9b6bf401dfa,0x21f63fa43df543df,0xf009b00b43df009b,0xe09b00b43d]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((s16_d_6_0 ++ s16_d_6_1) ++ (s16_d_6_2 ++ (s16_d_6_3 ++ s16_d_6_4)))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append s16_l_6_0 s16_l_6_1) (LevelN_append s16_l_6_2 (LevelN_append s16_l_6_3 s16_l_6_4)))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1059 = s16_d_6.length := by decide +kernel
def s16_d_7_0:=[[w110,w3,w4,w2,w0,w1],[w110,w3,w4,w2,w0,w1,w7],[w172,w3,w4,w2,w0,w1,w7],[w92,w3,w4,w2,w0,w1],[w92,w3,w4,w2,w0,w1,w7],[w111,w3,w4,w2,w0,w1],[w111,w3,w4,w2,w0,w1,w9],[w211,w3,w4,w2,w0,w1,w9],[w87,w3,w4,w2,w0,w1],[w87,w3,w4,w2,w0,w1,w9],[w275,w3,w4,w2,w0,w1],[w173,w3,w4,w2,w0,w1],[w11,w17,w3,w4,w2,w0,w1],[w11,w27,w3,w4,w2,w0,w1],[w11,w32,w4,w2,w0,w1],[w11,w15,w3,w4,w2,w0,w1],[w11,w28,w3,w4,w2,w0],[w11,w12,w3,w4,w2,w0,w1],[w11,w41,w3,w4,w2,w0],[w11,w10,w3,w2,w0,w1],[w11,w23,w4,w2,w0,w1],[w11,w3,w5,w2,w0,w1],[w11,w3,w4,w19,w2,w0,w1],[w11,w3,w4,w2,w0,w8,w1],[w11,w3,w4,w2,w0,w1,w9],[w11,w3,w4,w2,w0,w1,w7],[w11,w3,w4,w2,w0,w9],[w11,w3,w4,w2,w0,w7],[w64,w17,w3,w4,w2,w0,w1],[w64,w15,w3,w4,w2,w0,w1],[w64,w28,w3,w4,w2,w0],[w64,w3,w4,w2,w0,w8,w1],[w64,w3,w4,w2,w0,w1,w9],[w64,w3,w4,w2,w0,w1,w7],[w64,w3,w4,w2,w0,w7],[w277,w3,w4,w2,w0,w1],[w17,w27,w3,w4,w2,w0,w1],[w17,w32,w3,w4,w2,w0,w1],[w17,w65,w3,w4,w2,w0,w1],[w17,w12,w3,w4,w2,w0,w1],[w17,w41,w3,w4,w2,w0],[w17,w10,w3,w2,w0,w1],[w17,w42,w3,w4,w2,w0,w1],[w17,w38,w3,w4,w2,w0,w1],[w17,w3,w5,w4,w2,w0,w1],[w17,w3,w5,w2,w0,w1],[w17,w3,w4,w2,w101,w0,w1],[w17,w3,w4,w2,w0,w50,w1],[w17,w3,w4,w2,w0,w8,w1],[w17,w3,w4,w2,w0,w1],[w17,w3,w4,w2,w0,w1,w9],[w17,w3,w4,w2,w0,w1,w7],[w17,w3,w4,w2,w0,w9],[w27,w32,w3,w4,w2,w0,w1],[w27,w15,w3,w4,w2,w0,w1],[w27,w28,w3,w4,w2,w0],[w27,w48,w3,w4,w2,w0,w1],[w27,w10,w3,w2,w0,w1],[w27,w23,w3,w4,w2,w0,w1],[w27,w153,w3,w4,w2,w0,w1],[w27,w3,w5,w2,w0,w1],[w27,w3,w4,w160,w2,w0,w1],[w27,w3,w4,w2,w80,w0,w1],[w27,w3,w4,w2,w0,w8,w1],[w27,w3,w4,w2,w0,w1],[w27,w3,w4,w2,w0,w1,w9],[w27,w3,w4,w2,w0,w1,w7],[w27,w3,w4,w2,w0,w7],[w37,w3,w4,w2,w0,w8,w1],[w37,w3,w4,w2,w0,w1],[w129,w3,w4,w2,w0,w8,w1],[w129,w3,w4,w2,w0,w1],[w214,w3,w4,w2,w0,w8,w1],[w143,w3,w4,w2,w0,w8,w1],[w285,w3,w4,w2,w0,w1],[w32,w15,w3,w4,w2,w0,w1],[w32,w12,w3,w4,w2,w0,w1],[w32,w10,w3,w2,w0,w1],[w32,w42,w4,w2,w0,w1],[w32,w38,w4,w2,w0,w1],[w32,w3,w5,w2,w0,w1],[w32,w3,w90,w2,w0,w1],[w32,w3,w4,w19,w2,w0,w1],[w32,w3,w4,w86,w2,w0,w1],[w32,w3,w4,w2,w75,w0,w1],[w32,w3,w4,w2,w0,w8,w1],[w32,w3,w4,w2,w0,w1,w9],[w32,w3,w4,w2,w0,w1,w7],[w32,w3,w256,w2,w0,w1],[w77,w3,w4,w2,w0,w1],[w77,w4,w2,w0,w1],[w65,w15,w3,w4,w2,w0,w1],[w65,w28,w3,w4,w2,w0,w1],[w65,w41,w3,w4,w2,w0,w1],[w65,w3,w4,w55,w2,w0,w1],[w65,w3,w4,w2,w0,w8,w1],[w65,w3,w4,w2,w0,w1,w9],[w65,w3,w4,w2,w0,w1,w7],[w15,w28,w3,w4,w2,w0,w1],[w15,w12,w3,w4,w2,w0,w1],[w15,w12,w3,w4,w2,w1],[w15,w12,w3,w4,w0,w1],[w15,w41,w3,w4,w2,w0,w1],[w15,w10,w3,w2,w0,w1],[w15,w42,w3,w4,w2,w0,w1],[w15,w38,w3,w4,w2,w0,w1],[w15,w21,w3,w4,w2,w0,w1],[w15,w3,w5,w4,w2,w0,w1],[w15,w3,w5,w2,w0,w1],[w15,w3,w82,w2,w0,w1],[w15,w3,w95,w4,w2,w0,w1],[w15,w3,w4,w19,w0,w1],[w15,w3,w4,w2,w83,w0,w1],[w15,w3,w4,w2,w0,w203,w1],[w15,w3,w4,w2,w0,w8,w1],[w15,w3,w4,w2,w0,w1],[w15,w3,w4,w2,w0,w1,w53],[w15,w3,w4,w2,w0,w1,w9],[w15,w3,w4,w2,w0,w1,w7],[w15,w3,w4,w2,w8,w1],[w15,w3,w158,w2,w0,w1],[w217,w3,w4,w2,w0,w1],[w28,w58,w3,w4,w2,w0,w1],[w28,w12,w3,w4,w2,w0,w1],[w28,w10,w3,w2,w0,w1],[w28,w3,w70,w4,w2,w0,w1],[w28,w3,w5,w4,w2,w0,w1],[w28,w3,w5,w2,w0,w1],[w28,w3,w4,w19,w2,w0,w1],[w28,w3,w4,w2,w0,w8,w1],[w20,w3,w4,w2,w0,w1],[w20,w3,w4,w2,w0,w1,w9],[w296,w3,w4,w2,w0,w1],[w48,w12,w3,w4,w2,w0,w1],[w48,w10,w3,w2,w0,w1],[w48,w23,w4,w2,w0,w1],[w48,w3,w5,w2,w0,w1],[w48,w3,w4,w2,w0,w8,w1],[w48,w3,w4,w2,w0,w1,w9],[w48,w3,w4,w2,w0,w1,w7],[w221,w3,w4,w2,w0,w1],[w222,w3,w4,w2,w0,w1],[w58,w41,w3,w4,w2,w0,w1],[w58,w3,w4,w2,w0,w8,w1],[w58,w3,w4,w2,w0,w1,w9],[w58,w3,w4,w2,w0,w1,w7],[w223,w3,w2,w0,w1],[w12,w41,w3,w4,w2,w0,w1],[w12,w10,w3,w2,w0,w1],[w12,w23,w3,w4,w2,w0,w1],[w12,w97,w3,w4,w2,w0,w1],[w12,w21,w3,w4,w2,w0,w1],[w12,w3,w5,w2,w0,w1],[w12,w3,w4,w19,w2,w1],[w12,w3,w4,w55,w2,w0,w1],[w12,w3,w4,w2,w162,w0,w1],[w12,w3,w4,w2,w0,w8,w1],[w12,w3,w4,w2,w0,w1],[w12,w3,w4,w2,w0,w1,w36],[w12,w3,w4,w2,w0,w1,w9],[w12,w3,w4,w2,w0,w1,w7],[w12,w3,w4,w0,w8,w1],[w302,w3,w4,w2,w0,w1],[w41,w10,w3,w2,w0,w1],[w41,w3,w70,w4,w2,w0,w1],[w41,w3,w5,w4,w2,w0,w1],[w41,w3,w5,w2,w0,w1],[w41,w3,w4,w19,w2,w0,w1],[w41,w3,w4,w2,w0,w8,w1],[w14,w3,w4,w2,w0,w1],[w14,w3,w4,w2,w0,w1,w7],[w310,w3,w4,w19,w2,w0,w1],[w180,w3,w4,w2,w0,w1],[w61,w3,w5,w2,w0,w1],[w61,w3,w4,w2,w0,w1],[w312,w3,w4,w2,w0,w1],[w228,w3,w4,w2,w0,w1],[w13,w3,w5,w2,w0,w1],[w13,w3,w5,w0,w1],[w13,w3,w4,w2,w0,w1],[w13,w3,w4,w0,w1],[w10,w23,w3,w2,w0,w1],[w10,w38,w3,w2,w0,w1],[w10,w21,w3,w2,w0,w1],[w10,w3,w19,w2,w0,w1],[w10,w3,w55,w2,w0,w1],[w10,w3,w2,w83,w0,w1],[w10,w3,w2,w0,w8,w1],[w10,w3,w2,w0,w1,w9],[w10,w3,w2,w0,w1,w7],[w320,w3,w4,w2,w0,w1],[w62,w3,w2,w0,w8,w1],[w46,w3,w2,w0,w1,w7],[w326,w3,w5,w2,w0,w1],[w327,w3,w4,w2,w0,w1],[w182,w3,w4,w2,w0,w1],[w183,w38,w3,w4,w2,w0,w1],[w183,w3,w4,w2,w0,w1],[w185,w3,w4,w2,w0,w1],[w59,w4,w2,w0,w8,w1],[w29,w4,w2,w0,w1,w7],[w104,w23,w3,w4,w2,w0,w1],[w104,w3,w4,w2,w0,w1],[w133,w3,w4,w2,w0,w1],[w81,w3,w4,w2,w0,w1],[w42,w23,w4,w2,w0,w1],[w42,w21,w4,w2,w0,w1],[w42,w3,w4,w2,w0,w8,w1],[w42,w3,w4,w2,w0,w1,w9],[w42,w3,w4,w2,w0,w1,w7],[w353,w3,w4,w2,w0,w1],[w23,w38,w4,w2,w0,w1],[w23,w3,w5,w2,w0,w1],[w23,w3,w4,w2,w0,w56,w1],[w23,w3,w4,w2,w0,w8,w1],[w23,w3,w4,w2,w0,w1,w9],[w23,w3,w4,w2,w0,w1,w7],[w68,w3,w4,w2,w0,w1],[w68,w4,w2,w0,w1],[w97,w3,w4,w2,w0,w1],[w243,w3,w4,w2,w0,w1],[w38,w21,w4,w2,w0,w1],[w38,w3,w5,w2,w0,w1],[w38,w3,w4,w2,w100,w0,w1],[w38,w3,w4,w2,w0,w8,w1],[w38,w3,w4,w2,w0,w1,w9],[w38,w3,w4,w2,w0,w1,w7],[w190,w3,w4,w2,w0,w1],[w245,w3,w4,w2,w0,w1],[w359,w3,w4,w2,w0,w1],[w18,w3,w4,w2,w0,w8,w1],[w18,w3,w4,w2,w0,w1],[w18,w4,w2,w0,w8,w1],[w18,w4,w2,w0,w1],[w21,w3,w5,w2,w0,w1],[w21,w3,w4,w19,w2,w0,w1],[w21,w3,w4,w2,w0,w8,w1],[w21,w3,w4,w2,w0,w9],[w21,w3,w4,w2,w0,w7],[w153,w3,w4,w2,w0,w1],[w248,w3,w4,w2,w0,w1],[w191,w3,w4,w2,w0,w1],[w69,w3,w4,w2,w0,w1],[w69,w3,w4,w2,w0,w1,w9],[w16,w3,w4,w2,w0,w1],[w16,w3,w4,w2,w0,w1,w7],[w16,w4,w2,w0,w1],[w16,w4,w2,w0,w1,w7],[w3,w70,w4,w2,w0,w8,w1],[w3,w70,w4,w2,w0,w1,w9],[w3,w70,w4,w2,w0,w1,w7],[w3,w5,w4,w55,w2,w0,w1],[w3,w5,w4,w2,w0,w8,w1],[w3,w5,w4,w2,w0,w1,w9],[w3,w5,w4,w2,w0,w1,w7],[w3,w5,w19,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 1059) (nx := s16_x_6) (decHints s16_P 14174 [0x28b0e102983df0e1,0x12734df1123b00e1,0xe1226e17117b1241,0xf22fb1e1b1f1228,0x20b83df722722e7c,0x4df2314df0228c6b,0xdf727b22634df283,0xcc27212177522294,0x2280df221210b722,0x71e27251f22fb61f,0xf83df700cca002,0x34df0934df0014df,0x3206b0b0694df005,0x6e01b21b221210b6,0x20e045f2255f8c2,0xf10e42bb54412002,0xe428b34402d83d,0xdf44e54df420e43b,0x42e52251e41e3f74,0xe42243e322c7f31e,0xdf722cca0e20b262,0x14df0228c6b20e83,0xb2794df22034df22,0x2a0b660f22394df0,0x21f0b62252522b7f,0xa7f24243232263f2,0x1e120b1e20b265f2,0x7b113b01e18b0e10,0x151100e1954df101,0x5851e173fee14d6e,0x8ec388781e785858,0x4df87b88804df2b8,0x88588558854df8a5,0x12b83f4d85818177,0x5f88d7f1e8782b18,0x94df882b87858857,0x338754df8b54df8d,0x2bab1b1810b2c388,0x801e80b8ec838080,0xe010e050e083a2f0,0xe0084df2e0c34df7,0xeb1e0a80df88b2f1,0xb8eb00fe0eb0b0b,0xf882b83878581e08,0x4df0b8254df8e94d,0x8c3f0bb3f60f8849,0x2b0802bd3fa80df8,0x3f893f80801e80b8,0x141102e101e180ba,0xe171100e1c54df10,0x1001e77e41e1307f,0x72e040e0a34df8e0,0x72e13e062f2e11e0,0x571413e01e700fe0,0x47b33799445151bb,0x957b77b744557b57,0x99155b0e155bb551,0x70e54d95eaf5d8f5,0x5990b71fd2f0e959,0x171bb0b700190b99,0x7b77b7077b099005,0xb50b19700777b670,0xe0df510b5b0e175b,0x767b7cc90b9950ba,0x90b90b04f14f9979,0x100e10191e1990b9,0xe171102e102e100e,0xe194e1bb116f0df8,0x77f7f66fb3e131f6,0xb1210e7a5f2e708f,0x330564251517b57,0xe5110e502204554,0xe51155a0f5b511bb,0xe59955e8f0b59dc0,0xf24f5b80df0e5660,0xaa55b5f0e5cdcdc5,0x702e700e7071e979,0x9a0f5b4e950e900e,0x77b6e7cc2e9daf3e,0xf370df80f0e77b7,0xdfaae5f80f370df8,0x1d5faaf5f18f370,0x7b122f17becf7b0,0xdf048840330ebeb0,0x5bb5ad1550c0fe12,0xdcc1f15b5b0e138f,0x6f0b64f0b16f955,0x55ebf7fadade2f99,0xdf560df32ff2feb,0x34f26fb5f5c1f556,0x451e71e959d5f36f,0x3e9bb50e91e74577,0x70e90bf994d2e95b,0x777b577b0e575575,0xc0df7d57da60df55,0x46fa60df7da60dfb,0x1a0fbd0134f548f5,0xfbd31cbcb105ba0f,0xfbd013bd73f14a2d,0x10e5b0bdb1f1ba2d,0xba0f5ba0f15b8d5b,0xba0fa0f5b0e1a0f5,0xd5b15b66f1a0fcb5,0xbcb15b31f18d5b18,0x2fc5f81f6afcb1e5,0x6fcb71f58fd0fcb3,0x8fcb04f76f44fcb4,0x6e1d23dfae191e11,0xf11bb3e1511f23df,0xe166f8e197e17f0d,0x7578f75e2f57af53,0x2e101e10e796f1e,0xb3df0e15b3df0e1,0x1b1100e13c3df101,0x4b6e120f1120f8e1,0x4f98f42f3e18d5e1,0xbd2f54f9af4bf2f2,0x4fb8fa8f4bbc0df4,0x103305fbe5f4b1,0x45540051517b57b,0x1bb551550fbb14df,0x15b10e5fbfb1e515,0xad0e5cdcd6af42f5,0x5baf599551bf0b59,0x84033066f5fb6f1e,0x7b27b1c2f1022048,0xaf557b274df7b121,0xc5151cd0df166dc7,0x70df170df6556bbd,0xb15b1a6f181f98f1,0x70df170dfa0f86f5,0x6fc1fadc1f5baf51,0xbf8f0ba9aa5548fc,0x87b8747b3371e9a0,0x5141957b77b77b47,0x77b7b7bb0b718158,0xbb0b5151719950e9,0x10b190b0b9d0f9af,0xfaf90b0b3e95995b,0x7b09959eb0df0b0b,0x727b2707b77b707,0xb7121525001977b,0x710e970e9767b7bb,0xb944fa8fbb0b5151,0xf0b5b10b10b190b0,0xc0df50b590b0b9a0,0x7b70e90b3e90b99e,0xb747b577b7b457b7,0xb4dbb0b755457b77,0x574d0e578f55757b,0x557558af7508f74d,0x54f2c52c43f5bb4d,0xb0b2c58f43f2c43f,0x26f5c6f55b43f0b5,0x28f0bf8f0bc8f0e9,0x7b77b070e9db0df,0x7b7b77ba077b77b7,0x7bbccbb0b750b070,0xcca7cca7a96f7a7a,0xc5a750b88f7aa5f7,0xb8f5c15f5c15f5cc,0xb0baaf5c76f15faa,0x6fa0f68f5b15f0b5,0xbf8f0bcaf36faab,0xb30b0400e95af56f,0xb49975574430308,0xf0ba9f0b4433b9f3,0x8b330131b193721d,0xb930329f0990033,0xb9930e93933c339,0x421e06b1df31e09,0x400ca1df31e0fb05,0x8b030131b132e04,0xe04af30930b9033e,0x9ae072e093e03034,0x901e91e08b09001e,0x40f3e07b77b72e0,0x4df81e0e63df05be,0xdf25e0c24df400c9,0x174df074df1e0c74,0xf0df1b11b14bf130,0x8b4c7e04c4c01bb,0xb0b90031e030060e,0x94df80b499755790,0x54df0bd24df40b8d,0x38304093054df0bd,0x10b10b98b0b0b080,0xb09939ecababec1b,0xb0e93998b0b30300,0x70a0392bf00b090,0xe0b24df0b34df0e,0x90154df0e0694df,0xb0b98b0b1e0321e,0x8c1b0b1b10b10b19,0xb0b98b0b3e095e0,0x90991e03bf30b39,0x8b8c04fe0f63df4e,0x1e011f5c11f5c1e0,0x9f11f0b0bef0df5c,0x19f1e08cde08c000,0x50e0900af0df0b0b,0x784df2e047e010e0,0xfe01e51e01e41e0,0x7f0b0b0041e01e40,0x70b7b7000b40b44,0x51df60b09900b6b,0x30b755790b000b0b,0xbdbf621df0b43c3,0x1dfd6f90b99440b,0x75124990b0e90b91,0x1551125454481df,0x775775022055055b,0x54554221df3c70e3,0x1df71e575797795,0x6b6b300470e55bf4,0x30330131b1003434,0xf33c7557ab302203,0x3c90b0b9334334d1,0x4c22df102df463e3,0x4f12df0440430545,0x90e494f1e31e5840,0x4f4384f345490b0b,0xe4e52df944eb2e49,0x498989989988e452,0x41e51e41e3989849,0xe3031e41e339f31e,0x3d92df0e35b0e302,0xc3300e3ca2df301e,0xff6f7e3d1f9e3e,0xcb71f00fcb00f5bf,0xb101df07fcbcb7e3,0x310034345b73004c,0x338b3301133bb5,0x35337303d13df033,0x7969f7b21df74334,0x3c3357753350e397,0x54943df7500471e3,0x5b01155bb5510054,0xc337577505a05505,0x571e597795545543,0x31b170e5f6f17f57,0x3434be3df3c30041,0x38b338b3300300,0x757ab303d93df033,0x3f33c433c3c333c5,0x3e390b0b93344332,0x34b1e33c34b0e33c,0x9bf0310c1b31b0c1,0xb4b303ce3f3b93df,0xfc7f34c3df79f034,0x3c9d3dfe1f52f003,0x17f30c0c33ce6f0c,0xd2f0c4b0c401df0c,0xbf33cabf611df34b,0x9f34b3c99f4b0e37,0x4be1f52f4b384f38,0x44bd6fa4f4b4b39f,0xfd44df0e40430545,0xf1e4d44df004e54d,0xe4303f1e31e5e44d,0x40b0b90b0b944eb6,0x44df423e43434545,0xe5f54df40d44df4d,0x42e313f27f3379f1,0x490b0b90b0b4466e,0xdf40220440430545,0x211df584f64dfe64,0xf3389f432e5311df,0xf494f0e42e337fbb,0x1490b0b94460e494,0xe400e4340410e454,0x394400e4e54df401,0xf31e41e91e51e41e,0x542e97e41e91e3d1,0x4f54df4944343454,0x352f1e59559e44df,0xe94991e41e39339,0x76bf0b0bcbf90b0b,0x20b09900b6b070ba,0xbf44df00b2794df,0xb0b42460f20b0049,0x58bf0b70b9084df0,0x3c0b907fa4f50b57,0x90b930b30b3b4f0b,0x59f0b49f40b40b49,0xe452e40b1e90b0e9,0x5882e51e41e33b9a,0x3e43882e3e1f31e4,0xe07b7074f88c4f9,0x20e05062e010e05,0x7e41df71e06b070e,0x70e0977907b41df,0x1df6070e060e0770,0x20e04062e060508b,0x9063e06b060767b7,0x931df1e06090b0b,0xae1df90062e060e,0xe09009292ae072e,0xfe0a7a72e0909292,0x550e170505560101,0xe70cf77488413311,0x77907607b7076b00,0x70dff70df62f0e79,0x70cf7b31dfc31dff,0xe0c92df0e05b8e07,0x8c2e030e05a2df0,0xdff60df041df01fe,0x60df61e0f60dfb31,0xdf141df61e0604ff,0xdf76010cb3e06101,0x5ac5117117070933,0x4b2f923df4133115,0x7b7076b00e71cf77,0x97790077151df670,0xdf77ac0e762f7ac7,0x1df441df250df250,0x70e0570771cf704,0xe0c63df70e06065e,0x1e0241df7f41df73,0xe072e0771e09779,0xe06b3df8e010e01b,0xf1e077f2e0fa3df0,0xdfc31dfe60df441d,0xdf60e0e60df00e60,0x31df01fe0614fe60,0xb3e06d6fa41df609,0xe0c34df62e060504,0x6b600677b763e060,0xb0b0090b0b9be0,0xe046067e0606060e,0x2f67b76641df6760,0xb0b91e00b0b9e06,0x4082e0605060e09,0xdf670620d64df60e,0xb67e062f67b76741,0xb0b960e061e06006,0x4df8e010e050e090,0x7b71e092e040e0c3,0xe900fe01e91e07b7,0x4ab330b755793e01,0x24df40b8e94df80b,0x60f80b04090b99a,0xb70b9f74df0b0b08,0xb0141dfa41df7b70,0x990b1e90b0e96b00,0x9a31df0b600b00b0,0x99006062e070600b,0x7b70be9f0b790b0b,0xb0b96b0b9e062f0b,0xe0e31df0b0b2cf90,0xe0c63df2e0990991,0xa0cfa1cf1e03b9c,0x341dfa22941dfa1e,0xf22d41df1e06bce0,0x330655c2f900f31d,0xdf22966022040840,0xf625f66161df6061,0x6561df66ddddc51d,0xfb51df6dd66661df,0x6886851df0e6861d,0x51df624cf0b26226,0x3600b1650b5610b4,0xbc34df640b0630b,0x640be54df600b460,0xddd51df60f4cf0b0,0x1df25fe51df25fdd,0x625f66f51df25f65,0x51dfdd261df60b0b,0xd66461df361dfdd7,0x61df60b0b6a51dfd,0xa61df0b6851df667,0xb3cf0b6951df60b,0x320753dfa2551df6,0x94df82604df0224c,0x521216262522522f,0x22b22121222b8dc2,0x6270e280e28e61df,0x8b0e102853df0e12,0x12512ad113b00e12,0x22ae1226e1911271,0x7858582251e1f9f1,0xd53dfa00dc500272,0x203006b80004df00,0x1b21b2212160603,0x262621e02004c26e,0x320c53dfa22dc50e,0xa4df82504df0224c,0x76260f22894df220,0xb222b8a67b2a2272,0x71df22b22171df22,0xdf622991e280e280,0xe128b0e1020e1451,0x27112dc124113b00,0x8e151151229e1911,0x7272e42241e13122,0xe0422122bb2210e2,0xf5222a1df0223320,0x226260e24422da1d,0x22b0f5b201122bb5,0x520e07260e20010,0x5202980df2256b65,0xe06b06b0e0505620,0xf522dfeb0548841,0xdf0e022e01050ebc,0xf7fad0050e070971,0xfb0f20fb0f051e0,0x6a2df571df320e02,0x25b5b23471dff9f2,0xcb6b1f23b2df6cb,0xb0f0b0f0b0f108da,0x1b0f60b0fb0f0110,0x8da105b05b200a1a,0xf671df60220631f1,0x3e08b0100202065b,0x72e101032e12e01,0x1e7ee0b0f2e07ee,0x21120e01003b012e,0x712112010643df1,0xe14e01e703fe07ce,0xdf1127b3df1128d0,0x2ec3df1121b12ba3,0x2001e10011004b11,0x1100e120f110101,0xf6022010108d1011,0xe020206401df771d,0x124f3df1128b0e10,0x1271121b123f3df1,0x12001e100110071,0x101101100e171101,0x1e7022010108d0e0,0xfb1e0306b0e02020,0xe14dffb054554ad0,0xb500500150e0bcfb,0x570a71df0e026e0f,0xe1643df1100af0e0,0x12ad513f3df0e130,0xe1011717150e1251,0x2471df1e10101555,0xdf2e122757502202,0x121124f3df0e17a4,0x103e171715145151,0x1df110100e17ad1e,0x20e01e702201e257,0xdf8225f3df0224c3,0x211e2624df422f94,0xe06262bb2212252,0x6b66bb2522121052,0x5b0f25b02120226b,0xc31e72627220e020,0x5548846f3dfab73e,0x82a84df871729779,0x74d7564df664df71,0xdf515108f1e74d55,0x755b05b0671df771,0x6b20e05520200e75,0xd34df27f3df0228c,0x2294df71e2524df2,0x922122522122992,0x22121a5f1e70720e,0x25b02120e022bb25,0x371df22520afb0f,0xf1123b3e1000e207,0x71125b1231127a4d,0x7116b0e129e17112,0xb226b1e18d1226e1,0x1001e12e02722e76,0x11510040e17b0e,0x1001e10090e190e1,0x117b1007b0e17b0e,0x10101090e190e100,0x1df01010d71df0e0,0x81df901e90fbf7,0x17b07b17b1011099,0x81df06b06b091910,0xdf09090e71df0e01,0xdf901e90c71df281,0x21e08b21e0990381,0x6b300f1f00a0504,0x20121b26060e0440,0x5e026262023e08b0,0x921e08b22e02002,0x1e06b06b04b0070a,0xb020121b299006b6,0xe0232681df21e08,0x6b66080e024e0a6,0x844b4b6755798606,0x661b1b6196693348,0x81df260ab6033011,0x6363367d63300627,0xb360404b36755763,0x669334330e430306,0x630308b330311b19,0x5033636302202e3,0x6b4006b80067f00a,0x160608b21e0323e0,0x8b29e01b21b2212,0xab7557262621e020,0xb93348849d3dfab,0xb0806b86b0ab090b,0x11b12c2c6b364df6,0x63633030ec33ab1b,0x7f0070a03320200e,0x6b0b1e06b06b07,0xa602921e0321e099,0x8b29e01b21b22121,0x2020e0581df22320,0x9224222af2242200,0xdf02240f6b2072a2,0x227c1df61e2003c1,0x1df0223320a25299,0x4422ea1dfacf221a,0x20e0226b6ba60022,0x62df0460200881df,0x4043e06b04054541,0x22e05050eb4622df,0x504554609a1df0e0,0xe031e0981df4e05,0x5cf0646cf433f04,0x62df302df44881df,0x1e40e0400e401e43,0x1df0433f41e05050,0x51e40330a81df0b8,0xdf01e4303040401e,0xb005252562df0191,0x7fe06262033f1e06,0x62df64be05b5f560,0xdf34490f34454546,0x562e5946480e4532,0x40220460330491df,0x3446460e43643554,0xf3325b3327d2df0e,0xdf3324c320e0592d,0x330330cb3324b2,0x3e30330f1f303003,0x3032006c5fa60220,0x25b030e020201e30,0x3010e351130e040,0x73e13df3033e08b,0xe04400fa1df31e03,0xfb00330e036057f2,0xdc050032e04af305,0xe06b0501bb525112,0x2e02075543df5053,0x60e00e560a0e0405,0xdf651120a0054e05,0x55bb550e15452593,0xe51155e0f5b50e1,0x569955763df6596,0x5fb5502204554033,0xdf665c80df560e56,0x31b1665560e56360,0x8b028b030e04c031,0x504b30a3df3032e0,0x1df32e00c03300fb,0x60ba1df0e044000b,0x3032e06b3006b300,0x21ba1209cf003030,0xdf2b1df991df1a1b,0xf1af20e09a4df3a3,0x6c7f2fc3df64b267,0x30ca30291dfa04b,0xfa91df0624fa6022,0x1df03307cf300a1d,0x981df01af20060c9,0xf0d4f2063d91df30,0x344144254122931d,0xf442fe3df420e08b,0x330ee3df4420f3d,0x4403401e502201e4,0x4200303030e0f1f0,0x131b120201e4040,0x31e0402814df030e,0xfb509369033e08b0,0x2e044001b1df32e0,0x42421e030e032e03,0x2420403b041e0400,0x67b709fe01e59e04,0xd64df063e06b0607,0x1df0fb5050966906,0xe060048a1df7e0c7,0x45454007a1df6022,0x4ee3df344aa4df34,0x426442f74df6460e,0x6430e5271df62e54,0x202e4060e430303,0xdf0224c3205253e2,0x25522562620e0fe3,0xaf234352522591df,0x3230291f20323221,0x626260e033f04404,0x3440014425412262,0x4c420e03b040428b,0x3309442f74df442,0x4403401e502201e4,0x4200303030e0f1f0,0x44545420201e4040,0xe40f3df344ba4df3,0x33e5964644244260,0x401e460e43030364,0xc34454540e202022,0xb480e41f3df344e,0x3e5064df164df494,0xf0e430303d91df43,0xa24420206460e46c,0x2f3df0228c6b2072,0x9922394df0b1e200,0x2a92242260f22422,0x6b52522791df2aa6,0xf20e022d4f29cf6b,0x405cf20323025a1d,0x91df2f81df2242,0x4242000e207a1df6,0x2423b4c422e42442,0x3e5228cf51e41e34,0xe3224a1df30e4344,0x44226261e433f443,0xc420e43b34454425,0xa4df442ba4df4424,0x3442e52251e43e3a,0x42443e322f1f30e4,0x4541426261e46b0e,0x44c44e044340010e,0x4033090e490e4004,0x4403401e905501e,0x400909030e07b1df,0x2f0e0909092e4004,0xf015510e0902308,0xef1df882f41e0304,0x70a1e082f3482f8,0x40f09082f2e06b0e,0xf0e040f0e080f80f,0x2df0eb0082f1e040,0xb06b0c02df55eb86,0x70a1e0eb48841e06,0xd5feb90eb0e022e0,0x1d00eb00881df3e0,0x5bacb2fd2df40fcb,0x2dfcb32492dfa5b2,0x1e08ccb23cbcb27a,0xf040f040f9c040fa,0x6040f1d04b40f040,0xacb60220a9ca9ccb,0x6cbcb60220618fcb,0xe01551cb00cb200,0xf1e0902a93df072f,0x3df2b72f41e03040,0xa1e072f4472f2b99,0x2e06b0e080f80f07,0x72f4e040f09072f,0xb0e08c04b11b1b10,0x93df30e08b028b06,0x6ba007a1e04b34bc,0xdf6c1df1e080f4b0,0xc1dffb1df008c1,0xe06b06b090e04b2e,0x4b060e06b0e040f2,0x4b4b1a1b21ba1200,0xf4b4b2ca4df4a3df,0xb29a3df4b4b28b3d,0x1ca1c01ca1e077f4,0x6e5f4ba4b60220a,0xdb1df02c1df1c1df,0x4b00cb40f0eb1df,0xb20064b4b6022060,0x306b0fb55fb4b004,0x14df4e34df0bc1e0,0x5fbc07a1e0bc4bca,0xc1df90bc0e026e0f,0xc320a25200bc1e05,0xa4df822ae3df0224,0xf2241e2324df4220,0x2700e54df2292260,0x226b6ba67b2a227,0x40f26b024c1df2,0x6020220e0205c1df,0x5a122551df622992,0xb38e1df10f021a52,0x3b0cd1dfbd1df328,0xfd1df9291e1df42,0x74df69260f7e1df2,0xfa10fa2d1df0642f,0x6a22aacc1dfa3d1d,0xdb0dfeb0dfa4d1df,0xfdc1df10f7d1df6,0x10f229d1df8d1df1,0x1df62bf10f60d1df,0xdfec1df25e1df2fd,0xf2666bf4e1df6fc1,0xb75572a31df66e1d,0xbdd1df3ec39e1dfa,0x40b98848847e3dfa,0xf5d1df0254dfbcf9,0xd1dfa75fa6d1df28,0x2f10fed1df1d1dfa,0x674f60e1df8810fa,0x7e1df82bcf0b0b0e,0x10074f6bfa3f893f,0x1e090e073e0dc7e0,0xfe01e11e0ad2e1,0x1815880011e08585,0x8558088083044008,0xe18855815858008,0x58478dcf84488183,0x5854842b0f1df584,0x3310341f141f2b01,0xda2df00f015b5b2b,0x2df9ccb1000ff9f1,0x38d5b1cb9c73f15b,0x1f41f30e11e341f1,0x5b35b2b3141f9c34,0x2b35b15b15b15b13,0x1f1df9c2b32b32b3,0x45e13b0e19cb31df,0x1fe146e151152e1,0xe101e11e75e41e13,0xe15c3df1011b1102,0x14b0e10d3df0e100,0xf0c1e18dde120f7e,0x1df0c0f1df0c3f1d,0x1df5f1df1c1c0c4f,0x5280880830441cc3,0x5881215280015082,0x5851818145845858,0x83181812b3f1df58,0x1df87440e845441f,0x85850e8583844865,0x1815881819988558,0x8518181554584988,0x8531812b4f1df585,0x1df887f1df0e8454,0x220a7076b07744cc,0xf512152517197790,0x517177cc0e75344d,0xf180df180df5cc51,0x1df15c71f1df5f1d,0x8441f2f1df31316f,0x1e10cf1e70cf7784,0x10140e150e102e10,0x6e190e190e100e15,0x9f1df6e195e15114,0xe03e9459454541e1,0x40e150e1001e12,0x90e150e1001151,0x1100110042e10011,0x1df0e01010100e15,0x70545404501010af,0x3898808038808070,0x8833883830e84438,0x8338011881b58199,0xc4408df1df088008,0xfc33fc43847d7d3f,0xe06b80e030303484,0x381e0321e030e030,0x1b8518181303030,0x1e040e03385e040e,0x438388751df882f4,0x998833883830e84,0x2c3ab98808038808,0xab33ab438451812c,0xe84348338308080,0xe070a044dc1df080,0x321e0900b2e06b0,0x15c5c8c03144df1e,0x1bbf1df5151cf1df,0x38c6e08c0e08c0e0,0xe082f082f0e08484,0xf0e03b0403b01010,0x5041513b03b0ea4d,0x9404ff1df0919101,0x852df88080909094,0x82b8387858988080,0x9988732dfeb88448,0x2dfa02df88ad588,0xdf022df80880830b,0xcf34feb440088922,0xb8e0eb48464842bf,0x3e04c00192df0e05,0x303fe0cb0e06b2df,0xf0e0d60df0032b2b,0x60df32fd60df402d,0xf1e02b32b3032e0d,0x115585118dc4912d,0x23df70e4802df133,0xdf0440430847b2fb,0x33eb4722df404122,0x2df43e2f55ac0e45,0x902df44802df4370,0xa33df5e050e05504,0x8843e070b33df0e0,0xeb22f822dfeb1e04,0x51e038fad008800,0x693dfeba12df010,0x5b5b11550e1eb0eb,0x3dfeb112df955661,0x330adeb99ebeb86,0x22df222dfeb04884,0xeb51edb5500ebeba,0x5ebfd402df3af5eb,0xb312dfeb212df656,0x67f7e010e01b0e0e,0x1e04b0e01d3df3e0,0xf0f1dfe50df702df,0xfe50df3af1e0e50d,0x81df00fe0e50dff2,0xf84fc12dfb12df09,0x1e49e04003bce0fc,0x1e51e41e04be01e5,0x46f64df4322df1e3,0xb43045549ebeb90e,0xdf0443b12df40406,0xdfeb0e4648404422,0xb062e0707b044d12,0xeb0e0eb2e0084dfe,0x6b6b0006feb5ccf5,0x80a81df0084845e0,0x43e0a33df056e08,0xfa88802df60774df,0xad8588e02df8d02d,0x8633f040e06b89e0,0x8851df8eb440894f,0x3e04c7e010e050e0,0x48841e090e0084df,0x401fe05ad5eb1e0,0xb33df0f4f2e08484,0xeb0eb5e0774df2e0,0xf5412df16f112df9,0x84880b81df7e0522,0x882b83878585e084,0x9988494df0b8844,0x2df98808060f8808,0x512df26f212df890,0x802bc12df82b588,0x4d12dfeb46cf4843,0xdf8ec1df080800e8,0xe022e070a044fc1,0xfe34dff34df0900b,0x2df36f312df0c60d,0xc0f5712df812df61,0x6b6b7e0ad602df5,0xb0eb0e0848405cf0,0x2dfa9e03b4cee0e,0x6c1fa6502dfa22f,0x6261e033f3e06b8e,0xe03b0e010e050e02,0x93e040e04c2e08b2,0xe050045541e090e0,0x94940400fe01e90,0x603cb690f2b0392e,0xfcbcb5b68d5b0ecb,0x6eccb2b092dff82d,0xf1e306cb6ea2df60,0xf1e390f9c390f90,0xcb6390f1d34b90f9,0xecb6bd669c32b2b3,0xcb2b332b363646f0,0xb112b1e511e6cb33,0x93df042b0330ec42,0xe484554550e402b8,0xfc0e43942b42b460,0x14b0e1b4b1442b43,0x4b8914dffc4b0081,0xb368b34b006004b9,0x93df4b0ab4b004b8,0x5733004b4b2a3dfe,0x667d4bfc1c2d1c57,0x2df4fc8832df8fc4,0xc90ffc94b4b93313,0xb690f90f366390ff,0x4b4b164b34b364b4,0x3df14b4b1b620f1b,0x4b4b65a3df4b0663,0xf4b6069d3df4b4b0,0x4b64b60e3df6c3d,0x1c2d1c4b4b6aa3df,0x2d661c2d1c2d1cfc,0x2dffc6bc0df0e4b6,0xdff22dffc432df33,0x4b4b6cb90f90f032,0x1e4b6fcf66232df6,0xdf5bc2e51e64b39f,0xc064df4bc0330733,0x550e40bcc14df04b,0xe43232df4334554,0x844bc0e46494bc48,0x833df533df88dc58,0x82894df280880830,0x2860f28008424df0,0x58878744c34df889,0xf82b662b848f67b8,0xe846490f8388632d,0x1df6889984464840,0x1642df5859d18895,0xd52df802b3832b08,0x2df989752df0860f,0x8084df952df98045,0xf9d2b2b442df4eb0,0xf9d742df9d88542d,0xf9d842dfeb9d371d,0xf2b882beb5afec0d,0x581df2be42dfd42d,0x2b3bf2bebe32df2b,0xf81dfb52df8452df,0x9fc52df8eb8091df,0x31dfa52dfeb859f4,0x2206b6b07aa7ebe,0x4df552df900b9022,0xa42df56f942df403,0xd51f9db42dfc42df,0xf42df242df342df9,0xfaf0df052dff32df,0x2b252df352df152d,0x2042df142df2b45f,0x52df28552df0b0b2,0xfeb652df65f2a7fd,0x1dfe31df0eebf31d,0x784df0bc1e01e5f3,0x46e0550554e01e4,0x4e0440e040e0bc2e,0x40e11b0e1001e1,0x90e190e100111b1,0x111b101b2e100110,0xf0e010101092e10,0xfbb62df0110110a,0xe0990c62df901e9,0x11b1001b0e11b3e1,0x1001b0e11b0e1001,0xb110011001e10101,0x72df172df1100e11,0xf01010b0f100e102,0x62df1c0291dfd62d,0x1c0f62df01ce6fe,0x11b0e13b0102e12e,0x170e10011510040e,0x1e10100e10090e,0xb0f100e17110011,0xf01010b0f0e01011,0xe070701e70fb072d,0x40e150e1001e12,0x90e150e1001151,0x1e1011042e10011,0x41f0e0100e10511,0x1707054540450101,0xe0443b4001144541,0x490e40044264df44,0x150411411011090e,0xe03b040040091910,0x4572df403b03b030,0x1b1b11909092e404,0xe03b882df3b111b3,0x300f1f367fa72df2,0xe3f32d3dfb72df4b,0xb1b1101104b772df,0xb11b1011b01b3111,0x82df882df3b3b001,0x3b03b033b03b009,0x7cf3e72dfa72df0,0x82dfc72df972df30,0x32dff22df7bf30,0x1b1b1db1df0d72df,0xe72df03b982df3b1,0x5ff72df672df07cf,0x1011b00110872df8,0xb03b04af3b01b11b,0x411eb1df0182df03,0x40443b440011445,0xf0e400444c42e03b,0x5411011090e4184d,0xb400515101504411,0xe03b00e4004af43,0x4482df4003b03b03,0xdf0e4682df0e4004,0x1fb1df0382df0132,0xdf03b044af3b0145,0x82df4582df404482,0x3b05151015001102,0x2df03b03b04af0e0,0x3100e3010c1df078,0x313e30e12e310e31,0xdffa2df33010e38d,0x331c82df00e31cb2,0x3135b3cb3317b2df,0x18d5b15bd82df10e,0xf9c5e35b66f18d5b,0xbfe09c041dfe82d,0xe030e08a2df0e08d,0x82df1cb0e08b2df3,0x2df12e05b08da1ad,0x92df9c1e08da1a29,0xe0f1d011e09cf6f3,0xf15b8d5b1cb105b,0xd60e1e0f5be0f5be,0x318dcb1cb65be0f1,0x6013cbcb19a2dfcb,0x15b5b606cb10b2df,0xd5b16292df15b15b,0x2df5b6cb1cb5b5b8,0x92dfcb6402df6699,0xb66b92df66cb6cba,0xaf1df05b0efe0c,0xaf00f992df1e01e3,0x9b2df3e030000f6,0x31e01e32e030cb0e,0x8b303fa4df0e304e,0x9f1df35b6e34b5e3,0x6cbcb600f669c3e3,0x3300e32b2df301e3,0xfe01e61e3cb3e3cb,0x5b0e0bd9cbd9c09,0xe0e71df0d71df08d,0x1b2df0e06cbcb63,0xcb2e06cbcb63e03,0x4c4c04ca2e0cb0,0xdf4c2b67f4c03003,0xc604c4c09a4df8a4,0xf02d50df2032ba34,0xf792df692dfad50d,0xdf5baf9f25b2892d,0x32030681fa68da82,0x62020332632b32e0,0xb2a51df6bb2df2cb,0xec1e3ecec3ecec3c,0xccb3ecec39d3dfec,0x2b3ec2b03ec2b03e,0x671dff0f392df32b,0xd0ff0fa92dfcbf0f,0xbe92dff92dfcb58f,0x2b35bf0f73f2b5b2,0xb2bcb2b33cb332b3,0xfcb141dfab2df0ec,0xf02bbb2df2b0aa2d,0x8ca00e30d1df1d1d,0x7f8c08c08c08c8c0,0xa4df0e8c608c8c07,0xf1dfae82dfca4dfd,0x44fab92df60220a1,0xf2a2df0a2dfa676f,0xdf5bab1f25b21a2d,0xfab2df602208db82,0x2bb2df233a2df607,0xcb00e32dff32df3,0xe053e0cbcb2cb20,0xe0044df2e08b5e01,0xb11e0991e094e040,0x3b4e091911e01b11,0xa394e01e94e094e0,0x224c336b886b34c3,0x3b004df4c2b67f6b,0xdfaa22a3883634c3,0x5b26c2df5c2df4c2,0xdf2c2df5bae61df2,0x8326b33686fa63c2,0x2633283836b6b86b,0xf68c2df27c2df626,0x8caa6b071df2b51d,0x6b228c6b8c6b8c6b,0xf0e8c60b8c0b677f,0xf1dfacc2df3b014d,0xb0bdc2df6a22aa2,0xf0d2dfec2dfa668f,0xdf5ba61f25b2fc2d,0xb66b226bac2dfbc2,0x2d2df231d2df60b0,0xb6b6042df142df32,0xb0bcbcb2cb26b0bc,0x3b111b61b1b116b6,0xb69b3df4b4b63b4b,0xb677f600793df4b4,0x1601b11b10113e04,0x3b03b3b06111b110,0xb004b3b00cb3b03b,0x60064b4b606603,0xe08b5e010e050e06,0x284df3e040e04c2,0xe050041511e090e,0xae03b3e06b005151,0x454111e02b42b404,0x40e101443400e14,0xe491e400e4464df4,0x141141130e131991,0x199199155156e2df,0x19133137e2df1414,0x151e1dc052e98e49,0x75757e06b0501bb,0x151e17073e054e01,0x114454113e0510e0,0xe03b040448b34400,0x384df0e400444c42,0x50411411011090e4,0x2df0440340515101,0x4400303030e08e,0x10e050e070a01e4,0x94e040e0244df8e,0x1e07b17b11e0991e,0xe0ee2df4e0919101,0x94e01e90e0fe2df8,0xcaa2255885dc52b5,0xdcdc5853df753dfd,0xdf35f5835f85dc65,0x82df2b222f2df1f2,0x24f2df3f2df1b2ba,0xdf2c2df5b2b1b25b,0xdf556bf0df2b63c2,0xdfad8502df8525f2,0xb626265528585502,0x7b2c51df66f2df27,0xa22accaccaccacca,0x3dfccacc60bcc0b6,0xf01faf2df983dfb8,0xf2dfbf2df01fbf1d,0xf2df6b82df01f22c,0x1bef2df609f0b0bd,0x1b25b2ff2df003df,0xfac2dfbc2df5b01f,0xb0b6602df22103d,0xf52403df25203df6,0xb303df6242df342d,0x7b7b27b2341df0b7,0x1903df341df62f0b,0x111e42e15151e1dc,0xdf001410110111e7,0x3e140e17171e1903,0x50e07744333e155,0xf3e040e04c8e010e,0x41511e090e0484d,0xc82df9e05151011e,0xf0074a03df4045e0,0x114454110e0b03d,0x42e03b040443b440,0x84df0e40044764df,0x411411011090e45,0x440044005151015,0xdf403b03b030e03b,0xf03df01e4044013,0x8b5e08b11e051e07,0xf4e040e0444df2e0,0x991e0594df684d,0x1b11b113df10e05b,0x17213df10012e05b,0xf8e03b3e05b005b7,0x69f313df70e0413d,0x6e137e18b1e11e07,0xdf113ae1711113df,0x670df30e175e1023,0x1e11e75e31e136e1,0xe170e1213dfde18b,0xf1172e1123df113e,0x3dffb3e1e0f5e1e0,0x2e7b13df77dbfba1,0xdf81e0300e7c13df,0xdf0e0013df4001a4,0xb21e0413df0e0994,0x74df05b513df1e05,0x13df100330e05608,0xdca13dfbbdc51519,0x3008b4c7e04c4c0,0x37d51dff13df731e,0xdf7864df74884553,0x805b870709779313,0xd3353355b613df70,0x1517177b13df0e74,0x30ecababecbb4d5,0xdf0f13df00e73733,0x544df0e070332d1,0x1e090e074e0f03df,0xe075b713df1e05b2,0x177c13df7700cc70,0x8c8e08cbbcc51517,0xe0442df3f13df38b,0x73e047e011e07070,0x1e11e01e11e090e0,0xdf1e11e01e400fe0,0x743df0e1bb7e1853,0x53e1e23df6e176e1,0xf51e1d82df9e1711,0x1e12e7575ac5223d,0xc3df1011b1102e10,0xe13d3df0e100e17,0x1120f6e120f5e14b,0x423df31e138e120f,0xc1c3523df3702df3,0x4e11c441df623df1,0x3df1903df121e14,0xe153e140e1717109,0xe4333e1333e10e53,0x20440430843e7113,0x974df4adc03df402,0xf15223df0e453364,0xf437af1e5151323d,0xe3131723df13423d,0x4802df4802df0e40,0x4847e51dfc23df74,0x3df4964df0e4343,0x337b7b490e470e4a,0x585178f71e570e45,0x31313523df435181,0x23df7470e4902df4,0x443d1dfb2fc23dfa,0x94df270a7076b077,0x1719779b03df072a,0xe03df7121f84df27,0xcc0e7cc7cc7d03df,0xf5cc51517196f1e7,0xdf623df080df080d,0x3131823df15c7e82,0x2df4c23df43cc2df,0x1e11cf1e71cf7754,0x140e17b0e102e10,0x190e190e100e17b1,0xe17b0e17b0e17b8e,0xdf6e190e190e17b0,0x2df5533df51e1f82,0x7b17b17b2e15e9a0,0x192f192f191917b1,0x92df92f192f633df,0xf833df733df91910,0x12e05e9b02df491d,0x10040e1ad0e1001e,0x10090e170e100115,0x11000e1ad11001,0xf0e01010100e1711,0x5a33df01010192d,0x1e12e070707575,0x111b10040e130e1,0x100110090e170e10,0xe17110011000e131,0x1030e0101101100,0xf1e170701e303301,0xae170e1bbde1983d,0x3e1843df0e16e2df,0x66fb3e1292df6e17,0x43df2e7243df77db,0xab3df8e01000e73,0x4d3df3e08e2df0e,0x1020f2e13e04b0e,0x3df1cee020f2e12e,0x57e012e01c17f44,0xa3e1a1e17070e045,0x201e7de0710e01bb,0xf60a0550e04082e0,0xa5151a10e05a223d,0x1e05006ba7e066bb,0x4ab331e7f51dfa75,0xdf87070977955488,0x3df803df7080d84,0x243df77574d54d77,0x43dfbb4d51517177,0x75755b05b0392df4,0xa0a2e02055a0a00e,0x7a77ba090e072e0,0x1517177343df770e,0xf5a5a06ba7e0bba5,0x1e1007070e0742d,0x10140e17b0e102e1,0xe190e1910100e17b,0xdf6e195e17b117b6,0x9c02dfaafb1e1492,0xe1510102e101e15e,0xe150e100e1510140,0x8e155e151146e190,0x545454541e1592df,0x1b0e1001e12e01e7,0xe100118b10040e1,0x1b2e100110090e17,0x101072e10111b10,0xe70aa010106b0e01,0x408403302270701,0x13df6c2fa60e5022,0x22aa88323dfa2ba9,0xdfa6dca5121dc25a,0xd1a1a1aa0d0d6cd0,0xd02dfa5a54c2dfa0,0x101e17061dfa755a,0xc1014101dc0e102e,0x8e190e170e100e1d,0xc0e1dc0e1dc0e1dc,0x92df8e170e170e1d,0x7575d02df5a51e16,0x323dfa2ba813df2e,0xa6bbdcdcaa22aa88,0xdf0d2b80d82b6e7f,0x92df2b22d43dfc43,0xd2053dff43df12b7,0xc2df5c2df0d2b120,0x3df153df64bf2b66,0x2df88cf2453df35,0xdf86f02dfe02df8f,0x6268cf591df28211,0x2161df6b53df2762,0x3df1dc1553df2e17,0x10d10d17171dc165,0x1892df0d10de43df,0xdf753df253df710d,0xdf953df7e02df591,0x7741dfa53df77311,0xbb3df0e102e101e1,0xc3df11017e2df0e1,0x1ee2df01e11e3df8,0x9e14b1120fce11b1,0x63af66f53df3e1cb,0xdf664b64b063df4b,0x103305fb4b66163,0x4005151644df5fb0,0xfb550fbd14df0455,0x5b15fb0e5fb51515,0xbcfd992dff53df51,0x55963dfbc59eb0e5,0xc6bc363df1e56599,0x94df26048840330d,0xdf26161fe2df062b,0xf557f2df66121d74,0xb651516166dca13d,0x6660df660df5665b,0x60dfe0f65b161616,0x56663df6eb656566,0x1e966b63df669665,0xf753e940e942e94d,0x3df71e54d575b13d,0x2f0e575574d57524,0x2c02f063df2c52c0,0xc5b02f2ca92df02f,0x2df5663df55b02f2,0xfa63df563df0e921,0xd1df5d1dfb3fb63d,0x902e900e909cc994,0xc13df7603df9900e,0x6343df7a7a7cca7a,0xc5a756e53df7cca7,0xf5c12f5c12f5cbbc,0x5cb92df12f66163d,0xdf5b12f65b6263df,0x2df66363dfe0fdc2,0xdf6b63df6463df31,0xe12e00e9842df942,0x40e1744df0e1001,0x90e170e10011510,0x110011001e100110,0x2df0e01010100e17,0xf701e706601010c9,0x102e101e1770c63d,0x100e1510140e150e,0x152e148e190e150e,0x4541e1d92df9e151,0x1e12e01e75545545,0x1b10040e11b0e100,0x110090e170e10011,0xe17110011001e100,0xf0e010110e0f100,0xfbe63df0110110e,0x1e1770f63df701e7,0x10140e190e102e10,0xe170e100e1a64df,0xe17114d5e14d5e19,0x5773df51e1e92df9,0x337882e7575512df,0x2df7b64df74884ab,0x4d70e594457997de,0x14d858af1e74d788,0xdf1f92df573df518,0xf0e7575060df1060,0xd1dfc3f873df673d,0xdf0e102e101e1556,0x100e1910140e1844,0xc0e1cc8e1910170e,0x170e1cc0e1cc0e1c,0xfb1e10a2df6e170e,0x7a0225e7612dfaa,0x900779970220a7a7,0x7a227a7a7a7a75a7,0xc27788f0e7e53df7,0x1a15c7aacca7121c,0xdfaafbec2dfa7c1a,0x3df2e1a1e7a77a42,0xc1783df13e2df158,0x73df17c17c17171c,0x717c11a2df7c17cb,0xf791df883df183df,0xf778bfa83df7712d,0xa7a7a7a77e9fb83d,0x795f77e53df7a227,0xdf7c973dfbbcccca,0x2c73dfa73df7ccf1,0xbd73df72a2df7c2,0xdf1e73df7ef0df0b,0xc7c127c2f73df083,0x283dffc2df0d2df7,0x3df70b0b7812df22,0x7f2c83df2383df48,0x83df7b42dfc42dfb,0xb77272941df0b76,0x12b10550941dfe9f,0x2b2e06b40e00e515,0x337e040602b06b,0xb261df2b72f41e04,0xe48451515545542,0x90f2b4940b42b42b,0xe42b430303ab0e43,0x47d1df02b02b42b0,0x1973df15c5c07a04,0xe06b0e05af2df515,0xe0094df21e0900b2,0xe08c01e2df2e2df1,0x72f0e02b42b438c9,0xc331c57570072f0,0x4df3ed04036311b1,0x24df3ed0e43030a4,0x3094b4b93344339,0x363e38b330308b33,0x3f93df00e34b360e,0x72df50334b34b30,0x11b1c43df106ba00,0x4c81e01b1f2df1b,0x4df0330e0482df40,0x6b6b006b6b0060a7,0x6b1e08b21e04c2e0,0x4b31e0300606b08b,0x57574b361df1a3df,0x11b12c2cabececab,0x83a4df8ab4abab1b,0x90b0b933682df4ab,0xb080e84df8ab0ab0,0xbecabad2dfbd2dfa,0xc4becec3abec3eca,0xb08bec30ab04babe,0xe4b34b38bec30a,0x7a0338d1df01a3df,0xf15c5c011f06ba00,0xbbf2df1b11b1a73d,0x5a4dfb44df1e01,0xb2e0782df382df,0x6b040fed2df090e,0x60e06b0e08c2e06b,0xcf08b6b1e08b21e0,0xe0d42df31a3df39,0xc300101b6e04b04b,0x2f0cf53df1e030c0,0xdf3e0f1f05fe00c4,0xe07a3df04b0e08d3,0xf00232df36a3df32,0xe08a3d]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1:=[[w3,w5,w55,w2,w0,w1],[w3,w5,w2,w6,w0,w1],[w3,w5,w2,w83,w0,w1],[w3,w5,w2,w0,w8,w1],[w3,w5,w2,w0,w1],[w3,w5,w2,w0,w1,w22],[w3,w5,w2,w0,w1,w9],[w3,w5,w2,w0,w1,w7],[w3,w5,w6,w0,w1],[w3,w193,w2,w0,w1],[w3,w82,w2,w0,w1],[w3,w90,w2,w0,w1],[w3,w40,w4,w2,w0,w8,w1],[w3,w40,w2,w0,w8,w1],[w3,w40,w2,w0,w1],[w3,w95,w4,w2,w0,w8,w1],[w3,w95,w4,w2,w0,w7],[w3,w251,w4,w2,w0,w1,w9],[w3,w26,w4,w2,w0,w1,w7],[w3,w26,w2,w0,w1],[w3,w26,w2,w0,w1,w7],[w3,w4,w19,w2,w0,w8,w1],[w3,w4,w19,w2,w0,w1],[w3,w4,w19,w2,w0,w1,w73],[w3,w4,w19,w2,w0,w1,w9],[w3,w4,w19,w2,w0,w1,w7],[w3,w4,w19,w2,w8,w1],[w3,w4,w19,w0,w8,w1],[w3,w4,w159,w2,w0,w1],[w3,w4,w196,w2,w0,w1],[w3,w4,w399,w2,w0,w1],[w3,w4,w86,w2,w0,w1],[w3,w4,w55,w2,w0,w8,w1],[w3,w4,w55,w2,w0,w9],[w3,w4,w160,w2,w0,w1],[w3,w4,w122,w2,w0,w1],[w3,w4,w259,w2,w0,w1],[w3,w4,w33,w2,w0,w1],[w3,w4,w33,w2,w0,w1,w7],[w3,w4,w2,w161,w0,w1],[w3,w4,w2,w79,w0,w1],[w3,w4,w2,w80,w0,w1],[w3,w4,w2,w75,w0,w1],[w3,w4,w2,w261,w0,w1],[w3,w4,w2,w60,w0,w1],[w3,w4,w2,w408,w0,w1],[w3,w4,w2,w413,w0,w1],[w3,w4,w2,w139,w0,w1],[w3,w4,w2,w100,w0,w1],[w3,w4,w2,w201,w0,w1],[w3,w4,w2,w6,w0,w1],[w3,w4,w2,w163,w0,w1],[w3,w4,w2,w83,w0,w8,w1],[w3,w4,w2,w83,w0,w7],[w3,w4,w2,w101,w0,w1],[w3,w4,w2,w164,w0,w1],[w3,w4,w2,w267,w0,w1],[w3,w4,w2,w47,w0,w1],[w3,w4,w2,w47,w0,w1,w9],[w3,w4,w2,w0,w124,w1],[w3,w4,w2,w0,w165,w1],[w3,w4,w2,w0,w50,w1],[w3,w4,w2,w0,w166,w1],[w3,w4,w2,w0,w269,w1],[w3,w4,w2,w0,w30,w1],[w3,w4,w2,w0,w167,w1],[w3,w4,w2,w0,w56,w1],[w3,w4,w2,w0,w57,w1],[w3,w4,w2,w0,w433,w1],[w3,w4,w2,w0,w434,w1],[w3,w4,w2,w0,w102,w8,w1],[w3,w4,w2,w0,w171,w1],[w3,w4,w2,w0,w72,w1],[w3,w4,w2,w0,w8,w1],[w3,w4,w2,w0,w8,w1,w9],[w3,w4,w2,w0,w8,w1,w7],[w3,w4,w2,w0,w8,w1,w31],[w3,w4,w2,w0,w1,w128],[w3,w4,w2,w0,w1,w443],[w3,w4,w2,w0,w1,w53],[w3,w4,w2,w0,w1,w206],[w3,w4,w2,w0,w1,w444],[w3,w4,w2,w0,w1,w36],[w3,w4,w2,w0,w1,w209],[w3,w4,w2,w0,w1,w141],[w3,w4,w2,w0,w1,w210],[w3,w4,w2,w0,w1,w272],[w3,w4,w2,w0,w1,w22],[w3,w4,w2,w0,w1,w73],[w3,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w1,w9,w7],[w3,w4,w2,w0,w1,w9,w31],[w3,w4,w2,w0,w1,w7],[w3,w4,w2,w0,w1,w7,w31],[w3,w4,w2,w0,w1,w31],[w3,w4,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 1059) (nx := s16_x_6) (decHints s16_P 6144 [0x4b1b4b130c1c0c1c,0xc661c30c0c31b31,0xbdb3df4b0364b4b6,0x4b33b4b04b0b4df4,0xdf3edea3dfca3df3,0xf4b364b4b60e3972,0x6064b3ac3df603d1,0xdf4bb12df3634b4b,0xb01e64b64b34bda3,0x11b1b110172df113,0x33dfc33df111b1b1,0x9e2df1b1b111b1bd,0x1b11b1011b020f,0x2df882df3b3b003b,0x4c3b0882df3b3b98,0x2e03b3b01b4df3b0,0xfa91df3e3dfeb3df,0xea3dfca3df000a1d,0xf611df4e3dffb3df,0xdf00432df332dfab,0xf1fa91df67feb3,0xd3df0c3df4bcb3df,0xce1df431df331dfd,0xe01c1df01c3df04b,0xf01b0e02d1c2d1c1,0x4b63e0181df01020,0xdf09c3df08fe064b,0xb2e064b4b63e07b1,0xf0d62dfa2e04b004,0xa0220a3f1dfa423d,0x121b2e43dfd43df1,0x98fa620f2f2df1ba,0x2df03e3dfeb3df06,0xd2df4c4c0e72dfa7,0x7d2df6d2df5d2df4,0x207a3df060cc3df0,0x689fdc3df62e01af,0xf24b620201aff1f2,0x1104b2461df6fd3d,0x11b1011b01b11b10,0xb3b03b3b03b3b01b,0xb0f1f67f03b03b08,0x77f04bd1f9d3df4,0x11b01b11b101104b,0x173df111b111b110,0xf1b1b111b1b073df,0xb4df3b3b020f8f2d,0x8c3b00e3b02b4df1,0x4b3b3b4b3b003b00,0xdf4b0c91dfcc3df0,0x3df2b3df4b99f5d3,0xff3fdd3df6d3df1b,0xdf00a32dfb32dfe3,0x7f7d3df004b007d3,0xf70fab0e04b4b007,0xdf70f523dfabe62d,0xdf70f443df70f4f1,0x70f063df4b70f771,0xf1573df4b54f9af,0xdfab1b70f183f1b7,0xfc72dfab4e3dffb3,0xb5d3df4b0eec082d,0xdd3dfad3df0ab4ba,0x3df8d2df9d2df0ab,0x12dfd91dfdc3df6a,0xe1f52f4bda3df4bc,0x4ba41dfbd3df3e4b,0xfd3dfcd3df02c3df,0x2f9d1dfad1df0d3f,0xf0f62dfa0e1fd1f5,0xdf20a5f1dfa623d,0xa163df6260df0226,0xdfc73df1a6b8fa8f,0xcf2df1ba121b2b73,0xf06e3df1c3df020f,0x8c8c0182dfd72d,0x2dfdd2df6007d3df,0x3df0fd2df0e2dfcd,0x4fbd3df60d4f228a,0x3df23b3df4b3df6a,0xe42dff42dfc7f2fd,0xe04b4b24b2004b00,0x33df10272df113b1,0x11b0ae2df1b11be,0x982df3b3b1b11b1,0xb3b02b4df3b04c3b,0x3df00a1df3e3df03,0xe1df531df5e3df2e,0x1102c1df06e3df0d,0x9191011b01b11b10,0xb08b0e03b03b03b0,0x1a1dfae3df03b03,0x4151011090901e9,0x3b403b3b05151015,0xf03b03b08b0e03b0,0x2df41f3df404fe3d,0x103c1df02f3df053,0x171011b01b11b101,0xe03b03b3b03b3b07,0xf5f3df03b03b08b0,0x221df6f3df702a1d,0xa002b50707f3df07,0x1b2b1b11b12b102b,0x332e06b4004c81e0,0x4c2b004c800602b0,0x2b04c2b1e04c22e0,0x2bcf3df31e030060,0x23df02ba02b561df,0xff43df1a0220a887,0xf2df1ba121b2053d,0xdf806a6fa64f2df3,0xc0e067f04c2b0404,0xf0602b08b4c4c2b4,0x862e04a1df20df3d,0x204a1df91f28bbf,0xdf6304df2ff3df62,0x1b10110171df2661,0xb01b11b1011b01b1,0x8b0e03b03b3b03b3,0x91f004df03b03b0,0x2df37f104dfef3df,0x504c1df0204df063,0x1b61b161610b62df,0x72df4006a4df81e0,0xdf61e0e74df25e05,0x1e0608b67e0309c2,0xdf1e096690031e03,0x71e07b77b72e0c62,0xe0df2df7b76d73df,0x4df1e08b8cee06bc,0x5757900052df6670,0x881b11b12c2cab2b,0x40b92bab2bab4884,0x830b0b2bab880e39,0xe2b372f33080ec,0xa007a033ed1df02b,0x1b1e73df15c5c08c,0x4df0e01bef2df1b1,0xe00b4e0472df0c4,0xb4e08c08c036b09,0xf8c8c1e08c2060e0,0x52df21fa04df904d,0x10110e04b04b0e01,0x1b11b1011b01b11b,0xb08b0e03b03b03b0,0x5a1dfe04df03b03,0x4df04bb4ff04df4b,0x3df0a62dfa04b001,0xdf60220a6f1dfa82,0x3df1a6aaf0b0b263,0xf1ba121b2f73df08,0xd04df0ff2df003d,0x8c0e077f0372df,0x602208b0e8c6000b,0x2b04dfc04df60b0b,0xdf352df63f2114df,0xb4b24b2004b00252,0x5055045540551e04,0x7e02e5253df153df,0x20333e031e07a3df,0xdf0162df062df0e0,0x24df42e040460b74,0xc1df0124df040642,0xbc761dff14dfbc5,0x1e51e01e4001054e,0xe0784df3e0406fe0,0x552e01e42e04090,0x9bc0bc5e04ae03e5,0x5445545e03e40e04,0x3036a3df3443344e,0x62df4940b480e430,0xc3e4224df4662df7,0xfd1df0f14df0bc4b,0xf363df0af007a044,0xb5183df283dffbb6,0x8a3df3e05103df5f,0x900b0e02036b7e0,0x124df862df962df,0xe0452df4f14df40e,0x4400330e0bc0bc1,0xe03e588353df51e4,0x303308df3df04042,0x362df262df2e430,0xf8024df1e40e0404,0x22453dfa9e08861d,0xbee05baf565f2df5,0xe0562df462df6e06,0x54141e326261e043,0x4041e91e5453e414,0xe39a3df3433e4043,0xe4e54df401e41e91,0x24df4490e4940400,0x7001054e02e95e43,0xce01e9071e07b77b,0xe0c34df9e0aa3df,0x424df0090e093e04,0x11011092e01e90e0,0x150411411441154,0x40044003b4005151,0x3b03b030e03b0400,0x4df0e400448b42e0,0x1e40446b4090e488,0x540130e1316b06b0,0x643df14114114411,0x156f0df15515515,0x3df1411411440134,0x4040e131313313ba,0xe4984df0e400e4bb,0x4df74e4624df4490,0x576545547b41df52,0x34ff1df404c4302e,0x442e3ef3df63364,0x60e484c22df64022,0xe41e396691e46464,0xf37e45882e52e451,0x2df6e43882e3da3d,0x4d12df2e4e52dff5,0x300e1df88824df94,0x505503e414541403,0x443b4008b434001e,0x30e0fa3df0440340,0xe400444c42e03030,0x440090e4f74df0,0x1060600e4a24df44,0x4114114411541101,0x43b40051510150,0x3b044004400443b4,0xdf42e03b03b030e0,0x90e48b0e40044574,0x24df44044c24df40,0x3e11d0b24df00e4d,0x5151411411441154,0x3b4018b434015151,0x33130b3df1414144,0x4674df4040e13131,0xe491e4bbbb1e400e,0x41e377b7b71e47b4,0x434045e53e414541,0x1e45e33b3df33e40,0x4784df0e400e4940,0x4df2e4234df44940,0xc2cf034dfbc0e433,0xffbcaf463dfa7a7b,0x3df5fb5383df483d,0xdf4b3df6b06b0520,0x904df19f704df3a2,0xf355f3b04dfc04df,0x900b902202231d2d,0x2852dfa52df552df,0x434df2134df0b0b2,0xfbcf24df552df424,0xd41df2cf0ebcd41d,0x117b5118d23df3e1,0x151517b45115897b,0x32b0138015181515,0x4a2df2b12b5b3df1,0x7b8585850e1712b1,0xb1df7b7b807b87b5,0x7b798bb7b5845083,0xf11311811011077b,0x51b1158133df033d,0x11b1011b0bb4e2df,0x3b3b003b003b001b,0xb090f0e03b043b00,0xdf3c94df81e03b03,0x8b9f3d94df830ca1,0x1df4b1dfc74df800,0xf0988b1d3843005b,0x3df02b2b01d0b34d,0xf1233dff50df8892,0xdf1858433df333d,0xf60660bb5e2df5f5,0xb06b806ae0dff50d,0x3df032b0038006b2,0x602b05a2df0e06b,0x1dfe94df8600682e,0x600464c8008dbf62,0x160609847f660f84,0x514501581151183e,0x3801511811515151,0x2b12b7b3df132b01,0xf850e1712b16a2df,0x585858da1df5f94d,0x84df89708bbfb580,0xdfd34df798c9ffba,0x1131181101107e41,0x11b1011b051b1158,0x3b3b003b003b001b,0x3b06b0e03b043b00,0x38306b36b81e03b0,0xb896b008b6b38008,0xb76b06b098d9f6b6,0x858177b788777b72,0xdaf1e97b77b757b1,0xbef1df88993df2b9,0xc93df32b083802b2,0xdf2b681df2b8b3df,0xf8a14df9981e97a2,0x8998ea1dfacf0a4d,0x1df60f80a14df989,0x908499899082af1e,0x50e03131031e01e,0x32e01b11b1013e01,0xe034e03b0e08b7e0,0xe01e30e031e04033,0x5515e090e0b84df3,0x51013e01050e0551,0xe051e040509fe051,0x90e0c84df3e01e50,0x11331183110112e0,0x1015034311588b5b,0xb3b003b003b00515,0xb05b0e03b043b003,0xdf31a4df81e03b03,0xf5b5b80083830fa1,0xebf5b5b897009b1d,0x11011070544df098,0x3df11dc5118e23df,0xdc451158853df55,0x6b506b805151015,0xe0ab3df032b00380,0x582e0702b08a2df0,0x700454c800858500,0x98231dffbd84df89,0x1581151183e170a0,0x1518191915151451,0x2bbb3df132b01380,0x50e191919a2df2b1,0x4df80fb989899858,0x9989908ab1dffbd7,0x81104c113b02e984,0xdff33df111b3111b,0xbbe2df51b1158043,0x3b001b11b1011b0b,0x3b004c4c3b3b000e,0xc0e03b04c43b001e,0xc82e03b3b04c3b04,0x8924df3000b1df34,0x832df823f33a4df,0xf89944df00434c80,0x98731df631dfe84d,0x1106c1df0b44df0,0x51b115811311811,0x3b003b009191011b,0xe03b043b003b3b00,0x81e03b3b093b0ec0,0x989901b1df36a4df,0xfbb1dfe74df80098,0x909849989900cb1d,0x1df0f71dfdc05090,0xbe07b67b76767028,0xdf63e060e04806b6,0x9669006060208b1,0xf0081df2e0a7a71e,0xa22683df72e0381d,0xf5e06b03fe0303df,0x52df22f24df07a1d,0xae1dfbe1df2e06,0xe01050e045541e09,0x4c07fe05eaf5eb3,0xeb4e44df4043e04,0x4df0090e0084df3e,0x50e01b11b14e0f4,0x1b13e0b71df010bb,0xb0e08bae06b001b1,0x40374df0e06b7e03,0xd721df054df1d3e0,0xf0e091e08b8b4e01,0x17bf23df15e0154d,0x4e09010050e07b7b,0x7fe07b7177b1001,0x77b7b73e040474df,0x7b0e091e0bbbb4e0,0x7f1df53fa23df5e0,0x3fbc3e01050e053f,0xe040907fe0bcfaf5,0x254dfbc0e0454df1,0xe0784df3e0bccbf,0xf57570e0554df009,0xf53f673dfc8f563d,0x2c3df3ab3ab53fd7,0xe84846b06b0aa2df,0x80ebcc4fbc824df0,0xaf4e1dfbcf940b98,0x654df8354df0b0b2,0xa2e1c4fcbfbcf080,0xa125211a12211a1,0x960df1960df17171,0x2df960df223c3df1,0xb37b02323b7b01ba,0xf22b14df717b18b7,0xdf7b427b247be12d,0x7b2711277b7b7b22,0x1e092bb6520727b6,0xb1001054e01b11b1,0x8e08b4e03bce0611,0xfd54df60040c74df,0x33e0694df2e06a9,0xa4554533d13df90e,0xd8f565512521a522,0x24c3dfd93df43345,0x3df08e3dfca2df32,0xbdb2df3302323b9e,0x12df42244329f368,0xf40f12df424c244f,0x794df2644264f54d,0x7f660f2062051df6,0x15122115152e1924,0xdf5151510512521,0xf1225c3df1155186,0x323b501da2df860d,0x571860df18b53502,0x123e5425200e5252,0x2251df5529526271,0x31e011e031311e09,0xe03bee0611b10010,0x3004033e033e08b4,0xa7a7a790e037e01e,0x5a125217a72277a7,0xf50f893df90bf1e9,0xa3dfe93df50fdf1d,0x1df220e3df6c3df2,0xce3dfea2df50f78,0xf350f02323bde3df,0xf2c14df1e98beb2d,0xf922df022df2894d,0x752df4260f20c14d,0x92921e921e9852df,0xb11b11e04209920e,0x171001051e011e01,0xdf3e08b4e03bce07,0x4df700405b3e0994,0xe05b7e07b21df86,0x4151dc0e1023df19,0xf11dc5122743df11,0xc051252853df653d,0xdf3157f0df1dc51d,0x7c3df1870df41870,0x1cb2dffa2df33232,0xdf3302323b8f3df0,0xdf4224431318bfb2,0x122df424c244122,0x4df2711274964df4,0x84df2972151df6a9,0x1123df192351df6f,0x2843df11a1a1cc0e,0x83df783df11cca12,0x1991991cc0a12529,0xdf8c3df1105f105f,0x10b2df05f1221e3,0xf305f02323b9f3df,0x2d14df91918b0c2d,0xa22df222df2b94df,0xdf42d74df24724df,0x991121e9e22dfd22,0x11e09209920e9292,0x51001053e0500415,0x45e08b4e03bee051,0xe0642b400404c1e0,0x1b11e090e0094df7,0x9191001054e01b1,0x74df8e08b4e03bce,0x90e095e01e90040e,0x67675f61df5690e0,0x306697f97f7b67b7,0xd66ff3df6cf3df30,0x40e6024df7c2df61,0x22662020886eb048,0x26c64df60e247f66,0x77b07b887072b099,0xb801e957b1858170,0xf0e09c3df06b2b06,0x9032b0038001b2d,0x98992e08a1df8009,0x48a1df004c80098,0x453379849980e909,0xa43df17552527455,0xf2df551252b43df,0xdff93df43341e9bb,0xaf3df2b2df322ac3,0xdf3302323bbf3df0,0x2df422441e98b1c2,0x40422df424c24442,0x920e929299442949,0x220488403309209,0x1252853df753df1a,0x6b805dc56bbdc55,0xdf004c0e067f06b4,0x8b4c3300323b004,0x284842e042040303,0x47f660f296202044,0xf4d8588953df8792,0x8588773dfc6f663d,0x4df82b2bdc3df2b,0x24df43080ec83881,0xf80440e84640e842,0x9985e1df8202454d,0xf8290e8a61df0b88,0xdf27a24498208060,0x3df2aa6cc2a22a53,0x20226b6bdc252288,0x20e08c26b02204df,0x124df4c2302e04df,0x2822234df240e020,0x2991e206022b52df,0x260f2290e23cf0b2,0x22b53df2a0092242,0x93df2aa66f2df2a,0xdf22b222b8dc2522,0xf208c2df22b22304,0x280e284c2302414d,0x25e1df1e2b52df28,0x90e24cf0b2c64df6,0x171171717172e126,0x70df19701971171,0xdf16ec3df1070df1,0x370171713b2df070,0x522df66e14df3701,0xf1e747a84df742e7,0xe177075701e7294d,0x101601b11b101100,0x561150b116110b1,0xb006b0e03b03b03b,0xb3b003b3b003b003,0xb0b4660b0b606603,0x6b0b0932df640b6,0xe08b60030b006b6,0x43df4554533e13df,0xe8f0b5763df65655,0xdf43345510b55165,0x4b2df363fc3df0a3,0x643300b330630b36,0xb446440b44622df4,0xb394df0b6960490,0xb60f0b067c1df6,0x1551552e10e42af6,0x5119511511511515,0x970df0d3df151519,0x117115b2df970df1,0xe548e5350135017,0xe17500e5051e7554,0x11011b0313101100,0xb0531133111b110b,0x3b0030e03b03b03,0x3b3b003b3b003b0,0xb03340e344e3033,0x9c1df300330082f0,0xf4fb23df06b6b1e0,0x971dff4f0f4fdcf,0xeb64f0b0b863dfeb,0x5f4f10b50b1d63df,0xf0e01d3df06b06b0,0xb006b000b006b2d,0xa1df774df036b003,0xfeb0b494df0beb09,0xf40b60f0b4eb732d,0xb000b00852df952d,0x111e09eb0090b00e,0x10715b705b717710,0x11978b7117711771,0x3b03b3b05b3b0797,0xb003b003b005b0e0,0xf874df03b3b003b3,0x7077475b742e7057,0xe10e077005b70070,0x1151151151514152,0x3d3df14131951195,0x330131317b2df313,0x722df4974df43301,0xe797449744744744,0xe17707f84df702,0x71cc70cc71771011,0x83df711771177110,0xf06b06b079711979,0x7008b2df0e04d3d,0xe70aa03700370070,0x7007747d84df742,0x111e09700970070,0x1151151101504151,0x43b0ec3b0551155,0x3b003b00ec0e03b,0x42b03b3b003b3b0,0xb4490b442b440b44,0x4df0b0072f00b092,0xe0ac1dfbc1df0009,0x1011b01b11b10111,0xdf373df111b110b1,0x9f2df51b1150b273,0x3b03b3b08c3b0bb,0x4b3b003b3b008c0e,0xf04b3b3b001e3b00,0xb0b4b0ba1dfa74d,0xbe84df0b4e24df4b,0xb00c32dfd32df40,0xe094b0090b004b00,0xa71df5045540331,0xdf51bf0b5963dfbc,0x40305510b551473,0x3009b2df0e08d3df,0x74df033003300300,0x90b44bc440b4404b,0xb00bc000b009bc44,0x8453370e09bc0090,0x581794d1e9575748,0x39d3dfab48845518,0x3083802b1e9ec3ab,0x3e98984494484843,0xe1df0860f80254df,0x7a70b70b90e42af4,0xdf4d0b575a83df0b,0xb00b00b9ab2dfbd3,0xb30b3f04df0bab6,0x34df0b40e90b99ec,0x90b99c52df0b8483,0x1df0b202554df0b0,0x84df0e0b90b0e96e,0x63df00842460f287,0x3df87a88873df0ba,0xb2bcd3df4d858829,0x388514df82b2b882,0xdfc52df3e80b8ec8,0xe1df828654df8354,0x1df80b80b84e1df7,0x220a7a707a0088a6,0xdfb83df179cc1e90,0x6b0bbcc5a1252983,0x9008c0e077f06b0,0xb00323b014df0090,0x4df1e902208b8c36,0xdfa52df4260f2403,0xe09929200900852,0xdf2a22c83df2a0b6,0xcc2a22393df27403,0x114df2a04df0b622,0x14df202d2df22b22,0xdf2134df8c26b026,0xa52dfd52df282434,0xb20b6e1df3e20b22,0x2baf13df4223cf20,0xdf6a22aa88c23dfa,0x3df1a6f8f0b0bb63,0x3df5a1252193df49,0xf1a3df2b882bbb50,0xb6bb2df2b22fd3d,0x2323b714df02b60b,0xf14df8b3d2df32b0,0xdf852df880b86822,0xe1df2af220b26d52,0x4c113b04cf47f0b7,0xe2df1b11b143df10,0xb3b01b11b1011b0c,0xb04c0e03b04c3b03,0xb1df4c03b3b04c3,0xdffbf4a4df2a4df0,0x8c1df05a4df0ee1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := (s16_d_7_0 ++ s16_d_7_1)
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append s16_l_7_0 s16_l_7_1)
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 352 = s16_d_7.length := by decide +kernel
def s16_d_8:=[[w11,w3,w4,w2,w0,w1],[w64,w3,w4,w2,w0,w1],[w17,w3,w4,w2,w0,w1],[w27,w3,w4,w2,w0,w1],[w32,w3,w4,w2,w0,w1],[w65,w3,w4,w2,w0,w1],[w15,w3,w4,w2,w0,w1],[w28,w3,w4,w2,w0,w1],[w48,w3,w4,w2,w0,w1],[w58,w3,w4,w2,w0,w1],[w12,w3,w4,w2,w0,w1],[w41,w3,w4,w2,w0,w1],[w10,w3,w2,w0,w1],[w42,w3,w4,w2,w0,w1],[w23,w3,w4,w2,w0,w1],[w38,w3,w4,w2,w0,w1],[w21,w3,w4,w2,w0,w1],[w3,w70,w4,w2,w0,w1],[w3,w5,w4,w2,w0,w1],[w3,w5,w2,w0,w1],[w3,w95,w4,w2,w0,w1],[w3,w4,w19,w2,w0,w1],[w3,w4,w55,w2,w0,w1],[w3,w4,w2,w83,w0,w1],[w3,w4,w2,w0,w8,w1],[w3,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 352) (nx := s16_x_7) (decHints s16_P 1966 [0x13b18b18b13b1991,0x7b55f17b1df7b21f,0xbc1df7b63f14b1df,0xbbbb78c1df7bc0f1,0xbb1bbbb1bbb3f2e1,0xbb9bb791bb83f1bb,0xa0fc3f1a0f1a0f19,0x91a0fa0f1b2fa0f1,0x993fd7f85fd3fa0f,0x3f9a3f975f22fe3f,0xb13b0a2f973f95ff,0x3b3b0181df13b0b,0xdf3b3b08b1df3b3b,0x3b0cc1df03b03b1,0x101108b3b3b7c1df,0x911b1011b01b11b,0xb0e03b03b3b08b3b,0x90c2fd2f092e3b08,0x90f7f14f09e7f04f,0xdf5bb4bb521f471f,0x43b38b48b33b4081,0xf4dc1df28f31f499,0xfe2f6c1dfeb0df61,0x55453318f9e1dff2,0x4975f595a5f5e5f4,0x3b5f3db0dff5f433,0x5f434f49e7f39d5f,0xf9924f9f2fe2f94c,0xbb62f63f0908f38,0x3b0f71dfbc0dfbb,0xc0df31f03b08b08b,0x1df5afb7f09b1dfe,0xce1dfd0f81f9902b,0xf36f62f46f06b6b0,0x3f62f9006f62f062,0xf0e048f06b06b097,0x9016f56f0906b0c1,0x9d0f81f90908f6af,0xaf13b1bb42f1926f,0x1f3b9af18b18b8bb,0x6f1ab1dfb8f78f1f,0x7910ebbfa1df54f8,0x188f197c0f1dd1df,0xbb42f1bb1bb1bb0e,0x1b0f1783f1bb712e,0xafb0f1b0f98f1b0f,0x96fa6fa8f71b0f18,0x6f77a5faaf7cd0df,0xf13b0bb13b0706fb,0xb0491df3b3b0571d,0x1df3b3b0bb1df3b3,0xd1df3b3b08b3b0ea,0xb11b1011093b3b0e,0x3b01b11b1011b01,0x3b08b3b03b03b03b,0xbfc8f0dafd8f03b0,0x4eaf0c6f0fafb5f0,0x4471df5bb4bb578f,0xbf38b48b8b94f33b,0xfacf19f4a91df3b4,0x1df949d1df84fd6,0x9101df61f4fd1df4,0x6f53bf45545332bf,0xaf345d7f5af0df59,0xf309fbf0df4af434,0x2f3ef0df7f0df3da,0xf64f84fd6f19f43c,0xf6f0df46bf4f8f1b,0xbb0e9e8f16f74f29,0xb8b993b9371df0e9,0xdf0e9991df3b1e98,0x1df99ca1df0e9cb1,0xb77b77b77b70e9ce,0xbf9a2f1e97b77b77,0x7ff6f40f49f40f7,0xf1e9e6f40feaf40f,0x959fe8f17f69f971,0x13b1bb03f1926f6e,0xbf1bbbb53b18b18b,0xb1df586f1ec1df58,0x19555f10e1df591e,0x151bbbb5bb503f2e,0x1f5141f41f151515,0x11df41f141f79f14,0x59bf589f57141f16,0x3b0736f99f775d1f,0xb1e3b04cf13b0bb1,0xdf03b0fc1df03b08,0x3b01e1df3b3b0db1,0x311b108b113b093b,0x2e3b01b11b1011b0,0x8b3b08b0e03b08b,0xf327f303abf03b3b,0xad8bf049f013f0e1,0x3b03cf621dfbb0bb,0xfebfb9f3b08b08b0,0x23f90acfc4f09d1d,0x6b09b21dfb7f0bcf,0xad0ad9bfadb4f06b,0x93fad721df0cd0df,0xf0e0cbf06b06b0ad,0xfb9fc4f06b06b037,0x9fa9ff8f1bf64feb,0x959f0d9f0bbfc5fc,0x61df47f1e9bbbb1e,0xdf993b0e98b93b9a,0xdf0e90d1df0e99e1,0x77b77b77b70e9da1,0xf9a3f1e97b77b77b,0x1df90fe1f90f431d,0x90ffaf90f631df53,0xfbf731df1e9331df,0xe924f2e9bbf6f0df,0xcf3e8b491df9e8b2,0xd641df8d611df8d1,0xb2f8d741df8d8af8,0xf7f0dfb41dfe9f8d,0x1dfd5f2cf941df37,0xfc1fd41dfa41df33,0xb3b03b3b08b3b1e6,0xb51df3b3b0fb1df3,0x1df03b01d1df03b0,0x93b3b02af3b3b0c5,0x51df13b03b13b8b1,0x8f1bbbb0bbbb1bbd,0x3b0bb717e51df108,0x8b0e03b03b3b08b,0x702bff51df03b03b,0x161df0718f061df,0x8b18b13b1bb03f17,0xdf261df1bbbb43b1,0x51df78f12d1df561,0xf14e1df791a51df9,0x5bb0e1d51df19721,0x61df1bb403f1bbbb,0x15b3f1bb51bb5153,0xdf1670df41670df3,0xdf431311cf313461,0x774761df4b4f4661,0xbb42f1746f861df,0x61df03b08b08b03b,0xf8bf00c1dff61df2,0x90bbbb0551df451d,0x1109763f05e1df7,0x2f12ebb1bb361df1,0x6b0bb717f9f1bb04,0x41df0e0e61df06b0,0x3bf071df0706b06,0x271df07e5f171df7,0xb1918b13b1bb9170,0x51df9911c1df9913,0x51df9913d1df9913,0x1bb0e1e51df10e96,0xbbbb1bbf9f1bb1bb,0xe0f1e0f10e919bb9,0x1dfe0f1e0fa71df1,0xfb71df991e0f9174,0x99721dfaf0dfc71d,0xe9e71df2e9d71df,0x3b0f31df1bb13b0,0x515101504151011,0x1df03b08b3b43b3b,0x3b3b0251df03b04d,0xb3b3b93b3b06e1df,0x8b0e03b03b43b08,0xdf404881df03b03b,0xa81df0431df4981,0xe31df1bb13b07bf,0xb13b08b18b13b03b,0x1b11b1011b01b11,0xcf2c1df0e3b03b3b,0x441df341df0e3b0c,0x7e1df3b3b08b3b0,0xb3b08b3b3b093b3b,0x8b3b03b08b3b08b3,0x8b3b3b08b3b3b08b,0xfb81df0bf0df5cf0,0xf033f0531dff5f6c,0x61df3b0cf20f3bf6,0xfe61df20f79f20f4,0x20fa71df20f98f20,0x9cf191df3b20fc3f,0xe8b241df141df3b,0xdf151df3b591df3b,0x91dfcbf09f7cff81,0xdf631dfdb0df8cf0,0xb007f48f791df291,0x1103b0c31df1bb13,0x9191011b01b11b10,0x3c1df3b3b03b3b0,0x1df03b0041df3b3b,0x93b3be41df03b05d,0x3b8b0e03b03b03b0,0xf0dfd4f00e3b093b,0x9900a1df901e90e,0xa4f5bb5261df0033,0x1df0a8f504554bb0,0x3b08b03b05d3f5b7,0xe0f81df040308b0,0xf05bf19f43030e9f,0xe1df7a1df90dbfc4,0x5a1df9b31df31f08,0xc4f019f4ba1df57f,0x1df0731df48a1df4,0x9bb994533769f09a,0x1e9575745549452f,0x1df93b98b98b93b4,0x1dfb81df43349422,0x41e9941df3c8f309,0xf9948d1df99432f9,0x9f40b1df40e9231d,0x77b04e9491b1df9a,0x9bb9bb9907b77b70,0x77b090ae0df9caf,0x8b03b06b06b01e9,0x1df0e0291df0903b,0xf97d1df9909090a4,0xe9029f4c1df09039,0x95c1df1e966f901,0xdfdc4c4cf51df0e9,0xc071dfdc89fdc661,0x771df671dfdca6fd,0xf76fbbdc971df0af,0x1dfbb751dfbbdc86,0x4c881dfdc85fdcc7,0xc7cf5cf4c4cabf4c,0xc91dfb41df4cd8f4,0x8f8b4c1afd91df3b,0x4f8bf41df8b4c3b6,0x57f5a1df4cd2f4cd,0xbfb9f84fd6fba1df,0xf0b1dfebfdbfb9fe,0x5bfd6ffbf34fad1d,0x56fbd1df4c1df84f,0xdfcd1df96d1df17f,0x1df97af58f44fee1,0xf4d761df4decec06,0x4daaf4d171df4dd1,0xf922fe3f4dd71df9,0xa7fbb4d281df381d,0x7fec981dfbb4d55f,0xec0bfec8cf6cfec2,0xb1a1df904fec92cf,0xdf8bec3b65f8bec3,0xf9c9f6bfad1df8a1,0xdf3e9f2fe2f91b1d,0xc1dfac1df96afae1,0x7fc7fee1dfbe1df9,0x2fe2f211df311dfb,0xfcc8c8c161dff2f3,0x271dfcc99fcc861d,0xfcce71df9ccb6fcc,0x481df581df995ff3,0x1fbbcc681df781df,0xfbb851dfbbccc0f5,0xdf33f8c13f8ca81d,0x9d41df8cc6f8c791,0xdf9f7f14f8c0a1df,0xb8c91f4a1df3b2a1,0xb051df8b8c3bb1f8,0x9f74fbd1df9a1df8,0x6b1df938fae1df9d,0xfee1dfde1df5b1df,0x9931dfa31df61f45,0xf2e9d0f81f95c1df,0xd0f66f81]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 27 = s16_d_8.length := rfl
def s16_d_9:=[[w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 27) (nx := s16_x_8) (decHints s16_P 42 [0x7fbb83fbb8b8b73f,0xa2fbb45fbbd7fbbb,0xbc7f8b93fbbc0fbb,0x5f8b55f8bb2fa3f8,0x3fc3f8b51f8bb3f7,0xb1ff3fd3f21fa7fe,0x65f61f22f85f63f]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def stop_T : Nat := 1097761190088833020
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,3,19),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[5,4,3,1,2],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[5,4,3,1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[59],[63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [576460752303423488]
def stop_QM : List Nat := [9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1 1 1 2 1 1 stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10:=[[w3,w4,w2,w0,w1,w456]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0xcafe0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17348982883620718595
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 11) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127486__k13

theorem PEqualNP.Outside.V_meta_127486__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348982883620718595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348982883620718595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127486__k13.upper, PEqualNP.Outside.V_meta_127486__k13.lower⟩
