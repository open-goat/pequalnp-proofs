import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128059__k13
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


def w0 : Nat := 0xf0f0f0f0

def w1 : Nat := 0xff00000000

def w2 : Nat := 0xff000000f0

def w3 : Nat := 0x666600006666

def w4 : Nat := 0x777700007070

def w5 : Nat := 0x888800008888

def w6 : Nat := 0x8888aaaaaaaa

def w7 : Nat := 0xaaaa00000000

def w8 : Nat := 0xaaaa0000aaaa

def w9 : Nat := 0xaaaaaaaaaaaa

def w10 : Nat := 0xcccc0000cccc

def w11 : Nat := 0xeeee0000eeee

def w12 : Nat := 0xf0f00000f0f0

def w13 : Nat := 0xf7f70000f0f0

def w14 : Nat := 0xf8f80000f8f8

def w15 : Nat := 0xff000000ff00

def w16 : Nat := 0xff880000ff88

def w17 : Nat := 0xffff00000000

def w18 : Nat := 0xffff0000f0f0

def w19 : Nat := 0x66006600660066

def w20 : Nat := 0x66006666666666

def w21 : Nat := 0x77007700000000

def w22 : Nat := 0x77007700700070

def w23 : Nat := 0xaa00aa00aa00aa

def w24 : Nat := 0xcc00cc00cc00cc

def w25 : Nat := 0xee00ee00ee00ee

def w26 : Nat := 0xee00eeeeeeeeee

def w27 : Nat := 0xff000000ff0000

def w28 : Nat := 0xff00ff00000000

def w29 : Nat := 0x202020202020202

def w30 : Nat := 0x808080808080808

def w31 : Nat := 0xa0a0a0a0a0a0a0a

def w32 : Nat := 0xaaa0aaa0aaa0aaa

def w33 : Nat := 0xace0ace0ace0ace

def w34 : Nat := 0xc0c0c0c0c0c0c0c

def w35 : Nat := 0xcae0cae0cae0cae

def w36 : Nat := 0xccc0ccc0ccc0ccc

def w37 : Nat := 0xe0e0e0e0e0e0e0e

def w38 : Nat := 0xeee0eee0eee0eee

def w39 : Nat := 0xf000f000f000f00

def w40 : Nat := 0x1f001f001f001f00

def w41 : Nat := 0x2222222222222222

def w42 : Nat := 0x22222222aaaaaaaa

def w43 : Nat := 0x222222aa2222aaaa

def w44 : Nat := 0x2222aaaa2222aaaa

def w45 : Nat := 0x2a2a2a2a2a2a2a2a

def w46 : Nat := 0x2f222f222f222f22

def w47 : Nat := 0x3030303030303030

def w48 : Nat := 0x3232323232323232

def w49 : Nat := 0x3300330033003300

def w50 : Nat := 0x3300ff0000000000

def w51 : Nat := 0x3322332233223322

def w52 : Nat := 0x3333000033330000

def w53 : Nat := 0x3333330033330000

def w54 : Nat := 0x3333330033333300

def w55 : Nat := 0x3333333300000000

def w56 : Nat := 0x333333ff00000000

def w57 : Nat := 0x3333777700000000

def w58 : Nat := 0x3333bbbb0000aaaa

def w59 : Nat := 0x3333ffff00000000

def w60 : Nat := 0x3333ffff3030f0f0

def w61 : Nat := 0x3c3c3c3c3c3c3c3c

def w62 : Nat := 0x3f003f003f003f00

def w63 : Nat := 0x3f2a3f2a3f2a3f2a

def w64 : Nat := 0x4444444444444444

def w65 : Nat := 0x44cc44cc44cc44cc

def w66 : Nat := 0x44f444f444f444f4

def w67 : Nat := 0x4c4c4c4c4c4c4c4c

def w68 : Nat := 0x4f444f444f444f44

def w69 : Nat := 0x5050505050505050

def w70 : Nat := 0x54fc54fc54fc54fc

def w71 : Nat := 0x5500550055005500

def w72 : Nat := 0x5555550055550000

def w73 : Nat := 0x5555550055555500

def w74 : Nat := 0x5555555500000000

def w75 : Nat := 0x5d0c5d0c5d0c5d0c

def w76 : Nat := 0x5f4c5f4c5f4c5f4c

def w77 : Nat := 0x6600660066006600

def w78 : Nat := 0x6600660066666666

def w79 : Nat := 0x6666006666660066

def w80 : Nat := 0x6666660066660000

def w81 : Nat := 0x6666660066666600

def w82 : Nat := 0x6666666666666666

def w83 : Nat := 0x7070707070707070

def w84 : Nat := 0x7700770000000000

def w85 : Nat := 0x7700770077007700

def w86 : Nat := 0x7777000077770000

def w87 : Nat := 0x7777000077777070

def w88 : Nat := 0x77770000f7f7f0f0

def w89 : Nat := 0x7777707077777070

def w90 : Nat := 0x7777770000000000

def w91 : Nat := 0x7777770077770000

def w92 : Nat := 0x7777770077777700

def w93 : Nat := 0x7777777700000000

def w94 : Nat := 0x7777777770707070

def w95 : Nat := 0x7777ffff0000f8f8

def w96 : Nat := 0x8080808080808080

def w97 : Nat := 0x80808080f0f0f0f0

def w98 : Nat := 0x88880000ffff0000

def w99 : Nat := 0x88888080fffff0f0

def w100 : Nat := 0x8888880088880000

def w101 : Nat := 0x8888880088888800

def w102 : Nat := 0x88888800f8f8f8f0

def w103 : Nat := 0x8888888800000000

def w104 : Nat := 0x8888888888888888

def w105 : Nat := 0x88888888aaaaaaaa

def w106 : Nat := 0x88888888f8f8f8f8

def w107 : Nat := 0x888888aa888888aa

def w108 : Nat := 0x888888aa8888aaaa

def w109 : Nat := 0x888888ff88888888

def w110 : Nat := 0x888888ff888888f8

def w111 : Nat := 0x8888aaaa8888aaaa

def w112 : Nat := 0x8888f8f88888f8f8

def w113 : Nat := 0x8888ff888888ff88

def w114 : Nat := 0x8888ffff8080f0f0

def w115 : Nat := 0x8888ffff88888888

def w116 : Nat := 0x8888ffff8888f8f8

def w117 : Nat := 0x88cc88cc88cc88cc

def w118 : Nat := 0x88f888f888f888f8

def w119 : Nat := 0x8a8a8a8a8a8a8a8a

def w120 : Nat := 0x8c8c8c8c8c8c8c8c

def w121 : Nat := 0x8f888f888f888f88

def w122 : Nat := 0x9898989898989898

def w123 : Nat := 0xa0a0a0a0a0a0a0a0

def w124 : Nat := 0xa0f0a0f0a0f0a0f0

def w125 : Nat := 0xa2a2a2a2a2a2a2a2

def w126 : Nat := 0xa8a8a8a8a8a8a8a8

def w127 : Nat := 0xa8fca8fca8fca8fc

def w128 : Nat := 0xaa00aa00aa00aa00

def w129 : Nat := 0xaa00aaaaaa00aaaa

def w130 : Nat := 0xaa22aa22aa22aa22

def w131 : Nat := 0xaa88aa88aa88aa88

def w132 : Nat := 0xaaaa0000aaaa0000

def w133 : Nat := 0xaaaa0000aaaaaaaa

def w134 : Nat := 0xaaaa2222aaaa2222

def w135 : Nat := 0xaaaa8888aaaa8888

def w136 : Nat := 0xaaaaaa00aaaa0000

def w137 : Nat := 0xaaaaaa00aaaaaa00

def w138 : Nat := 0xaaaaaaaa00000000

def w139 : Nat := 0xaaaaaaaaaaaaaaaa

def w140 : Nat := 0xaaaaffff00000000

def w141 : Nat := 0xaaaaffffa0a0f0f0

def w142 : Nat := 0xae0cae0cae0cae0c

def w143 : Nat := 0xaeaeaeaeaeaeaeae

def w144 : Nat := 0xaf8caf8caf8caf8c

def w145 : Nat := 0xbbbb3333aaaa0000

def w146 : Nat := 0xbbbbbb00bbbb0000

def w147 : Nat := 0xbbbbbbbb00000000

def w148 : Nat := 0xc0c0c0c0c0c0c0c0

def w149 : Nat := 0xc0ccc0ccc0ccc0cc

def w150 : Nat := 0xc0eac0eac0eac0ea

def w151 : Nat := 0xc0f0c0f0c0f0c0f0

def w152 : Nat := 0xc4c4c4c4c4c4c4c4

def w153 : Nat := 0xc8c8c8c8c8c8c8c8

def w154 : Nat := 0xc8fac8fac8fac8fa

def w155 : Nat := 0xcacacacacacacaca

def w156 : Nat := 0xcc00cc00cc00cc00

def w157 : Nat := 0xcc0ccc0ccc0ccc0c

def w158 : Nat := 0xcc44cc44cc44cc44

def w159 : Nat := 0xcc88cc88cc88cc88

def w160 : Nat := 0xccc0ccc0ccc0ccc0

def w161 : Nat := 0xcccc4444cccc4444

def w162 : Nat := 0xcccccc00cccc0000

def w163 : Nat := 0xcccccc00cccccc00

def w164 : Nat := 0xcccccccc00000000

def w165 : Nat := 0xcccccccccccccccc

def w166 : Nat := 0xcccceeeecccceeee

def w167 : Nat := 0xce0ace0ace0ace0a

def w168 : Nat := 0xcf8acf8acf8acf8a

def w169 : Nat := 0xd500d500d500d500

def w170 : Nat := 0xd5c0d5c0d5c0d5c0

def w171 : Nat := 0xdc50dc50dc50dc50

def w172 : Nat := 0xdd00dd00dd00dd00

def w173 : Nat := 0xddd0ddd0ddd0ddd0

def w174 : Nat := 0xe0e0e0e0e0e0e0e0

def w175 : Nat := 0xe8e8e8e8e8e8e8e8

def w176 : Nat := 0xeac0eac0eac0eac0

def w177 : Nat := 0xeaeaeaeaeaeaeaea

def w178 : Nat := 0xeca0eca0eca0eca0

def w179 : Nat := 0xee0eee0eee0eee0e

def w180 : Nat := 0xee66ee0066660000

def w181 : Nat := 0xeeaaeeaaeeaaeeaa

def w182 : Nat := 0xeee0eee0eee0eee0

def w183 : Nat := 0xeeee6600eeee6600

def w184 : Nat := 0xeeeeee00eeee0000

def w185 : Nat := 0xeeeeee00eeeeee00

def w186 : Nat := 0xeeeeee00eeeeee0e

def w187 : Nat := 0xeeeeee88eeee8888

def w188 : Nat := 0xeeeeeeee00000000

def w189 : Nat := 0xeeeeeeeeeeeeeeee

def w190 : Nat := 0xf000f000f000f000

def w191 : Nat := 0xf0a0f0a0f0a0f0a0

def w192 : Nat := 0xf0c0f0c0f0c0f0c0

def w193 : Nat := 0xf0f0f0f0f0f0f0f0

def w194 : Nat := 0xf2f2f2f2f2f2f2f2

def w195 : Nat := 0xf3f0f3f0f3f0f3f0

def w196 : Nat := 0xf3f3fffff0f0f0f0

def w197 : Nat := 0xf7f7f7f7f0f0f0f0

def w198 : Nat := 0xf8f8f8f8f8f8f8f8

def w199 : Nat := 0xfafafafafafafafa

def w200 : Nat := 0xfc54fc54fc54fc54

def w201 : Nat := 0xfca8fca8fca8fca8

def w202 : Nat := 0xfcfcfcfcfcfcfcfc

def w203 : Nat := 0xfefefef0fefef0f0

def w204 : Nat := 0xfefefefefefefefe

def w205 : Nat := 0xff00ff0000000000

def w206 : Nat := 0xff00ff00ff00ff00

def w207 : Nat := 0xff0aff0aff0aff0a

def w208 : Nat := 0xff11ff1100000000

def w209 : Nat := 0xff2aff2aff2aff2a

def w210 : Nat := 0xff33ff0000000000

def w211 : Nat := 0xff33ff0033330000

def w212 : Nat := 0xff33ff00ff33ff00

def w213 : Nat := 0xff77ff0077770000

def w214 : Nat := 0xff77ff00ff77ff00

def w215 : Nat := 0xff88ff8800000000

def w216 : Nat := 0xff88ff8888888888

def w217 : Nat := 0xff88ff88ff88ff88

def w218 : Nat := 0xffaaff0000000000

def w219 : Nat := 0xffaaff00aaaa0000

def w220 : Nat := 0xffaaff00ffaaff00

def w221 : Nat := 0xffaaffaaffaaffaa

def w222 : Nat := 0xffc0ffc0ffc0ffc0

def w223 : Nat := 0xffc8ffc8ffc8ffc8

def w224 : Nat := 0xffccffccffccffcc

def w225 : Nat := 0xfff0fff0fff0fff0

def w226 : Nat := 0xffff000000000000

def w227 : Nat := 0xffff0000ffff0000

def w228 : Nat := 0xffff0000fffff0f0

def w229 : Nat := 0xffff0066ffff0066

def w230 : Nat := 0xffff0077ffff0000

def w231 : Nat := 0xffff00ffffff0000

def w232 : Nat := 0xffff2222ffff2222

def w233 : Nat := 0xffff333300000000

def w234 : Nat := 0xffff3333ffff0000

def w235 : Nat := 0xffff555500000000

def w236 : Nat := 0xffff5555ffff0000

def w237 : Nat := 0xffff6600ffff6600

def w238 : Nat := 0xffff7070ffff7070

def w239 : Nat := 0xffff7700ffff0000

def w240 : Nat := 0xffff7700ffff7700

def w241 : Nat := 0xffff777700000000

def w242 : Nat := 0xffff7777ffff0000

def w243 : Nat := 0xffff7777ffff7070

def w244 : Nat := 0xffff888888888888

def w245 : Nat := 0xffff8888ffff8888

def w246 : Nat := 0xffff8888fffff8f8

def w247 : Nat := 0xffffaaaa00000000

def w248 : Nat := 0xffffaaaaffff0000

def w249 : Nat := 0xffffaaaaffffaaaa

def w250 : Nat := 0xfffff0f0fffff0f0

def w251 : Nat := 0xfffff7f7fffff0f0

def w252 : Nat := 0xffffff0000000000

def w253 : Nat := 0xffffff00ff00ff00

def w254 : Nat := 0xffffff00ffff0000

def w255 : Nat := 0xffffff00ffffff00

def w256 : Nat := 0xffffff8888888888

def w257 : Nat := 0xffffff88f8f8f8f8

def w258 : Nat := 0xffffff88ffff0000

def w259 : Nat := 0xffffff88ffff8888

def w260 : Nat := 0xffffff88ffffff88

def w261 : Nat := 0xfffffff0fffff0f0

def w262 : Nat := 0xffffffff00000000

def w263 : Nat := 0xffffffff88888888

def w264 : Nat := 0xfffffffff0f0f0f0

def n4_T : Nat := 0xacacacacacacacac
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,32,0x80]
def n4_QM : List Nat := [1,2,16,64]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d2_0 : List (List Nat) := [[w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)

def n9_T : Nat := 0xeefaeefaeefaeefa
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n9_QM : List Nat := [1,4,0x100,0x1000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)

def n12_T : Nat := 0x88f088f088f088f0
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n12_B n4_B n4_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n12_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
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

def n14_T : Nat := 0x88fa88fa88fa88fa
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n14_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w139,w165,w193,w206]]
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

def n15_T : Nat := 0xaafcaafcaafcaafc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n15_B n4_B n4_L (by decide +kernel)
def n15_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n15_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

def n17_T : Nat := 0xa8cca8cca8cca8cc
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n17_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n19_T : Nat := 0xa8a8ffcca8a8ffcc
def n19_R : List Nat := [0,1,2,3,4]
def n19_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,17,21),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n19_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n19_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0xf0f0f0f,4,[1,0,3,4],false) :=
  mkSlice (w := 0) n19_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s3 : SliceProp true n19_R n19_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n19_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s4 : SliceProp true n19_R n19_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n19_B n17_B n17_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[1,0,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
  · exact n19_s3
  · exact n19_s4
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,19,21,23,27,29,31],[0,1,4,5,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n19_QM : List Nat := [1,2,16,32,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 5 5 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d4_0 : List (List Nat) := [[w132,w165,w193,w206,w227],[w139,w165,w193,w227,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 2 = n19_d4.length := by decide +kernel
def n19_d5_0 : List (List Nat) := [[w139,w165,w193,w206,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 :=
  levelStep_fast (nl := 2) (nx := n19_x4) (hintWords 8 21 [0x99a249140]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
def n19_x5 := toC16 n19_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len5 : 1 = n19_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 :=
  lowSearch n19_B n19_l5 (by decide +kernel)

def n21_T : Nat := 0x9898989898989898
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,16,0x80]
def n21_QM : List Nat := [1,2,4,32,64]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 31 3 5 32 0x421 0x7fff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d1_0 : List (List Nat) := [[w48,w139]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1_0 : LevelN true n21_T 1 n21_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_d1 : List (List Nat) := n21_d1_0
theorem n21_l1 : LevelN true n21_T 1 n21_d1 := n21_l1_0
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 1 = n21_d1.length := by decide +kernel
def n21_d2_0 : List (List Nat) := [[w139,w165,w199],[w47,w139,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2_0 : LevelN true n21_T 2 n21_d2_0 :=
  levelStep_fast (nl := 1) (nx := n21_x1) (hintWords 2 64 [0]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_d2 : List (List Nat) := n21_d2_0
theorem n21_l2 : LevelN true n21_T 2 n21_d2 := n21_l2_0
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 2 = n21_d2.length := by decide +kernel
def n21_d3_0 : List (List Nat) := [[w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 2) (nx := n21_x2) (hintWords 4 32 [0x6c]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0x3e3e3e3e3e3e3e3e
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,16,32]
def n22_QM : List Nat := [1,64,0x80]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 7 5 3 8 0x1249 0x7fff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d1_0 : List (List Nat) := [[w165,w194]]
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
def n22_d2_0 : List (List Nat) := [[w165,w189,w193],[w31,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 1) (nx := n22_x1) (hintWords 2 64 [1]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 2 = n22_d2.length := by decide +kernel
def n22_d3_0 : List (List Nat) := [[w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 2) (nx := n22_x2) (hintWords 4 32 [0x6c]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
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

def n23_T : Nat := 0xff20ff20ff20ff2
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n23_B n21_B n21_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n23_QM : List Nat := [1,4,8,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0xffe0ffe0ffe0ffe
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n22_B n22_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n24_QM : List Nat := [1,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d4_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)

def n25_T : Nat := 0xff80ff80ff80ff8
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n25_B n22_B n22_L (by decide +kernel)
def n25_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n25_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d4_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)

def n26_T : Nat := 0x8898889888988898
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n26_B n21_B n21_L (by decide +kernel)
def n26_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,16,0x80,0x800,0x8000]
def n26_QM : List Nat := [1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23011]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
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

def n27_T : Nat := 0xffffac00ffffac
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n27_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n27_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xcccccccc,5,[3,4,2,0],true) :=
  mkSlice (w := 2) n27_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n27_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s5 : SliceProp true n27_R n27_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n27_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s6 : SliceProp true n27_R n27_T (0xff00ff,4,[4,0,1,2],false) :=
  mkSlice (w := 0) n27_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s7 : SliceProp true n27_R n27_T (0xffff,4,[3,0,1,2],false) :=
  mkSlice (w := 0) n27_B n9_B n9_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[3,4,2,0],true),(0x5050505,4,[1,3,4],false),(0x30303030,4,[0,3,4],false),(0xff00ff,4,[4,0,1,2],false),(0xffff,4,[3,0,1,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
  · exact n27_s4
  · exact n27_s5
  · exact n27_s6
  · exact n27_s7
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(3,[]),(0,[]),(1,[]),(2,[]),(4,[]),(5,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],[0,1,4,6,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000]
def n27_QM : List Nat := [1,2,16,64,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 8 8 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d5_0 : List (List Nat) := [[w139,w165,w193,w206,w227,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x37a9c]) n27_cfg (LevelN_nil true n27_T 4) rfl rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 1 = n27_d5.length := by decide +kernel
def n27_d6_0 : List (List Nat) := [[w139,w165,w193,w206,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_0 : LevelN true n27_T 6 n27_d6_0 :=
  levelStep_fast (nl := 1) (nx := n27_x5) (hintWords 16 16 [0x334304333332222,0x2220252222133431,0x6106676015222105,0x10801667]) n27_cfg n27_l5 n27_len5 rfl (by decide +kernel)
def n27_d6 : List (List Nat) := n27_d6_0
theorem n27_l6 : LevelN true n27_T 6 n27_d6 := n27_l6_0
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 1 = n27_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 7 :=
  lowSearch n27_B n27_l6 (by decide +kernel)

def n28_T : Nat := 0x6a6a6a6a6a6a6a6a
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,32,64]
def n28_QM : List Nat := [1,4,16,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 15 4 4 16 0x1111 0xffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d1_0 : List (List Nat) := [[w139,w148]]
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
def n28_d2_0 : List (List Nat) := [[w139,w148,w165],[w139,w148],[w34,w139,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 1) (nx := n28_x1) (hintWords 2 64 [0]) n28_cfg n28_l1 n28_len1 rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 3 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 3) (nx := n28_x2) (hintWords 8 21 [0x5458]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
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

def n29_T : Nat := 0x6868686868686868
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,32,64]
def n29_QM : List Nat := [1,2,4,16,0x80]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 31 3 5 32 0x421 0x7fff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w104,w174],[w37,w82],[w122,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 3 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w139,w165,w193],[w104,w189,w193],[w126,w165,w193],[w37,w139,w165],[w104,w177,w193],[w61,w139,w165],[w104,w139,w174],[w61,w139,w148],[w61,w139,w202],[w104,w174,w189],[w104,w174,w193],[w104,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 3) (nx := n29_x1) (hintWords 16 16 [0xa090]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2_1 : List (List Nat) := [[w37,w104,w189],[w29,w139,w148],[w104,w123,w148],[w31,w139,w153],[w31,w143,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_1 : LevelN true n29_T 2 n29_d2_1 :=
  levelStep_fast (nl := 3) (nx := n29_x1) (hintWords 16 16 [0x53039b910]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := (n29_d2_0 ++ n29_d2_1)
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := (LevelN_append n29_l2_0 n29_l2_1)
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 17 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w104,w139,w165,w193],[w139,w165,w189,w193],[w31,w139,w165,w193],[w31,w123,w165,w193],[w96,w139,w165,w193],[w139,w165,w177,w193],[w30,w139,w165,w193],[w45,w139,w165,w193],[w104,w139,w189,w193],[w104,w189,w193],[w104,w123,w165,w193],[w31,w139,w148,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 17) (nx := n29_x2) (hintWords 128 9 [0x242a109000718081,0xc16284cc961ad46,0x68e4d64151]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_1 : List (List Nat) := [[w31,w139,w165,w199],[w126,w165,w193,w202],[w126,w139,w165,w193],[w126,w165,w193],[w139,w165,w193,w204],[w37,w139,w165,w189],[w37,w139,w165,w193],[w37,w139,w165],[w29,w139,w165,w193],[w139,w143,w165,w193],[w119,w139,w165,w193],[w31,w69,w139,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_1 : LevelN true n29_T 3 n29_d3_1 :=
  levelStep_fast (nl := 17) (nx := n29_x2) (hintWords 128 9 [0x397ac723c6c3c012,0xc8c0ca36c8c5f4a,0x270640682]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_2 : List (List Nat) := [[w31,w34,w139,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_2 : LevelN true n29_T 3 n29_d3_2 :=
  levelStep_fast (nl := 17) (nx := n29_x2) (hintWords 64 10 [0x10c83]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := (n29_d3_0 ++ (n29_d3_1 ++ n29_d3_2))
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := (LevelN_append n29_l3_0 (LevelN_append n29_l3_1 n29_l3_2))
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 25 = n29_d3.length := by decide +kernel
def n29_d4_0 : List (List Nat) := [[w104,w139,w165,w193],[w139,w165,w189,w193],[w31,w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 25) (nx := n29_x3) (hintWords 256 8 [0x6b0669044d4e1b1c,0x3c6f0a4e1c093a08,0x574d5725093a0888,0x121110737271251b,0x6114470619037813,0x180b7b170c031a0c]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 3 = n29_d4.length := by decide +kernel
def n29_d5_0 : List (List Nat) := [[w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 3) (nx := n29_x4) (hintWords 32 12 [0x8a1497088359420]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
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

def n30_T : Nat := 0x3cc43cc43cc43cc4
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xaaaa,6,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n30_B n21_B n21_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0xcccc,4,[2,3,0],true)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,6,7,10,11,12,13],[0,1,3,4,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,64,0x80,0x400,0x800,0x1000,0x2000]
def n30_QM : List Nat := [1,2,8,16,32,0x100,0x200,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 11 11 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d6_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1221221221220021,0x65430a09080722]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)

def n31_T : Nat := 0x6e6e6e6e6e6e6e6e
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,32,64]
def n31_QM : List Nat := [1,16,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 7 5 3 8 0x1249 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w125,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l1_0 : LevelN true n31_T 1 n31_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 0) rfl rfl (by decide +kernel)
def n31_d1 : List (List Nat) := n31_d1_0
theorem n31_l1 : LevelN true n31_T 1 n31_d1 := n31_l1_0
def n31_x1 := toC16 n31_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len1 : 1 = n31_d1.length := by decide +kernel
def n31_d2_0 : List (List Nat) := [[w123,w139,w165],[w31,w139,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 1) (nx := n31_x1) (hintWords 2 64 [1]) n31_cfg n31_l1 n31_len1 rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 2 = n31_d2.length := by decide +kernel
def n31_d3_0 : List (List Nat) := [[w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 2) (nx := n31_x2) (hintWords 4 32 [0xe4]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n32_T : Nat := 0xe8e8e8e8e8e8e8e8
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,32,64,0x80]
def n32_QM : List Nat := [1,2,4,16]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 15 4 4 16 0x1111 0xffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w139,w165,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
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

def n33_T : Nat := 0x3de83de83de83de8
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[3,1,2],false) :=
  mkSlice (w := 0) n33_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n33_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0xf0f,3,[1,3,0],false) :=
  mkSlice (w := 0) n33_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s5 : SliceProp true n33_R n33_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n33_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s6 : SliceProp true n33_R n33_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s7 : SliceProp true n33_R n33_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n33_B n21_B n21_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[3,1,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[1,3,0],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[1,2,0],true)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
  · exact n33_s5
  · exact n33_s6
  · exact n33_s7
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(4,[]),(6,[]),(3,[]),(0,[]),(5,[]),(7,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(5,[(1,0,1)]),(7,[(1,0,2)]),(7,[(3,0,2)]),(1,[(2,1,2)]),(3,[(2,0,1)]),(7,[(3,1,2)]),(5,[(2,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)]),(3,[(1,0,2)]),(5,[(1,0,2)]),(3,[(1,0,1)]),(3,[(2,0,2),(1,1,3)]),(3,[(2,0,2)]),(3,[(2,0,1),(1,2,3)]),(5,[(2,0,1)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[1]],[3,5,6,7,8,10,11,12,13],[0,1,2,4,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def n33_QM : List Nat := [1,2,4,16,0x200,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 28 28 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d2_0 : List (List Nat) := [[w169,w177,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [8]) n33_cfg (LevelN_nil true n33_T 1) rfl rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 1 = n33_d2.length := by decide +kernel
def n33_d3_0 : List (List Nat) := [[w165,w167,w193,w221],[w139,w148,w201,w206],[w139,w150,w202,w206],[w127,w139,w148,w206],[w165,w177,w193,w209],[w165,w169,w177,w193],[w45,w177,w202,w206],[w62,w177,w202,w206],[w148,w175,w177,w206],[w139,w148,w202,w209],[w139,w148,w169,w202],[w45,w148,w202,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 1) (nx := n33_x2) (hintWords 32 12 [0x1a4734847398]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3_1 : List (List Nat) := [[w45,w148,w169,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_1 : LevelN true n33_T 3 n33_d3_1 :=
  levelStep_fast (nl := 1) (nx := n33_x2) (hintWords 32 12 [0x11c]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3 : List (List Nat) := (n33_d3_0 ++ n33_d3_1)
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := (LevelN_append n33_l3_0 n33_l3_1)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 13 = n33_d3.length := by decide +kernel
def n33_d4_0 : List (List Nat) := [[w39,w83,w139,w165,w206],[w139,w165,w178,w193,w206],[w76,w139,w165,w193,w206],[w118,w139,w165,w193,w206],[w121,w139,w165,w193,w206],[w165,w189,w193,w207],[w31,w165,w174,w206],[w23,w37,w165,w206],[w139,w153,w193,w206,w224],[w39,w139,w165,w174,w206],[w139,w153,w193,w206,w223],[w40,w139,w165,w174,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 13) (nx := n33_x3) (hintWords 16 16 [0x11aa21ddbbdc0]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_1 : List (List Nat) := [[w38,w139,w165,w193,w206],[w139,w165,w182,w193,w206],[w139,w157,w189,w193,w206],[w139,w165,w179,w193,w206],[w139,w154,w165,w193,w206],[w31,w148,w165,w206,w221],[w31,w156,w165,w193,w221],[w139,w148,w155,w165,w206],[w31,w148,w165,w177,w206],[w139,w165,w167,w193,w206],[w139,w165,w173,w193,w206],[w31,w139,w165,w192,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_1 : LevelN true n33_T 4 n33_d4_1 :=
  levelStep_fast (nl := 13) (nx := n33_x3) (hintWords 32 12 [0x7540168a6204822,0x38c0de01d725d1c,1]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_2 : List (List Nat) := [[w33,w139,w165,w193,w206],[w46,w139,w165,w193,w206],[w31,w139,w151,w165,w206],[w139,w165,w171,w193,w206],[w139,w144,w165,w193,w206],[w66,w139,w165,w193,w206],[w68,w139,w165,w193,w206],[w139,w165,w176,w193,w206],[w128,w139,w148,w202,w206],[w70,w139,w165,w193,w206],[w139,w142,w165,w193,w206],[w63,w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_2 : LevelN true n33_T 4 n33_d4_2 :=
  levelStep_fast (nl := 13) (nx := n33_x3) (hintWords 32 12 [0x7020001d1e3]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_3 : List (List Nat) := [[w139,w148,w202,w206,w221],[w139,w165,w193,w201,w206],[w139,w165,w168,w193,w206],[w34,w139,w165,w191,w206],[w36,w139,w165,w193,w221],[w139,w158,w193,w202,w206],[w139,w150,w165,w193,w206],[w23,w139,w148,w202,w206],[w139,w165,w193,w200,w206],[w35,w139,w165,w193,w206],[w34,w124,w139,w165,w206],[w139,w165,w170,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_3 : LevelN true n33_T 4 n33_d4_3 :=
  levelStep_fast (nl := 13) (nx := n33_x3) (hintWords 32 12 [0x7bc84001d193b5,0x18079]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_4 : List (List Nat) := [[w71,w139,w148,w202,w206],[w127,w139,w165,w193,w206],[w75,w139,w165,w193,w206],[w71,w139,w157,w165,w193],[w45,w165,w177,w193,w206],[w139,w148,w177,w202,w206],[w165,w177,w193,w206,w222],[w62,w165,w177,w193,w206],[w148,w177,w202,w206],[w139,w148,w165,w193,w209],[w139,w148,w165,w169,w193],[w45,w139,w148,w202,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_4 : LevelN true n33_T 4 n33_d4_4 :=
  levelStep_fast (nl := 13) (nx := n33_x3) (hintWords 64 10 [0x8808600417c87c4,0x220231085c8882,0x948205817923017,0x3888a6944226161]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_5 : List (List Nat) := [[w45,w148,w165,w193,w209],[w45,w148,w165,w169,w193],[w45,w165,w193,w206,w222],[w45,w62,w165,w193,w206],[w45,w148,w202,w206],[w139,w148,w202,w206,w222],[w62,w139,w148,w202,w206],[w61,w139,w148,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_5 : LevelN true n33_T 4 n33_d4_5 :=
  levelStep_fast (nl := 13) (nx := n33_x3) (hintWords 64 10 [0x388022a219c8220,0x42088c0380a27,0]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4 : List (List Nat) := ((n33_d4_0 ++ (n33_d4_1 ++ n33_d4_2)) ++ (n33_d4_3 ++ (n33_d4_4 ++ n33_d4_5)))
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := (LevelN_append (LevelN_append n33_l4_0 (LevelN_append n33_l4_1 n33_l4_2)) (LevelN_append n33_l4_3 (LevelN_append n33_l4_4 n33_l4_5)))
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 68 = n33_d4.length := by decide +kernel
def n33_d5_0 : List (List Nat) := [[w139,w148,w165,w193,w206],[w67,w139,w165,w193,w206],[w104,w139,w148,w193,w206],[w34,w123,w139,w165,w206],[w104,w139,w165,w190,w193,w206],[w104,w139,w165,w193,w206,w225],[w24,w123,w139,w165,w193,w206],[w39,w104,w139,w165,w193,w206],[w31,w165,w189,w193,w206],[w23,w165,w189,w193,w206],[w139,w153,w165,w193,w206],[w139,w153,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 68) (nx := n33_x4) (hintWords 128 9 [0x140050200080,0x700080000018104,0x100000040400180,0x4002000000300,0x600008005000c007,0x600000010000200,0x810000000200006,0x604080811218200,0x20c080610010206,0x5c4003800a04187,0x30e080630010001,0x3818004000d000,0xb422c5010204500,0x1440808e1c0470a,0xb1404580003c082,0x2320040810230081,0x40800200183,0x102033000200080,0xe001000c00000,0x6900900060018003,0x102040660204080,0x600040810204081,0x60c1b5804c00300,6]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_1 : List (List Nat) := [[w37,w139,w165,w206],[w139,w156,w165,w193,w199,w206],[w139,w165,w189,w193,w206,w225],[w24,w139,w165,w193,w199,w206],[w39,w139,w165,w189,w193,w206],[w139,w152,w165,w193,w206],[w139,w165,w193,w207],[w139,w165,w172,w193],[w31,w165,w193,w206,w221],[w31,w139,w148,w165,w206],[w31,w139,w156,w165,w193,w206],[w31,w139,w165,w193,w206,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_1 : LevelN true n33_T 5 n33_d5_1 :=
  levelStep_fast (nl := 68) (nx := n33_x4) (hintWords 128 9 [0x608102040204081,0x102040810218306,0x10810204028c081,0x108036000200885,0x50204381521b40b,0x400537800203706,0xc97803020c281,0x500000050014001,0x700080010000000,0x50a846850018180,0xd0e3438d0c3430d,0x70e1c3870c18306,0x30644211081c38d,0x32214885060c183,0x30610204080c183,0x161e0c0812a54183,0x11eb8b2d0258183,0x20404782043cb0e,0x60c102060819786,0xe10384011005801,0xcc40060c21688,0x70c0c3ae0a04187,0x3331e07b07]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_2 : List (List Nat) := [[w24,w31,w139,w165,w193,w206],[w31,w49,w139,w165,w193,w206],[w120,w139,w165,w193,w206],[w64,w139,w165,w190,w193,w206],[w64,w139,w165,w193,w206,w225],[w24,w69,w139,w165,w193,w206],[w39,w64,w139,w165,w193,w206],[w65,w139,w165,w193,w206],[w128,w139,w148,w165,w193,w206],[w128,w139,w165,w193,w202,w206],[w34,w128,w139,w165,w193,w206],[w139,w148,w165,w193,w206,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_2 : LevelN true n33_T 5 n33_d5_2 :=
  levelStep_fast (nl := 68) (nx := n33_x4) (hintWords 128 9 [0xf061c2810c01a00,0x60a04187061bc83,0x400000010004036,0x100041800e00100,0x5020807b0008001,0xfa00085f800380,0x100001ba0008302,0x4003000000380,0x3000ca05000c003,0x406f0281000dd80,0x300f803c0215e83,0x2003835bc4281,0x302080203f]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_3 : List (List Nat) := [[w139,w165,w193,w202,w206,w221],[w34,w139,w165,w193,w206,w221],[w139,w156,w165,w193,w221],[w139,w159,w165,w193,w206],[w139,w158,w165,w193,w206],[w23,w139,w148,w165,w193,w206],[w23,w139,w165,w193,w202,w206],[w23,w34,w139,w165,w193,w206],[w117,w139,w165,w193,w206],[w71,w139,w148,w165,w193,w206],[w71,w139,w165,w193,w202,w206],[w34,w71,w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_3 : LevelN true n33_T 5 n33_d5_3 :=
  levelStep_fast (nl := 68) (nx := n33_x4) (hintWords 256 8 [0x101410703401501,0x1000307050104,0x311030306431686,0x303032e11151105,0x4111103880314,0x1000001030003,0x6000000000001,0x787000300070002,0x3000300010000,0x111100050000,0x300010002000600,0x7460000070045,0x645044708080501,0x4719014807040789,0x501000400074900,0x100010010,0x103000300020006,0x34b0003008e0000,0x305010206000400,0x1054d0304034c07,0x703004e0007034c,0x4a0603]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_4 : List (List Nat) := [[w24,w71,w139,w165,w193],[w139,w148,w165,w177,w193,w206],[w148,w165,w177,w193,w206],[w165,w177,w193,w206],[w45,w139,w148,w165,w193,w206],[w45,w148,w165,w193,w206],[w45,w165,w193,w206],[w139,w148,w165,w193,w206,w222],[w62,w139,w148,w165,w193,w206],[w139,w148,w202,w206],[w165,w181,w193,w206],[w32,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_4 : LevelN true n33_T 5 n33_d5_4 :=
  levelStep_fast (nl := 68) (nx := n33_x4) (hintWords 256 8 [0x9307030314140307,0x500003041403,0x251040005300274,0x200055000000006,0x200740053005200,0x101003002000054,0x2001700010100,0x101010102170017,0x20a020101010102,0x565506020400010a,0x5708020800005000,0x5808020800010050,0x5a000200000059,0xe0000005c02005b,0x505021b1b02000e,0x2000e0005050505,0x1b021b020e000e00,0x53075d0300005a52,0x575451005e00005b,0x40404040804005c,0x45f044c47403c,0x40404045e005d,0x15001500010001,0x301010101030003,0x503030303030303,0x302101002050505,0x1010020303030503,0x203020303030302,3]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_5 : List (List Nat) := [[w36,w139,w165,w193,w206],[w139,w160,w165,w193,w206],[w139,w157,w165,w193,w206],[w139,w149,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_5 : LevelN true n33_T 5 n33_d5_5 :=
  levelStep_fast (nl := 68) (nx := n33_x4) (hintWords 128 9 [0x8000000a00080,0x2000e203000c002,0x500140800200180,0x2000c00001dc000,0x1c0060600380,0x13c3805400281,0x6003800400200,0x7a00002810000382,0x6001000e00000,0x30000303]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := ((n33_d5_0 ++ (n33_d5_1 ++ n33_d5_2)) ++ (n33_d5_3 ++ (n33_d5_4 ++ n33_d5_5)))
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := (LevelN_append (LevelN_append n33_l5_0 (LevelN_append n33_l5_1 n33_l5_2)) (LevelN_append n33_l5_3 (LevelN_append n33_l5_4 n33_l5_5)))
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 64 = n33_d5.length := by decide +kernel
def n33_d6_0 : List (List Nat) := [[w104,w139,w165,w193,w206],[w139,w165,w189,w193,w206],[w31,w139,w165,w193,w206],[w64,w139,w165,w193,w206],[w128,w139,w165,w193,w206],[w139,w165,w193,w206,w221],[w23,w139,w165,w193,w206],[w71,w139,w165,w193,w206],[w139,w148,w165,w193,w206],[w139,w165,w193,w202,w206],[w34,w139,w165,w193,w206],[w139,w156,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 :=
  levelStep_fast (nl := 64) (nx := n33_x5) (hintWords 256 8 [0x500010100040404,0x3005d0506000605,0x101030507000705,0x501050100040404,0x41e000105010501,0x20040004005f0400,0x101040101236221,0x101010101010101,0x2501010101012401,0x404040401040101,0x6766010104040404,0x101280601010101,0x301070101010301,0x60506062c6b2a69,0x12d060406040606,0x2e07060603060101,0x1056f0306060706,0x101060601050524,0x505300105060101,0x3206060606310601,0x106060606353433,0x101000501000101,0x103007601010006,0x101000301010007,0x101010104010101,0x400040001010101,0x3a79383704000400,0x304030303070303,0x3060303033b0303,0x1050303037b0303,0x103010501050105,0x3e3d3c0303030303,0x30303030303037e,0x101700101010103,0x301030130010101,0x3f03030303030101,0x707074203814140,0x101010101430103,0x103070707820304,0x106010101010183,0x707070303030107,0x707074407070704,0x101018407070706,0x105010505250105,0x101030301050565,0x387474645030103,0x303070703030707,0x303040303030103,0x303060303034803,0x101010303038803,0x303030101010101,0x8b4b4a4903010303,0x303034c03030303,0x14d0500038c0303,0x100525105504f4e,0x5e02007104041e00,0x49453f3c02310606,0x300040402060600,0x404035407000753,0x400040206005506,0x404060206020400,0x504060606060404,0x403d010404040104,0x404550604044a46,0x404040404040404,0x606060604060404,0x304070407040304,0x506010001060600,0x3000404041c0600,0x400030607000706,0x60606061f060004,0x40406004b47413e,0x604000400060404,0x301030300060606,0x3009703050356,0x377322960000404,0x703000303034203,0x9803030006030300,0x304000400030303,0x303030303000304,0x303]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6_1 : List (List Nat) := [[w139,w165,w193,w206,w224],[w24,w139,w165,w193,w206],[w39,w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_1 : LevelN true n33_T 6 n33_d6_1 :=
  levelStep_fast (nl := 64) (nx := n33_x5) (hintWords 256 8 [0x78336a6104040404,0x107050703070703,0x404040401070707,0x303030707030403,0x9907030707030303,0x707060707070707,0x701000107070007,0x607070003030005,0x707079a070700,0x339342b22000404,0x4004c03070707,0x304030707030004,0x103030303070703,0x403030305030303,0x30703035b030303,0x6063a752c230303,0x606030303030606,0x303030303030606,0x306030303]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := (n33_d6_0 ++ n33_d6_1)
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := (LevelN_append n33_l6_0 n33_l6_1)
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 15 = n33_d6.length := by decide +kernel
def n33_d7_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 :=
  levelStep_fast (nl := 15) (nx := n33_x6) (hintWords 64 10 [0x860b9eb2b7ed75c,0xe69a27d669648e2,0xab8df6]) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7 : List (List Nat) := n33_d7_0
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := n33_l7_0
def n33_x7 := toC16 n33_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len7 : 1 = n33_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 :=
  lowSearch n33_B n33_l7 (by decide +kernel)

def n34_T : Nat := 0x3ce83ce83ce83ce8
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,6,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n34_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n34_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s4 : SliceProp true n34_R n34_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n34_B n32_B n32_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,6,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
  · exact n34_s3
  · exact n34_s4
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(2,[]),(0,[]),(3,[]),(0,[(0,0,1)]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,5,6,7,10,11,12,13],[0,1,2,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n34_QM : List Nat := [1,2,4,16,0x100,0x200,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d6_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x64145436c830b28b,0xf00]) n34_cfg (LevelN_nil true n34_T 5) rfl rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len6 : 1 = n34_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 7 :=
  lowSearch n34_B n34_l6 (by decide +kernel)

def n36_T : Nat := 0xff3f8800ff3f880
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x55555555,7,[1,4,2,3],false) :=
  mkSlice (w := 0) n36_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaaaaaa,8,[1,2,3,4],false) :=
  mkSlice (w := 1) n36_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n36_B n34_B n34_L (by decide +kernel)
def n36_Z : List SliceD := [(0x55555555,7,[1,4,2,3],false),(0xaaaaaaaa,8,[1,2,3,4],false),(0xcccccccc,7,[0,2,3,4],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[7,11,12,13,14,15,16,17,20,21,22,23,24,25,26,27],[0,1,2,3,4,5,6,8,9,10,18,19,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n36_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x40000,0x80000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 15 15 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d8_0 : List (List Nat) := [[w139,w165,w193,w206,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_0 : LevelN true n36_T 8 n36_d8_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1111111111000000,0x1112,0xedcba9876543]) n36_cfg (LevelN_nil true n36_T 7) rfl rfl (by decide +kernel)
def n36_d8 : List (List Nat) := n36_d8_0
theorem n36_l8 : LevelN true n36_T 8 n36_d8 := n36_l8_0
def n36_x8 := toC16 n36_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len8 : 1 = n36_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 9 :=
  lowSearch n36_B n36_l8 (by decide +kernel)

def n37_T : Nat := 0x22a022a022a022a
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n37_B n32_B n32_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[1,2,3],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,3,5,9],[0,2,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,32,0x200]
def n37_QM : List Nat := [1,4,16,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d4_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 :=
  lowSearch n37_B n37_l4 (by decide +kernel)

def n38_T : Nat := 0x9780978097809780
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n38_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n38_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n38_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xff00,6,[0,1,2],true) :=
  mkSlice (w := 8) n38_B n29_B n29_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,6,[0,1,2],true)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,0,1)]),(3,[(0,0,2)]),(3,[]),(3,[(0,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[7,8,9,10,12,15],[0,1,2,3,4,5,6,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [0x80,0x100,0x200,0x400,0x1000,0x8000]
def n38_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x2000,0x4000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 7 7 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d6_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x534d28e145084043,0xaa]) n38_cfg (LevelN_nil true n38_T 5) rfl rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 1 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 7 :=
  lowSearch n38_B n38_l6 (by decide +kernel)

def n39_T : Nat := 0x8380838083808380
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n39_B n31_B n31_L (by decide +kernel)
def n39_Z : List SliceD := [(0xff00,4,[1,2,0],true)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [0x80,0x100,0x200,0x8000]
def n39_QM : List Nat := [1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d4_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x924688]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)

def n41_T : Nat := 0x3eee3eee3eee3eee
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n41_B n22_B n22_L (by decide +kernel)
def n41_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n41_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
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

def n44_T : Nat := 0xeef8eef8eef8eef8
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n44_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n44_B n32_B n32_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[0]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n44_QM : List Nat := [1,2,4,0x100,0x1000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d2_0 : List (List Nat) := [[w51,w139,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2_0 : LevelN true n44_T 2 n44_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 1) rfl rfl (by decide +kernel)
def n44_d2 : List (List Nat) := n44_d2_0
theorem n44_l2 : LevelN true n44_T 2 n44_d2 := n44_l2_0
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 1 = n44_d2.length := by decide +kernel
def n44_d3_0 : List (List Nat) := [[w51,w139,w193,w206],[w139,w165,w221,w225],[w139,w165,w195,w206],[w49,w139,w165,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 1) (nx := n44_x2) (hintWords 4 32 [15]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 4 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w139,w165,w189,w193,w206],[w139,w165,w193,w206,w221],[w49,w139,w165,w193,w206],[w139,w165,w206,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 4) (nx := n44_x3) (hintWords 16 16 [0x68a46054321]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 4 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w139,w165,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 4) (nx := n44_x4) (hintWords 16 16 [0x202914101012131,0x6005282]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5 : List (List Nat) := n44_d5_0
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := n44_l5_0
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)

def n76_T : Nat := 0x6666ee887777f8f8
def n76_R : List Nat := [0,1,2,3,4,5]
def n76_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,33,41),(4,0,16),(5,4,36)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0x5555555555555555,6,[1,4,3,2,5],false) :=
  mkSlice (w := 0) n76_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xaaaaaaaaaaaaaaaa,7,[3,2,5,1,4],false) :=
  mkSlice (w := 1) n76_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s2 : SliceProp true n76_R n76_T (0x3333333333333333,6,[0,4,3,2,5],false) :=
  mkSlice (w := 0) n76_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s3 : SliceProp true n76_R n76_T (0xcccccccccccccccc,7,[3,2,5,0,4],false) :=
  mkSlice (w := 2) n76_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s4 : SliceProp true n76_R n76_T (0xf0f0f0f0f0f0f0f,9,[3,5,0,1,4],false) :=
  mkSlice (w := 0) n76_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s5 : SliceProp true n76_R n76_T (0xf0000000f0000,4,[0,1,5],true) :=
  mkSlice (w := 16) n76_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s6 : SliceProp true n76_R n76_T (0xff00ff,5,[2,4,0,1],false) :=
  mkSlice (w := 0) n76_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s7 : SliceProp true n76_R n76_T (0xf0f0f0f00000000,7,[3,0,1,4],false) :=
  mkSlice (w := 32) n76_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s8 : SliceProp true n76_R n76_T (0x2222222222222222,4,[4,3,2,5],false) :=
  mkSlice (w := 1) n76_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s9 : SliceProp true n76_R n76_T (0x4444444444444444,4,[4,3,2,5],false) :=
  mkSlice (w := 2) n76_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s10 : SliceProp true n76_R n76_T (0x505050505050505,4,[1,4,3,5],false) :=
  mkSlice (w := 0) n76_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s11 : SliceProp true n76_R n76_T (0xa0a0a0a0a0a0a0a,5,[3,5,1,4],false) :=
  mkSlice (w := 1) n76_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s12 : SliceProp true n76_R n76_T (0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],true) :=
  mkSlice (w := 5) n76_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s13 : SliceProp true n76_R n76_T (0x55005500550055,4,[4,1,2,5],false) :=
  mkSlice (w := 0) n76_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s14 : SliceProp true n76_R n76_T (0xaa00aa00aa00aa,5,[2,5,1,4],false) :=
  mkSlice (w := 1) n76_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s15 : SliceProp true n76_R n76_T (0x5500550055005500,4,[1,2,4,5],false) :=
  mkSlice (w := 8) n76_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s16 : SliceProp true n76_R n76_T (0xaa00aa00aa00aa00,5,[2,5,1,4],false) :=
  mkSlice (w := 9) n76_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s17 : SliceProp true n76_R n76_T (0x555500005555,4,[1,3,2,5],false) :=
  mkSlice (w := 0) n76_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s18 : SliceProp true n76_R n76_T (0xaaaa0000aaaa,4,[1,3,2,5],false) :=
  mkSlice (w := 1) n76_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s19 : SliceProp true n76_R n76_T (0xaa00aa,4,[2,1,4],false) :=
  mkSlice (w := 1) n76_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s20 : SliceProp true n76_R n76_T (0xa0a0a0a00000000,4,[3,1,4],false) :=
  mkSlice (w := 33) n76_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s21 : SliceProp true n76_R n76_T (0x303030303030303,4,[0,4,3,5],false) :=
  mkSlice (w := 0) n76_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s22 : SliceProp true n76_R n76_T (0xc0c0c0c0c0c0c0c,5,[3,5,0,4],false) :=
  mkSlice (w := 2) n76_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s23 : SliceProp true n76_R n76_T (0xc0c0c0c0c0c0c0c0,5,[0,4,5,3],true) :=
  mkSlice (w := 6) n76_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s24 : SliceProp true n76_R n76_T (0x33003300330033,4,[4,0,2,5],false) :=
  mkSlice (w := 0) n76_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s25 : SliceProp true n76_R n76_T (0xcc00cc00cc00cc,5,[2,5,0,4],false) :=
  mkSlice (w := 2) n76_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s26 : SliceProp true n76_R n76_T (0x3300330033003300,4,[0,2,4,5],false) :=
  mkSlice (w := 8) n76_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s27 : SliceProp true n76_R n76_T (0xcc00cc00cc00cc00,5,[2,5,0,4],false) :=
  mkSlice (w := 10) n76_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s28 : SliceProp true n76_R n76_T (0x333300003333,4,[0,3,2,5],false) :=
  mkSlice (w := 0) n76_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s29 : SliceProp true n76_R n76_T (0xcccc0000cccc,4,[0,3,2,5],false) :=
  mkSlice (w := 2) n76_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s30 : SliceProp true n76_R n76_T (0xcc00cc,4,[2,0,4],false) :=
  mkSlice (w := 2) n76_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s31 : SliceProp true n76_R n76_T (0xc0c0c0c00000000,4,[3,0,4],false) :=
  mkSlice (w := 34) n76_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s32 : SliceProp true n76_R n76_T (0xf000f000f000f0,7,[0,1,4,5],true) :=
  mkSlice (w := 4) n76_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s33 : SliceProp true n76_R n76_T (0xf000f000f000f000,5,[4,0,1,5],true) :=
  mkSlice (w := 12) n76_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s34 : SliceProp true n76_R n76_T (0xf0f00f0ff0f00f0f,9,[3,5,0,1,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n76_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s35 : SliceProp true n76_R n76_T (0xf0f00000f0f0,5,[5,0,1,3],true) :=
  mkSlice (w := 4) n76_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s36 : SliceProp true n76_R n76_T (0xf0000000f00000,4,[0,1,5],true) :=
  mkSlice (w := 20) n76_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s37 : SliceProp true n76_R n76_T (0xf000f,4,[4,0,1],false) :=
  mkSlice (w := 0) n76_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s38 : SliceProp true n76_R n76_T (0xf0f0f0f000000000,7,[3,0,1,4],false) :=
  mkSlice (w := 36) n76_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s39 : SliceProp true n76_R n76_T (0xff000000ff00,6,[0,1,2,5],false) :=
  mkSlice (w := 8) n76_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s40 : SliceProp true n76_R n76_T (0xf0000000f000000,4,[0,1,5],true) :=
  mkSlice (w := 24) n76_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s41 : SliceProp true n76_R n76_T (0xff00ff00,5,[2,4,0,1],false) :=
  mkSlice (w := 8) n76_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s42 : SliceProp true n76_R n76_T (0xf000f00000000,6,[0,1,4],false) :=
  mkSlice (w := 32) n76_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s43 : SliceProp true n76_R n76_T (0xf000f0000000000,4,[0,1,4],false) :=
  mkSlice (w := 40) n76_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s44 : SliceProp true n76_R n76_T (0xf0f00000000,4,[0,1,3],false) :=
  mkSlice (w := 32) n76_B n32_B n32_L (by decide +kernel)
def n76_Z : List SliceD := [(0x5555555555555555,6,[1,4,3,2,5],false),(0xaaaaaaaaaaaaaaaa,7,[3,2,5,1,4],false),(0x3333333333333333,6,[0,4,3,2,5],false),(0xcccccccccccccccc,7,[3,2,5,0,4],false),(0xf0f0f0f0f0f0f0f,9,[3,5,0,1,4],false),(0xf0000000f0000,4,[0,1,5],true),(0xff00ff,5,[2,4,0,1],false),(0xf0f0f0f00000000,7,[3,0,1,4],false),(0x2222222222222222,4,[4,3,2,5],false),(0x4444444444444444,4,[4,3,2,5],false),(0x505050505050505,4,[1,4,3,5],false),(0xa0a0a0a0a0a0a0a,5,[3,5,1,4],false),(0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],true),(0x55005500550055,4,[4,1,2,5],false),(0xaa00aa00aa00aa,5,[2,5,1,4],false),(0x5500550055005500,4,[1,2,4,5],false),(0xaa00aa00aa00aa00,5,[2,5,1,4],false),(0x555500005555,4,[1,3,2,5],false),(0xaaaa0000aaaa,4,[1,3,2,5],false),(0xaa00aa,4,[2,1,4],false),(0xa0a0a0a00000000,4,[3,1,4],false),(0x303030303030303,4,[0,4,3,5],false),(0xc0c0c0c0c0c0c0c,5,[3,5,0,4],false),(0xc0c0c0c0c0c0c0c0,5,[0,4,5,3],true),(0x33003300330033,4,[4,0,2,5],false),(0xcc00cc00cc00cc,5,[2,5,0,4],false),(0x3300330033003300,4,[0,2,4,5],false),(0xcc00cc00cc00cc00,5,[2,5,0,4],false),(0x333300003333,4,[0,3,2,5],false),(0xcccc0000cccc,4,[0,3,2,5],false),(0xcc00cc,4,[2,0,4],false),(0xc0c0c0c00000000,4,[3,0,4],false),(0xf000f000f000f0,7,[0,1,4,5],true),(0xf000f000f000f000,5,[4,0,1,5],true),(0xf0f00f0ff0f00f0f,9,[3,5,0,1,2],false),(0xf0f00000f0f0,5,[5,0,1,3],true),(0xf0000000f00000,4,[0,1,5],true),(0xf000f,4,[4,0,1],false),(0xf0f0f0f000000000,7,[3,0,1,4],false),(0xff000000ff00,6,[0,1,2,5],false),(0xf0000000f000000,4,[0,1,5],true),(0xff00ff00,5,[2,4,0,1],false),(0xf000f00000000,6,[0,1,4],false),(0xf000f0000000000,4,[0,1,4],false),(0xf0f00000000,4,[0,1,3],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n76_s0
  · exact n76_s1
  · exact n76_s2
  · exact n76_s3
  · exact n76_s4
  · exact n76_s5
  · exact n76_s6
  · exact n76_s7
  · exact n76_s8
  · exact n76_s9
  · exact n76_s10
  · exact n76_s11
  · exact n76_s12
  · exact n76_s13
  · exact n76_s14
  · exact n76_s15
  · exact n76_s16
  · exact n76_s17
  · exact n76_s18
  · exact n76_s19
  · exact n76_s20
  · exact n76_s21
  · exact n76_s22
  · exact n76_s23
  · exact n76_s24
  · exact n76_s25
  · exact n76_s26
  · exact n76_s27
  · exact n76_s28
  · exact n76_s29
  · exact n76_s30
  · exact n76_s31
  · exact n76_s32
  · exact n76_s33
  · exact n76_s34
  · exact n76_s35
  · exact n76_s36
  · exact n76_s37
  · exact n76_s38
  · exact n76_s39
  · exact n76_s40
  · exact n76_s41
  · exact n76_s42
  · exact n76_s43
  · exact n76_s44
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(6,[]),(15,[]),(13,[]),(8,[]),(9,[]),(33,[]),(35,[]),(7,[(0,1,2)]),(12,[]),(23,[]),(44,[]),(7,[(2,1,3)]),(7,[(2,2,3)]),(7,[]),(7,[(1,0,3)]),(7,[(2,0,3)]),(4,[(0,2,3)]),(1,[]),(3,[]),(32,[]),(39,[]),(4,[(2,2,4)]),(38,[]),(4,[(1,0,4)]),(38,[(0,1,2)]),(10,[]),(36,[]),(0,[]),(40,[]),(43,[]),(38,[(0,1,2),(1,0,4)]),(7,[(0,1,2),(1,0,4)]),(32,[(0,0,1)]),(12,[(3,0,2)]),(4,[(0,2,3),(2,1,5)]),(32,[(0,0,1),(2,3,4)]),(19,[(1,0,1)]),(7,[(1,0,3),(0,1,2)]),(7,[(1,1,2),(0,1,2)]),(32,[(1,0,1),(0,0,1)]),(38,[(1,1,2),(0,1,2)]),(38,[(0,1,2),(1,1,2)]),(7,[(0,1,2),(1,1,2)]),(12,[(1,1,3)]),(6,[(0,2,3),(1,0,4)]),(17,[(0,0,1)]),(20,[(1,0,2)]),(41,[(0,2,3),(1,0,4)]),(32,[(0,0,1),(1,0,1)]),(28,[]),(5,[]),(7,[(0,1,2),(3,3,4)]),(26,[]),(32,[(0,0,1),(2,2,4)]),(42,[(0,0,1),(2,2,3)]),(7,[(0,1,2),(1,0,3)]),(38,[(1,0,3)]),(38,[(1,0,3),(0,1,2)]),(38,[(0,1,2),(1,0,3)]),(24,[]),(41,[]),(16,[]),(41,[(0,2,3)]),(39,[(0,0,1)]),(4,[(0,2,3),(1,0,5)]),(27,[]),(6,[(1,0,1)]),(41,[(1,0,1)]),(41,[(2,0,1)]),(6,[(2,0,1)]),(14,[]),(20,[(1,0,1)]),(19,[]),(12,[(1,0,3)]),(14,[(1,0,3)]),(41,[(0,2,3),(1,0,1)]),(19,[(1,0,2)]),(16,[(1,0,3)]),(11,[(1,0,2)]),(19,[(2,0,2),(1,1,3)]),(16,[(2,0,3),(1,2,4)]),(14,[(2,0,3)]),(41,[(2,0,1),(0,2,3)]),(19,[(2,0,2)]),(16,[(2,0,3)]),(0,[(1,3,4)]),(12,[(3,0,3)]),(14,[(1,0,1)]),(6,[(0,2,3)]),(16,[(1,0,1)]),(14,[(2,0,1)]),(16,[(2,0,1)]),(2,[]),(38,[(0,1,2),(2,0,4)]),(23,[(1,0,3)]),(7,[(0,1,2),(2,0,4)]),(39,[(1,2,3)]),(39,[(2,2,3)]),(12,[(3,0,3),(1,1,4)]),(20,[(2,0,1),(1,2,3)]),(42,[]),(15,[(1,1,2)]),(30,[]),(42,[(0,0,1)]),(25,[]),(4,[(0,2,3),(2,0,5)]),(37,[]),(42,[(0,0,1),(1,0,1)]),(38,[(0,1,2),(1,3,4)]),(7,[(0,1,2),(1,3,4)]),(12,[(1,0,2)]),(32,[(0,0,1),(1,3,4)]),(1,[(1,3,4)]),(0,[(0,0,4)]),(12,[(0,2,3)]),(12,[(2,2,3)]),(4,[(0,2,3),(1,4,5)]),(35,[(0,0,3)]),(42,[(0,0,1),(1,2,3)]),(35,[(2,0,3)]),(3,[(1,3,4)]),(4,[(2,3,4),(2,2,5)]),(4,[(2,2,4),(2,3,5)]),(38,[(0,1,2),(3,3,4)]),(18,[]),(39,[(0,0,1),(2,3,4)]),(34,[(0,2,3),(2,1,5)]),(39,[(0,0,1),(1,0,1)]),(35,[(2,0,2)]),(35,[(2,0,2),(2,0,1)]),(4,[(0,2,3),(2,4,5)]),(7,[(2,1,2)]),(7,[(3,1,2)]),(3,[(1,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(16,[(1,1,2)]),(42,[(0,0,1),(3,2,3)]),(3,[(2,2,3)]),(23,[(3,0,2)]),(6,[(0,2,3),(1,0,1)]),(11,[(2,1,2)]),(6,[(2,0,1),(0,2,3)]),(16,[(2,1,2)]),(19,[(2,0,1),(1,2,3)]),(19,[(2,0,1)]),(7,[(2,0,3),(0,1,2)]),(38,[(2,0,3),(0,1,2)]),(14,[(2,1,2)]),(25,[(2,1,2)]),(27,[(2,1,2)]),(26,[(1,1,2)]),(11,[(2,0,2)]),(20,[]),(4,[(1,2,3),(0,2,3)]),(4,[(0,2,3),(1,2,3)]),(37,[(0,1,2)]),(6,[(0,2,3),(2,0,4)]),(11,[(1,0,3)]),(12,[(3,1,3)]),(16,[(2,0,2),(1,3,4)]),(41,[(0,2,3),(2,0,4)]),(11,[(2,0,3)]),(12,[(3,1,3),(1,0,4)]),(42,[(1,0,1),(0,0,1)]),(12,[(3,1,2),(3,3,4)]),(16,[(1,1,3)]),(39,[(1,0,1),(0,0,1)]),(41,[(3,2,3)]),(29,[]),(2,[(1,3,4)]),(7,[(0,1,2),(2,0,3)]),(23,[(1,1,3)]),(4,[(0,2,3),(1,0,4)]),(4,[(1,0,4),(0,2,3)]),(30,[(1,0,1)]),(7,[(1,0,3),(2,1,2)]),(7,[(1,0,3),(3,1,2)]),(22,[(1,0,3),(0,1,4)]),(11,[(1,0,3),(0,1,4)]),(38,[(0,1,2),(2,0,3)]),(38,[(2,0,3)]),(4,[(2,0,4),(0,2,3)]),(4,[(3,0,4),(0,2,3)]),(38,[(0,1,2),(2,3,4)]),(3,[(2,2,4)]),(1,[(2,2,4)]),(7,[(1,1,2)]),(23,[(0,2,3)]),(38,[(1,1,2),(3,0,4)]),(11,[(0,0,1)]),(22,[(0,0,1)]),(4,[(1,2,3),(3,0,5)]),(7,[(1,1,2),(3,3,4)]),(38,[(1,1,2),(3,3,4)]),(38,[(1,1,2)]),(28,[(0,0,1)]),(7,[(1,1,2),(1,0,3)]),(38,[(1,1,2),(1,0,3)]),(32,[(1,0,1)]),(4,[(1,2,3)]),(22,[(1,0,3)]),(7,[(1,0,3),(1,1,2)]),(4,[(1,2,3),(1,0,4)]),(7,[(1,1,2),(2,0,3)]),(7,[(2,0,3),(1,1,2)]),(23,[(3,1,3)]),(4,[(2,0,4),(1,2,3)]),(32,[(1,0,1),(0,2,4)]),(23,[(2,2,3)]),(42,[(1,0,1)]),(7,[(2,1,2),(1,3,4)]),(38,[(3,1,2)]),(6,[(2,2,3)]),(41,[(2,2,3)]),(38,[(2,1,2)]),(38,[(2,1,2),(1,0,3)]),(7,[(2,1,2),(1,0,3)]),(27,[(1,0,3)]),(25,[(1,0,3)]),(32,[(2,0,1)]),(4,[(2,2,3)]),(25,[(1,0,1)]),(27,[(1,0,1)]),(4,[(2,2,3),(1,0,4)]),(7,[(2,1,2),(2,0,3)]),(7,[(2,0,3),(2,1,2)]),(4,[(2,0,4),(2,2,3)]),(27,[(1,1,3)]),(42,[(2,0,1)]),(4,[(1,0,3),(0,2,5)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(7,[(2,1,3),(2,2,4)]),(4,[(0,3,4),(2,2,5)]),(32,[(0,1,2),(2,0,4)]),(4,[(0,2,4),(1,0,5)]),(32,[(0,0,2)]),(23,[(3,1,2)]),(4,[(0,3,4),(2,1,5)]),(25,[(2,1,3)]),(43,[(0,1,2)]),(38,[(0,2,3),(1,0,3)]),(31,[]),(32,[(0,1,2)]),(4,[(0,2,4)]),(38,[(0,1,3)]),(7,[(1,0,3),(2,1,3)]),(43,[(0,0,2)]),(38,[(0,1,3),(1,0,3)]),(7,[(1,1,3)]),(4,[(1,3,4),(0,2,5)]),(7,[(1,2,3),(0,1,4)]),(21,[]),(38,[(1,2,3),(0,1,4)]),(38,[(1,1,3)]),(38,[(2,1,3)]),(4,[(1,2,4)]),(38,[(2,2,3),(2,1,4)]),(42,[(2,1,2),(2,0,3)]),(7,[(2,2,3),(2,1,4)]),(39,[(2,0,1)]),(43,[(2,1,2),(2,0,3)]),(38,[(2,2,3)]),(38,[(2,1,3),(1,0,3)]),(7,[(2,1,3),(1,0,3)]),(5,[(3,1,2)]),(33,[(3,0,1)]),(43,[(2,0,2)]),(4,[(3,3,4),(2,2,5)]),(4,[(3,3,4),(1,0,5)]),(4,[(3,3,4)]),(7,[(1,2,3)]),(38,[(3,2,3)]),(1,[(1,2,4)]),(7,[(2,2,3),(1,0,3)]),(38,[(1,0,3),(2,2,3)]),(7,[(1,0,3),(2,2,3)]),(4,[]),(4,[(1,0,4),(0,2,5)]),(38,[(1,0,3),(0,1,4)]),(4,[(1,0,4),(3,3,5)]),(4,[(1,0,4),(0,1,5)]),(4,[(2,0,4)]),(4,[(3,0,4)]),(38,[(1,0,3),(0,2,4)]),(38,[(1,0,3),(3,2,4)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[[],[0]],[3,4,5,6,7,11,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,30,35,39,41,42,43,45,46,47,49,50,53,54,57,58,61,62],[0,1,2,8,9,10,19,23,27,31,32,33,34,36,37,38,40,44,48,51,52,55,56,59,60,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x800000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x4000000000000,0x20000000000000,0x40000000000000,0x200000000000000,0x400000000000000,0x2000000000000000,0x4000000000000000]
def n76_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x80000,0x800000,0x8000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x100000000000,0x1000000000000,0x8000000000000,0x10000000000000,0x80000000000000,0x100000000000000,0x800000000000000,0x1000000000000000,0x8000000000000000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 288 288 67108863 38 26 67108864 0x4000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d3_0 : List (List Nat) := [[w104,w185,w243,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l3_0 : LevelN true n76_T 3 n76_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0x91]) n76_cfg (LevelN_nil true n76_T 2) rfl rfl (by decide +kernel)
def n76_d3 : List (List Nat) := n76_d3_0
theorem n76_l3 : LevelN true n76_T 3 n76_d3 := n76_l3_0
def n76_x3 := toC16 n76_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len3 : 1 = n76_d3.length := by decide +kernel
def n76_d4_0 : List (List Nat) := [[w116,w189,w217,w227,w262],[w16,w104,w189,w228,w262],[w16,w87,w139,w165,w262],[w104,w183,w250,w262],[w104,w187,w193,w227,w262],[w104,w180,w193,w227,w262],[w82,w104,w237,w250,w262],[w81,w104,w227,w262,w264],[w0,w81,w104,w227,w262],[w80,w104,w193,w227,w262],[w104,w189,w243,w255,w262],[w94,w104,w185,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_0 : LevelN true n76_T 4 n76_d4_0 :=
  levelStep_fast (nl := 1) (nx := n76_x3) (hintWords 512 7 [0x1649a6333198cc66,0x4f0be4120]) n76_cfg n76_l3 n76_len3 rfl (by decide +kernel)
def n76_d4_1 : List (List Nat) := [[w18,w104,w185,w227,w262],[w18,w104,w186,w227,w262],[w104,w185,w238,w262],[w92,w106,w189,w227,w262],[w104,w106,w185,w227,w262],[w104,w185,w227,w228,w262],[w104,w184,w227,w261,w262],[w104,w184,w198,w227,w262],[w104,w184,w203,w227,w262],[w104,w184,w227,w250,w262],[w92,w139,w165,w243,w262],[w102,w139,w165,w227,w252]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_1 : LevelN true n76_T 4 n76_d4_1 :=
  levelStep_fast (nl := 1) (nx := n76_x3) (hintWords 256 8 [0xa191666666668f8f,0x2fa62f8d2f]) n76_cfg n76_l3 n76_len3 rfl (by decide +kernel)
def n76_d4_2 : List (List Nat) := [[w106,w137,w163,w227,w262],[w106,w137,w165,w227,w252],[w54,w73,w106,w227,w262],[w106,w139,w165,w227,w256],[w106,w139,w165,w227,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_2 : LevelN true n76_T 4 n76_d4_2 :=
  levelStep_fast (nl := 1) (nx := n76_x3) (hintWords 64 10 [37]) n76_cfg n76_l3 n76_len3 rfl (by decide +kernel)
def n76_d4 : List (List Nat) := (n76_d4_0 ++ (n76_d4_1 ++ n76_d4_2))
theorem n76_l4 : LevelN true n76_T 4 n76_d4 := (LevelN_append n76_l4_0 (LevelN_append n76_l4_1 n76_l4_2))
def n76_x4 := toC16 n76_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len4 : 29 = n76_d4.length := by decide +kernel
def n76_d5_0 : List (List Nat) := [[w93,w139,w165,w198,w227,w230],[w14,w21,w93,w139,w165,w227],[w93,w139,w165,w198,w242,w255],[w93,w95,w139,w165,w206,w227],[w93,w106,w139,w165,w227,w255],[w104,w185,w198,w227,w262],[w55,w92,w139,w198,w227,w262],[w112,w189,w217,w227,w262],[w16,w104,w189,w227,w262,w264],[w18,w104,w189,w217,w227,w262],[w104,w189,w217,w227,w228,w262],[w0,w16,w104,w189,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_0 : LevelN true n76_T 5 n76_d5_0 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x85802010084a03,0xbc582e170b45a02,0x4f2413c9e30,0x12190c80a250]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_1 : List (List Nat) := [[w94,w139,w165,w227,w260,w262],[w16,w94,w139,w165,w227,w262],[w116,w139,w165,w217,w227,w262],[w106,w139,w165,w227,w260,w262],[w16,w106,w139,w165,w227,w262],[w16,w104,w139,w165,w228,w262],[w104,w183,w193,w227,w262],[w93,w139,w165,w206,w227,w246],[w93,w139,w165,w193,w227,w259],[w93,w139,w165,w193,w239,w245],[w93,w139,w165,w193,w230,w245],[w4,w104,w189,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_1 : LevelN true n76_T 5 n76_d5_1 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x7a4433198964033,0x804020100a4244,0xb8c6592c8080402,0xb89249248b85d23,0xd624]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_2 : List (List Nat) := [[w104,w189,w206,w227,w246,w262],[w104,w189,w193,w227,w259,w262],[w94,w139,w165,w214,w227,w262],[w106,w139,w165,w214,w227,w262],[w88,w93,w139,w165,w206,w227],[w93,w139,w165,w193,w213,w227],[w91,w93,w139,w165,w193,w227],[w86,w93,w139,w165,w193,w239],[w104,w114,w189,w206,w227,w262],[w88,w104,w189,w206,w227,w262],[w86,w106,w189,w206,w227,w262],[w104,w189,w193,w213,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_2 : LevelN true n76_T 5 n76_d5_2 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x9006250ec90061a,0x494346b]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_3 : List (List Nat) := [[w86,w189,w193,w216,w227,w262],[w86,w139,w165,w206,w243,w262],[w104,w185,w193,w227,w263],[w92,w139,w165,w193,w242,w262],[w92,w93,w139,w165,w227,w264],[w93,w116,w139,w165,w206,w227],[w0,w92,w93,w139,w165,w227],[w92,w93,w139,w165,w197,w227],[w93,w139,w165,w193,w239,w259],[w91,w93,w139,w165,w193,w239],[w21,w89,w93,w139,w165,w227],[w21,w93,w112,w139,w165,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_3 : LevelN true n76_T 5 n76_d5_3 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 128 9 [0x2f92081020408e83,0x3060682f5eb973f,0x1435a4d691e3c]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_4 : List (List Nat) := [[w92,w93,w139,w165,w193,w242],[w93,w112,w189,w206,w227],[w93,w104,w185,w193,w227],[w92,w93,w97,w139,w165,w227],[w93,w139,w165,w238,w255],[w99,w139,w165,w206,w227,w242],[w82,w104,w193,w227,w237,w262],[w77,w82,w104,w227,w250,w262],[w12,w77,w82,w104,w227,w262],[w82,w104,w193,w227,w229,w262],[w19,w82,w104,w227,w250,w262],[w12,w19,w82,w104,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_4 : LevelN true n76_T 5 n76_d5_4 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x238a050159403427,0x164b20224800008e,0x80402171249249,0x244d66b008b85c02,0x49895260110c8866,0x264ae4f]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_5 : List (List Nat) := [[w19,w82,w104,w227,w262,w264],[w0,w19,w82,w104,w227,w262],[w82,w104,w205,w227,w250,w262],[w28,w82,w104,w227,w250,w262],[w82,w104,w227,w255,w262,w264],[w18,w82,w104,w206,w227,w262],[w82,w104,w206,w227,w228,w262],[w0,w82,w104,w227,w255,w262],[w81,w82,w104,w193,w227,w262],[w81,w104,w193,w227,w262],[w79,w82,w104,w193,w227,w262],[w20,w82,w104,w193,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_5 : LevelN true n76_T 5 n76_d5_5 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x12651274d1253257,0x804592c8087c3e,0x11e5127170b80402,71]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_6 : List (List Nat) := [[w82,w104,w193,w227,w254,w262],[w78,w82,w104,w193,w227,w262],[w82,w104,w193,w227,w231,w262],[w104,w185,w227,w250,w262],[w22,w94,w104,w189,w227,w262],[w104,w189,w206,w227,w243,w262],[w94,w104,w189,w227,w255,w262],[w92,w104,w189,w227,w262,w264],[w104,w185,w227,w262,w264],[w18,w104,w189,w227,w255,w262],[w104,w116,w189,w206,w227,w262],[w2,w18,w104,w189,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_6 : LevelN true n76_T 5 n76_d5_6 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0xb8cc66170b87d29,0x2351a4b170b85c2e,0x4a89057178b0582e,0xbe4e5a93cac5f2a,0x164b45a2ccac5849,0xb13f2c160b05859,0xa096942412c]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_7 : List (List Nat) := [[w104,w189,w238,w255,w262],[w83,w104,w185,w227,w262],[w0,w92,w104,w189,w227,w262],[w12,w104,w185,w227,w262],[w0,w104,w185,w227,w262],[w104,w106,w189,w227,w255,w262],[w104,w189,w227,w228,w255,w262],[w91,w104,w189,w193,w227,w262],[w104,w184,w193,w227,w254,w262],[w104,w184,w193,w227,w262],[w104,w139,w165,w243,w255,w262],[w92,w94,w139,w165,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_7 : LevelN true n76_T 5 n76_d5_7 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x27ccc66331993e66,0x2453e2f3319a5c66,0xba5c2e4f8085866,0x804020127c5e2e,0xb85c49944bd3c9e,0xb85c2e4f8bc5c2c,0x27d3e9f9823d1e2e,0xbe505c160b13f31,0x96602f97964b249,0xbe645901ca49b31,0x4d0922f17cce5324,0xbe6a59538bcb22f,0x4a8d68a9b0cc9249,0x136]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_8 : List (List Nat) := [[w18,w92,w139,w165,w227,w262],[w104,w137,w163,w227,w262,w264],[w54,w73,w104,w227,w262,w264],[w18,w110,w139,w165,w227,w262],[w102,w139,w165,w227,w255,w262],[w0,w101,w139,w165,w227,w252],[w92,w139,w165,w238,w262],[w92,w106,w139,w165,w227,w262],[w0,w92,w139,w165,w227,w252],[w0,w90,w92,w139,w165,w227],[w92,w139,w165,w227,w228,w262],[w0,w104,w137,w163,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_8 : LevelN true n76_T 5 n76_d5_8 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x2c17379b8fc7e2c,0x10c032f129992201,0x27e7043]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_9 : List (List Nat) := [[w106,w137,w165,w227,w255,w262],[w0,w104,w137,w165,w227,w252],[w0,w54,w73,w104,w227,w262],[w54,w106,w139,w227,w255,w262],[w106,w139,w165,w227,w252,w255],[w139,w165,w198,w227,w256,w262],[w0,w104,w139,w165,w227,w256],[w104,w106,w139,w165,w227,w252],[w106,w139,w165,w227,w252],[w104,w139,w165,w227,w228,w252],[w104,w136,w162,w193,w227,w262],[w53,w72,w104,w193,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_9 : LevelN true n76_T 5 n76_d5_9 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x4e8b81e034e67338,0x79615612ce5613a,0x96760b248043d3b,0x940c069e0cc6625,0x134861e058cc6676,0x11c3c1e]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_10 : List (List Nat) := [[w18,w139,w165,w185,w227,w262],[w18,w139,w165,w186,w227,w262],[w139,w165,w185,w227,w228,w262],[w44,w72,w165,w193,w254,w262],[w134,w139,w165,w250,w252,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_10 : LevelN true n76_T 5 n76_d5_10 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 512 7 [0x20931234b48d2c]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5 : List (List Nat) := (((n76_d5_0 ++ n76_d5_1) ++ (n76_d5_2 ++ (n76_d5_3 ++ n76_d5_4))) ++ ((n76_d5_5 ++ (n76_d5_6 ++ n76_d5_7)) ++ (n76_d5_8 ++ (n76_d5_9 ++ n76_d5_10))))
theorem n76_l5 : LevelN true n76_T 5 n76_d5 := (LevelN_append (LevelN_append (LevelN_append n76_l5_0 n76_l5_1) (LevelN_append n76_l5_2 (LevelN_append n76_l5_3 n76_l5_4))) (LevelN_append (LevelN_append n76_l5_5 (LevelN_append n76_l5_6 n76_l5_7)) (LevelN_append n76_l5_8 (LevelN_append n76_l5_9 n76_l5_10))))
def n76_x5 := toC16 n76_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len5 : 125 = n76_d5.length := by decide +kernel
def n76_d6_0 : List (List Nat) := [[w21,w93,w139,w165,w198,w227],[w93,w139,w165,w198,w206,w227,w242],[w14,w93,w139,w165,w206,w227],[w93,w139,w165,w198,w227,w255],[w14,w104,w189,w206,w227,w262],[w104,w189,w198,w227,w255,w262],[w92,w139,w165,w198,w227,w262],[w16,w139,w165,w193,w227,w263],[w93,w139,w165,w217,w227,w250],[w12,w93,w139,w165,w217,w227],[w16,w93,w139,w165,w193,w227],[w104,w189,w217,w227,w250,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_0 : LevelN true n76_T 6 n76_d6_0 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x800520010080603,0x14080402c843e25,0x6a460201c883422,0x98000090890001a,0x80402128024524,0x603000000402,0x24001a158003400,0x240000000000000,0xa85400000245409,0x80402160085802,0xc00402928085802,0xc062f160000030,0x80425018080425,0xdc6c00004986ba3,0xf03c030f00c0403,0x10c861e0f000001e,0x1143400000008844,0x46230003445,0x7a3d0100c0203,0x4b001280000,0x1309400251280000,0x68004e26800004c,0x904a]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_1 : List (List Nat) := [[w12,w104,w189,w217,w227,w262],[w104,w189,w217,w227,w262,w264],[w0,w104,w189,w217,w227,w262],[w16,w104,w189,w193,w227,w262],[w16,w55,w104,w139,w193,w227,w262],[w89,w139,w165,w217,w227,w262],[w94,w139,w165,w217,w227,w262],[w104,w139,w165,w227,w260,w262,w264],[w16,w104,w139,w165,w227,w262,w264],[w18,w104,w139,w165,w217,w227,w262],[w92,w139,w165,w193,w227,w262],[w0,w104,w139,w165,w227,w260,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_1 : LevelN true n76_T 6 n76_d6_1 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x34000049c001a,0xa400278003448,0x532993c9e00,0x120b05725158aa54,0x164b24a251589449,0x128b44994168944a,0x68341a0d4a4944a,0x68352a0d068341a,0x68345b0d13c344a,0x126565c2c9649e4f,0x8063e0180c065c,0xc06031f00c9203,0x3f1f80c0603,0x3f0f0fe5728,0x1803e1f000003c1e,0x68341e2b0743a20,0xf43c36100825b2c,0x18466011096a5806,0x765d28968187a1e,0x40602949143c46,0x7a5e371b0000002,0x492e0f43c37]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_2 : List (List Nat) := [[w0,w16,w104,w139,w165,w227,w262],[w104,w139,w165,w193,w227,w258,w262],[w115,w139,w165,w193,w217,w227,w262],[w86,w139,w165,w193,w240,w262],[w93,w139,w165,w193,w227,w240],[w104,w189,w193,w227,w240,w262],[w93,w139,w165,w206,w227,w245,w264],[w0,w93,w139,w165,w206,w227,w245],[w93,w139,w165,w193,w205,w227,w245],[w28,w93,w139,w165,w193,w227,w245],[w93,w139,w165,w197,w206,w227,w245],[w93,w97,w139,w165,w206,w227,w245]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_2 : LevelN true n76_T 6 n76_d6_2 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x188660110cc43d30,0xc061e0dcac7a1e,0x680c49008786c1e,0x7e3f248100403,0x1900603000003663,0x201008dc6c00,0x24000900401,0x80402238080603,0x88e02010080402,0xc6592c8080532,0xc0649188000031,0x88023d011240049,0x2032011e86a666b,0x881019011a00734,0x47a1a998047a6b]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_3 : List (List Nat) := [[w84,w93,w139,w165,w193,w227,w245],[w21,w93,w139,w165,w193,w227,w245],[w93,w139,w165,w193,w206,w242,w245],[w104,w188,w193,w206,w227,w245,w262],[w104,w189,w206,w227,w245,w262,w264],[w0,w104,w189,w206,w227,w245,w262],[w104,w189,w193,w205,w227,w245,w262],[w28,w104,w189,w193,w227,w245,w262],[w55,w74,w104,w193,w206,w227,w245],[w94,w139,w165,w206,w227,w245,w262],[w4,w104,w139,w165,w206,w227,w262],[w139,w165,w193,w216,w227,w245,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_3 : LevelN true n76_T 6 n76_d6_3 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x1a26c602f00e6935,0x107a04028803e02,0x168ac591f8ac1272,0x170341a9c4dc1258,0x1b00739159cc065b,0x204404159d00402,0x86586e030ccb23f,0x7e6e6b370cc3a07,0x1878061e]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_4 : List (List Nat) := [[w104,w139,w165,w193,w227,w259,w262],[w104,w139,w165,w214,w227,w262,w264],[w0,w104,w139,w165,w214,w227,w262],[w86,w139,w165,w193,w206,w242,w262],[w86,w93,w139,w165,w206,w227,w264],[w0,w86,w93,w139,w165,w206,w227],[w86,w93,w139,w165,w193,w205,w227],[w86,w93,w139,w165,w197,w206,w227],[w86,w93,w97,w139,w165,w206,w227],[w84,w86,w93,w139,w165,w193,w227],[w86,w93,w139,w165,w193,w206,w242],[w86,w104,w188,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_4 : LevelN true n76_T 6 n76_d6_4 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x4d03c360180c3c1b,0x4e80c3d058d80d39,0xf416370302e765a,0x1ac44011e8f4925c,0x4f41019008f4353c,0x68fe011e9ac4403,0x180bd3f01cf8023d,0x591f8ac123d]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_5 : List (List Nat) := [[w86,w104,w189,w206,w227,w262,w264],[w0,w86,w104,w189,w206,w227,w262],[w86,w104,w189,w193,w205,w227,w262],[w55,w74,w86,w104,w193,w206,w227],[w104,w114,w139,w165,w206,w227,w262],[w86,w94,w139,w165,w206,w227,w262],[w104,w139,w165,w193,w213,w227,w262],[w86,w139,w165,w193,w216,w227,w262],[w104,w189,w193,w227,w255,w263],[w92,w139,w165,w193,w227,w263],[w104,w139,w165,w193,w242,w255,w262],[w93,w104,w139,w165,w227,w255,w264]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_5 : LevelN true n76_T 6 n76_d6_5 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x5083541a0024b05a,0x5100743159ccb65c,0x1b80e822c8fc1022,0x1b813403582c6c61,0xd83c0b3b514433a,0x783f439e82c0603,0x9120201d10061e,0x91249010080402,0x3f178080546,0x8042f0180c5e2f,0xdc6a37010089203,0xf4661b1b8dc0000,0xc7e3f248051547,0x926b1c5207a0b]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_6 : List (List Nat) := [[w18,w93,w104,w139,w165,w206,w227],[w92,w93,w139,w165,w193,w227,w262],[w0,w93,w104,w139,w165,w227,w255],[w93,w139,w165,w193,w216,w227],[w93,w104,w139,w165,w193,w227,w254],[w13,w93,w104,w139,w165,w206,w227],[w93,w104,w139,w165,w197,w227,w255],[w93,w104,w139,w165,w193,w227,w239],[w93,w104,w139,w165,w193,w239],[w93,w104,w139,w165,w193,w227,w230],[w21,w93,w104,w139,w165,w227,w250],[w12,w21,w93,w104,w139,w165,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_6 : LevelN true n76_T 6 n76_d6_6 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x4a8462282cd749,0x28e371b0080202,0xf4920b1c4929548,0x7cb23c2c80c934a,0xf006030100c0620,0x803e030180c0649,0xc06381d82c0734,0x114dc6ba49267d34,0x52c7a6b1c0e0a846,0xe6a0335890e049,0x124d02424cfa693f,0x90b23c2c80ce003,0xc063c0180c0649,0xcd6240180c4824,0xc923c01d34074c,0x1a048671e1240603,0x1f8d07e9b1ae401e,0x53c9b4e0f878bc49,0x2a078c020]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_7 : List (List Nat) := [[w93,w104,w139,w165,w193,w242,w255],[w93,w104,w189,w206,w227,w250],[w12,w93,w104,w189,w206,w227],[w93,w104,w189,w193,w227,w255],[w93,w99,w104,w139,w165,w206,w227],[w89,w93,w139,w165,w206,w227],[w93,w97,w104,w139,w165,w227,w255],[w83,w93,w139,w165,w227,w255],[w92,w93,w139,w165,w193,w227],[w93,w113,w139,w165,w193,w227],[w93,w139,w165,w193,w227,w254],[w93,w139,w165,w193,w227,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_7 : LevelN true n76_T 6 n76_d6_7 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x5407a6b910fc7e8a,0x1351a8d0009c0649,0x2200134444d,0x4400110880000,0x341a2a0680000,0x4e000d0000151,0x11c002a1511e8f,0x89200002391c00,0x124004924924b259,0x80402012400402,0x2015480490,0x11010081202c0603,0x900000040209a43,0xe2484905800014e,0x702635926a63d,0x92400358000154,0x52c0602010040603,0x4060000002a153,0x40000018089224,0xc0602008040201,0xc703b1c0ec783c,0x40201008040203,0xf12a034a80c0401,0x904824122587896,0xcd624121acd624,3]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_8 : List (List Nat) := [[w93,w139,w165,w193,w239],[w93,w139,w165,w193,w227,w230],[w21,w93,w139,w165,w227,w250],[w93,w139,w165,w206,w227,w242,w250],[w93,w139,w165,w206,w227,w242,w251],[w93,w99,w139,w165,w206,w227],[w93,w139,w165,w227,w250,w255],[w12,w93,w139,w165,w227,w255],[w77,w82,w104,w193,w227,w262],[w19,w82,w104,w193,w227,w262],[w3,w82,w104,w193,w206,w227,w262],[w82,w104,w206,w227,w250,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_8 : LevelN true n76_T 6 n76_d6_8 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x4023c018040203,0x4020100804023c,0xd2a03008040201,0x254069501a54063c,0xf12c3c4b0f12a03,0x904824122587896,0x4020100804486b,0x8047e3f1f8fc03,0x10c8643219f88643,0x1108644aa8808c43,0x1188843225548c43,0x10c4843218888646,0x11886432210eaa43,0x10c8844001108644,0xe0009800198cc43,0x1140038229148600,0x100646001188c00,0x1240603ab0f80803,0x100859020b80804,0x1249358ab8100804,0xab247020080803,0x10083f020109202,0x576b95bad0100804,0x56aae003e808067d,0x11a8d,0x68015faf0000000,0x13409]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_9 : List (List Nat) := [[w12,w82,w104,w206,w227,w262],[w82,w104,w206,w227,w262,w264],[w0,w82,w104,w206,w227,w262],[w82,w104,w193,w227,w255,w262],[w15,w82,w104,w193,w227,w262],[w82,w104,w193,w205,w227,w262],[w28,w82,w104,w193,w227,w262],[w89,w104,w189,w206,w227,w262],[w104,w189,w227,w250,w255,w262],[w94,w104,w189,w206,w227,w262],[w104,w189,w227,w255,w262,w264],[w18,w104,w189,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_9 : LevelN true n76_T 6 n76_d6_9 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x1f4349a000680000,0x8f47d6eb000,0x25349a000000000,0x2412592cd709209,0x580ac0924a689256,0x5841209049249249,0x68341a0d068341a,0x6812090d06ac41a,0x68341a2c966ba49,0x8fa4924926c61a,0x164b202015940564,0x402010080402,0x8920301d8ec000,0xc04030180ecc03,0xc06592c80cfa49,0x1cc9249000000603,0xc06592cd9c0603,0x57806030180c0603,0x80603b4124929a,0x5a804020100ad202,0x164b2023a00c0602,0x125355f010080402,0xac5600000001249,0x1200,0x245409000241200,0x198fa00150a80000,0x66,0x1f4fb6b271f4fa00,0xb0960016000fa4c,0x253a09049389a2f,0x6856929bdb6d831,0xac56312b024ac1a,0x2793c0904a48562b,0x1685960158ac636e,0x168596e161245f6f,0xb058592c8b05970,0xb0b449b88b0b0a0,0x5cc6337b90b13e2c,0x4a413610d0ac1209,0x23d1e09049504e28,0x562b158ac6371]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_10 : List (List Nat) := [[w83,w104,w189,w227,w255,w262],[w92,w104,w189,w193,w227,w262],[w104,w185,w193,w227,w262],[w12,w104,w189,w227,w255,w262],[w0,w104,w189,w227,w255,w262],[w104,w113,w189,w193,w227,w262],[w104,w189,w193,w216,w227,w262],[w104,w189,w193,w227,w254,w262],[w55,w92,w104,w139,w193,w227,w262],[w92,w139,w165,w227,w250,w262],[w22,w94,w104,w139,w165,w227,w262],[w104,w139,w165,w206,w227,w243,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_10 : LevelN true n76_T 6 n76_d6_10 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x1740027c042c,0x804024f8093e2f,0x2880402ba8093e02,0x804024900c06a2,0xc0402015947c02,0x4021f0080449,0x3f1f8080402,0xf8043e1f00aed6f,0x5d53e02928b00565,0x5185e02170085c02,0x27c582c4fd489202,0xf8b23e1711c7c2e,0x27ed62c171647c3e,0x5e13f701627c5d77,0x49170bc5c2c,0xfa004f8bc002c,0x1f6ee553e8000000,0x154a852001f4a67d,0x27d3f7a4fa7d3f79,0x5d8b89fb18b0589f,0x27d3f782e27c922f,0x124925c2da8cb259,0xc8e030180cb85c,0xc06000180c62a4,0x88e030180cd849,0x592c9240603,0xc06032380c9231,0x124060301d100603,0xc06592c91c0649,0xc0739248c49031,0xbc5047b40080603,0x11c922fbdce40603,0x1648e47bedf08e47,0x124622f188bc6259,0xfc043e249240603,0x6600330fc6f26,0x26000663310c8666,0x800c601b8d86c00,0x1a8a3319876d86b,0x17eb69ac6809]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_11 : List (List Nat) := [[w94,w104,w139,w165,w227,w255,w262],[w94,w139,w165,w227,w255,w262],[w101,w139,w165,w227,w255,w262,w264],[w92,w104,w139,w165,w227,w262,w264],[w92,w139,w165,w227,w255,w262,w264],[w92,w139,w165,w227,w262,w264],[w104,w137,w165,w227,w255,w262,w264],[w54,w104,w139,w227,w255,w262,w264],[w18,w104,w139,w165,w227,w255,w262],[w104,w116,w139,w165,w206,w227,w262],[w2,w18,w104,w139,w165,w227,w262],[w0,w101,w139,w165,w227,w255,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_11 : LevelN true n76_T 6 n76_d6_11 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x5b8d638bfcb2fc06,0x1acd66b198cc666b,0xe042ac05898166b,0x18d6060082c6c38,0x4036fbf8da9037,0xdf00361b0d80201,0x1859811fab40c36,0x1141780030cc0f82,0x5ca920b1b4b8dd71,0x114163303ab00d83,0x614020b1b82f0973]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_12 : List (List Nat) := [[w101,w139,w165,w193,w227,w252,w262],[w83,w92,w139,w165,w227,w262],[w0,w92,w104,w139,w165,w227,w262],[w0,w92,w139,w165,w227,w255,w262],[w92,w139,w165,w193,w227,w252,w262],[w90,w92,w139,w165,w193,w227,w262],[w12,w92,w139,w165,w227,w262],[w0,w92,w139,w165,w227,w262],[w17,w92,w139,w165,w193,w227,w262],[w104,w137,w163,w193,w227,w262],[w0,w104,w137,w165,w227,w255,w262],[w104,w137,w165,w193,w227,w252,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_12 : LevelN true n76_T 6 n76_d6_12 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x614020b0082c1606,0xdc6e00006180037,0x186f87012480602,0x6201601bb5286e49,0x6206e36010080237,0xdb1202000d86e36,0x1188c00000dc6e00,0x6286e371b8dc6e37,0x71201008d86c37,0xdc6c02018046e01,0xd40402010080401,0x8042e010080402,0x804021f0d40402,0x62f022e170fc6a3f,0x780d8dc59700d8c,0xc68d4b23e]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_13 : List (List Nat) := [[w54,w73,w104,w193,w227,w262],[w0,w54,w104,w139,w227,w255,w262],[w0,w104,w139,w165,w227,w252,w255],[w104,w139,w165,w193,w227,w256,w262],[w0,w104,w139,w165,w227,w252],[w109,w139,w165,w193,w227,w262],[w100,w139,w165,w193,w227,w254,w262],[w91,w104,w139,w165,w193,w227,w262],[w91,w139,w165,w193,w227,w254,w262],[w91,w139,w165,w193,w227,w262],[w104,w136,w165,w193,w227,w254,w262],[w53,w104,w139,w193,w227,w254,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_13 : LevelN true n76_T 6 n76_d6_13 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 1024 6 [0x8020d43f00835,0x833008020083f,0x639821004000802,0x640676380627d8f,0x1806614010780b,0x19e0a1258d17188,0x124490780107991,0x2d9464c2602d92,0xe0380e02602c26,0x2cc490e03865438,0xcc331d8b22d0b1,0x781e0799200476,0x124b32d00100449,0x16459164592d0b3,0x8020083300802,0x164351640200402,0x2c761244910040,0x78011d83600c03,0xdc0300c370d803,0xc0102c765ed3e,0x4360dc360dc36,0xc020040300c01,0xd8370d83c0f003,0x19c690780307837,0x1970783311d96]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_14 : List (List Nat) := [[w0,w139,w165,w208,w227],[w139,w165,w185,w227,w250,w262],[w139,w165,w185,w227,w262,w264],[w18,w139,w165,w189,w227,w255,w262],[w2,w18,w139,w165,w189,w227,w262],[w12,w139,w165,w185,w227,w262],[w0,w139,w165,w185,w227,w262],[w139,w165,w184,w193,w227,w254,w262],[w139,w165,w184,w193,w227,w262],[w18,w41,w139,w165,w227,w255,w262],[w2,w18,w41,w139,w165,w227,w262],[w139,w146,w165,w193,w227,w254,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_14 : LevelN true n76_T 6 n76_d6_14 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x2f57a1e0f1cce61e,0x743c1e00818021e,0x1cd7a735f8783c1e,0x2fce6bf008040201,0x2f58001008040273,0xb80201008057ac0,0x1f4fa7d3e8bad6c5,0x10c867d259f4faaa,0x5c15a2c178b0587d,0x168b40100804582c,0x27f302c160b00201,0x283320603662e22c,0x3145c9f179f45973,0x1188c7d3e9f45d77,0x27c582c4fe693e9f,0x402014fa7ef0ca,0x1d80676059daf801,0x11efa69238bda201,0xbc0203008bda247,0x33c92d117b4402a7,0x19d81676]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_15 : List (List Nat) := [[w41,w139,w162,w193,w227,w254,w262],[w44,w139,w165,w193,w254,w262],[w59,w139,w165,w193,w254],[w132,w139,w162,w165,w193,w254,w262],[w53,w132,w139,w165,w193,w254,w262],[w57,w139,w165,w206,w227,w250],[w134,w139,w165,w250,w255,w262],[w134,w139,w165,w193,w227,w252,w262],[w134,w139,w165,w193,w254,w262],[w0,w139,w165,w210,w227],[w137,w139,w163,w165,w227,w262,w264],[w107,w139,w165,w227,w255,w262,w264]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_15 : LevelN true n76_T 6 n76_d6_15 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 1024 6 [0xc0300ce507833,0xc0100c6900c3c,0x2c0b3b19b00c3c,0xf001004010040b,0x4010043c00401,0x4010040100401,0x2c3c3c4f10f001,0x3c8f21240b1d876,0xf00b0f0760f049,0x3cc7602cf10f0f2,0xf03c00c7602c0b,0x1d80b1d80311c67,0x8600b1d80311c49,0x4310c4310c67,0x198fe0000000000,0x1980b1989819866,0xcc661989819866,0xc336706667104,0x11c030f00300c03,0xd070f00300403,0xcc1b0cc330cc33,0x2c0b02c0b02c0b,0x1d8010180102c0b,0x3007602c0b02c0b,0x4010045c2f4bd,0x47602c0b1d801,0x2c0b1d80100401,0xb0010040100476,0xd83d6043d]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_16 : List (List Nat) := [[w54,w73,w139,w165,w227,w262,w264],[w0,w137,w139,w163,w165,w227,w262],[w0,w137,w139,w165,w227,w252],[w0,w107,w139,w165,w227,w255,w262],[w0,w54,w73,w139,w165,w227,w262],[w43,w139,w165,w193,w227,w254,w262],[w56,w139,w162,w165,w193,w227,w254],[w56,w139,w165,w193,w227,w254],[w136,w139,w162,w165,w193,w227,w262],[w108,w139,w165,w193,w227,w254,w262],[w53,w72,w139,w165,w193,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_16 : LevelN true n76_T 6 n76_d6_16 :=
  levelStep_fast (nl := 125) (nx := n76_x5) (hintWords 512 7 [0x2c3c0bc5a7f0436,0x180c1e198783c1e,0x1d8b8b32e6140c06,0x47a3d009d80201,0xdc7a3d19970b98d,0x1d88f8e1b99c020b,0xf0783c0f478ec03,0x394920100804021e,0x783d1e1e0f21649,0x6588e69238f0781e,0x65cd2471b0d80603]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6 : List (List Nat) := ((((n76_d6_0 ++ n76_d6_1) ++ (n76_d6_2 ++ n76_d6_3)) ++ ((n76_d6_4 ++ n76_d6_5) ++ (n76_d6_6 ++ n76_d6_7))) ++ (((n76_d6_8 ++ n76_d6_9) ++ (n76_d6_10 ++ n76_d6_11)) ++ ((n76_d6_12 ++ n76_d6_13) ++ (n76_d6_14 ++ (n76_d6_15 ++ n76_d6_16)))))
theorem n76_l6 : LevelN true n76_T 6 n76_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n76_l6_0 n76_l6_1) (LevelN_append n76_l6_2 n76_l6_3)) (LevelN_append (LevelN_append n76_l6_4 n76_l6_5) (LevelN_append n76_l6_6 n76_l6_7))) (LevelN_append (LevelN_append (LevelN_append n76_l6_8 n76_l6_9) (LevelN_append n76_l6_10 n76_l6_11)) (LevelN_append (LevelN_append n76_l6_12 n76_l6_13) (LevelN_append n76_l6_14 (LevelN_append n76_l6_15 n76_l6_16)))))
def n76_x6 := toC16 n76_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len6 : 203 = n76_d6.length := by decide +kernel
def n76_d7_0 : List (List Nat) := [[w139,w165,w198,w217,w227,w262],[w93,w139,w165,w198,w206,w227],[w104,w189,w198,w206,w227,w262],[w14,w104,w139,w165,w206,w227,w262],[w104,w139,w165,w198,w227,w255,w262],[w139,w165,w193,w217,w227,w263],[w93,w139,w165,w193,w217,w227],[w104,w189,w193,w217,w227,w262],[w55,w104,w139,w193,w217,w227,w262],[w104,w139,w165,w217,w227,w250,w262],[w104,w139,w165,w217,w227,w262,w264],[w104,w139,w165,w193,w227,w260,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_0 : LevelN true n76_T 7 n76_d7_0 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 512 7 [0x140805020100804,0x100a04028100a04,0x100805020140805,0x140805020140805,0x100a04028100a04,0x180003010080605,0x180c06000740c06,0xc0c02018183c06,0x806020f80c041b,0x100a1f000800006,0x680805028100a04,0x9006230d0881022,0x96420001c800402,0x100a04020100800,0x140805020140805,0x140805020100a04,0x100a04028100a04,0x880003010080605,0x48c0403004883419,0x68121c020084803,0xc081c018101227,0x9c0800020000828,0x24081a0e0a40829,0x101202020240604,0x105409020240800,0xc0402018240809,0x6801240d0241200,0x80609158681209,0x85403010c40725,0xa8002b000a80403,0x2c001a038000e00,0x1a040003400,0x3a06000006400,0xcc0000000cc6600,0xd00000038000000,0xc801220c8000017,0x646419000000124,0x804020c8640000,0x80002058980435,0x80406010080400,0x872380100a4c02,0xa4a350148c7402,0x8043b010080402,0xc7038000007635,0x100804020087603,0x140805020140805,0x780a04028100a04,0x100a040f0100a04,0x140805020140805,0x1408050f0100a04,0x78000301008061e,0x783c1a00078341f,0xc3c02018783c1a,0x806020f00c0527,0x100a1e00078001e,0xf40805028100a04,0x4063d1e8f47a3d,0xf47a00018040402,0x100a04020100800,0x140805020140805,0x140805020100a04,0x100a04028100a04,0x7c0003010080605,0xf40403004a43528,0x107c1c0200a5403,0x11c061c0d010381a,0x1200800020000847,0x128081a0e124081c,0x107c02020f80604,0x107e3e020f80800,0xc0402018fc083e,0x68012c0d4ac9400,0x8064a9706a5a4a,0x89203014bc063e,0x1240048000f80403,0xfc0805020140a05,0x140a05020100a05,0x143c3f029640a05,0x7c7e59020100a05,0x164b3301f8fc7e20,0x6400000007e20,0xbc21,0x4c43e00000180c00,0x11000000f8780000,0x958c80128,0x7c3e000007c641f,0x128be5f100803400,0x743a6100884c04a,0x1583c1e0f0807a61,0x180c06100807a3d,0x17e5a5f254c84056,0xfc7e20100fc7e4a,0x8040209a4cc4020,0x8041a0d4d44020,0x80c06010086a02,0x400010783c02,0x783c02014d80402,0xf86a021e8f40402,0x87e02010080402,0x4de6600000fc6a02,0x11240603]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_1 : List (List Nat) := [[w16,w104,w139,w165,w193,w227,w262],[w104,w139,w165,w193,w215,w227,w262],[w21,w104,w139,w165,w193,w227,w262],[w17,w104,w139,w165,w193,w217,w227,w262],[w139,w165,w217,w227,w262,w264],[w139,w165,w193,w215,w227,w262],[w104,w139,w165,w193,w227,w240,w262],[w85,w86,w139,w165,w193,w227,w262],[w85,w93,w139,w165,w193,w227],[w85,w104,w189,w193,w227,w262],[w139,w165,w193,w206,w227,w245,w263],[w93,w139,w165,w193,w206,w227,w245,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_1 : LevelN true n76_T 7 n76_d7_1 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 512 7 [0x406031080c0603,0xc0649018080603,0xc36060180c7803,0xcc0003018cc3c03,0x7806030a8000603,0xf0072a1e80c0727,0x4c079fb0180c072f,0xc06039c4d00000,0xc061f0300c063c,0xc3c030180c3c1e,0x54061d018040603,0x406030f0780603,0xc0603248f00601,0x803e03019647859,0x8040301ce44020,0xc044001008c002,0x80435010080403,0x83c1e010080c06,0x783c0201054041d,0xf86a02008040402,0x7cb2352c8080402,0x107b3a020804020,0x43c1f0100c341f,0x128403f1f9247a1e,0x1840c0603018945f,0xf47a3d1e9283a4a,0x180c06030180c06,0xf47a5f0e97cc206,0x180c06030187a3d,0x40c060d8180c06,0x180c06008180c06,0xf47a3d1e8180c06,0x183a06030180c06,0xc78031f00c0c3d,0xc0603018780606,0xc02031f00c7c03,0xf0061e1e0187801,0xf0843c210f0063c,0x40201018047801,0x783c1f030780601,0x40201008040206,0x40201018780203,0x80201008040201,0x6c3602010d40402,0x402198cc0402,0x8053b000080433,0xa6c02010080c02,0x4f0020201194ca02,0x80402014f46a02,0x84923501008ce02,0xcd021000004200,0x8060224800d003,0x804010000e6c00,0x146e36010027600,0x100a05020140804,0x6800002f15c0000,0x40060000100860,0xd80000020100a05,0x40403010040637,0x140a04028100805,0x80602018080604,0x10080501004073c,0x40204028140805,0x40200008040201,0x100a04020100800,0x100805020140805,0x140805020140805,0xc006b0d090bc00,0x808042380c7c47,0x80602018080647,0x88e030111c073d,0x108e1c021240403,0x81c0d010501a,0x124081c248100004,0x1000042b8103449,0x108e042c91c0847,0xd81a1895c0059,0xae490d0c4ae1a,0x100a05029240049,0x100804370000805,0x6e190140805,0x2c000b0b800de00,0x80600001b8dc00,0x1b804700000c3c00,0x2c006e00010086e,0xcc3a33371b4dc00,0x2032000082c0000,0x28340008f67f3e,0x40008]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_2 : List (List Nat) := [[w93,w139,w165,w193,w206,w227,w245],[w104,w189,w193,w206,w227,w245,w262],[w55,w104,w139,w193,w206,w227,w245,w262],[w104,w139,w165,w206,w227,w245,w262,w264],[w104,w139,w165,w193,w205,w227,w245,w262],[w28,w104,w139,w165,w193,w227,w245,w262],[w139,w165,w193,w206,w227,w241],[w104,w139,w165,w193,w214,w227,w262],[w86,w93,w139,w165,w193,w206,w227,w262],[w86,w93,w139,w165,w193,w206,w227],[w86,w104,w189,w193,w206,w227,w262],[w55,w86,w104,w139,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_2 : LevelN true n76_T 7 n76_d7_2 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 512 7 [0x146a2d128742,0x100a05028000208,0x100a04020100805,0x640022000000005,0xc000000020001a,0x80200018f40002,0x388000804,0x40e0000800,0x1c40071388000000,0xe347021c40800,0x3409000240000,0xc0000a4d20002b,0x88e00018f80002,0x560002012974a,0x20154c37014e249,0x158661d2c820b23f,0x5229a6e9f1b80e33,0x53cdc6da70244333,0x52a806e3b00c0633,0x1a03a7701d401019,0x1b8f002011b8da02,0x100804040669741,0x100a04028100a04,0x140805020140805,0x140805020100a04,0x100a04028100a04,0x80605020140805,0xcc34333e0000602,0x40201008040200,0xc0401018f40403,0x400010100c0401,0x8fa02010080200,0x2c1602010180c02,0x80402030080402,0x80400010000536,0x87a3d01008160b,0x80402010087c35,0x3f1a808043f,0x4490180aa551,0x47a080c8040008,0xd81607008001000,0x1faad55aa002a615,0x100805008001000,0x4028140805,0xc101a000003222,0x40600010f40400,0x568fd59ac55c0804,0x4020140a00,0x100800000000000,0x904800007d,0x87c020000c561a,0xac00040211c0600,0x3e8009200,0x20000800,0xfb5b3e800fa7d,0x202bc0000576b800,0x16410591f820147d,0x57c1681]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_3 : List (List Nat) := [[w86,w104,w139,w165,w206,w227,w262,w264],[w86,w104,w139,w165,w193,w205,w227,w262],[w104,w189,w193,w206,w227,w263],[w104,w139,w165,w193,w227,w255,w263],[w104,w139,w165,w193,w206,w227,w242,w262],[w93,w104,w139,w165,w206,w227,w264],[w93,w104,w139,w165,w193,w227,w255,w262],[w93,w104,w139,w165,w193,w205,w227],[w28,w93,w104,w139,w165,w193,w227],[w93,w104,w139,w165,w197,w206,w227],[w84,w93,w104,w139,w165,w193,w227],[w21,w93,w104,w139,w165,w193,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_3 : LevelN true n76_T 7 n76_d7_3 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 512 7 [0xd8c36004886a26e,0x572c207aa02cac07,0x2cec03b1020326e,0x57aac0b0180c6d63,0x10521a0221c3804,0xc081c018104e1a,0x2204e0002000081c,0x21c0604378103427,0x21c08000221c0404,0xac082b020ac5604,0xa8de00018080403,0x68566f0d000561a,0x1b007640100cde2b,0xac0403010ac0602,0x80402158005600,0x80439130080435,0x8000200008160b,0x5940402010780402,0xac835010f44c02,0x80438010080402,0xc7038000007035,0x47a343e0087003,0xd0100405812a633,0x140867020149201,0x100403b30681249,0x164b2592c82c1008,0x89188c0d0689224,0x907a3d1e9580222,0x22a8569f1580201,0x8c1023110204408,0x201022461251822,0x2010081259c1008,0xec7e7d1f8081768,0xe0760224802cc38,0x892021c00ad23d,0x8936ab38fc6a3f,0x16478590182c0608,0xc06020180c1019,0x641003018f00603,0xc0603040200603,0x50006010180c076b,0xc06491e00eac03,0x8076c040640603,0x1a004020100c0602,0x1a00402010040402,0xd4b202058081002,0xd40402010203259,0x2004020c8200402,0xd4047e015040408,0x2010080c8080449,0x6834592c964b208,0x204422462309224,0x8c3223110204408,0x4483d1e8f4ac01,0x23045572b508ac01,0x6432190c8891849,0xc496eb68643219,0xc0603b580c0602,0x18006600180ee16f,0xc92242c8f0b203,0x90bc03018f00603,0xe8803359800603,0x900603248f00759,0x8d0020100c0668,0x83c021000ae202,0x80449249646a59,0xa401f010086a02,0x1f80545011ac4002,0x5cee402011246a02]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_4 : List (List Nat) := [[w93,w104,w139,w165,w193,w206,w227,w242],[w93,w104,w189,w193,w206,w227],[w93,w104,w139,w165,w206,w227,w250],[w93,w104,w139,w165,w193,w227,w255],[w15,w93,w104,w139,w165,w193,w227],[w93,w139,w165,w206,w227,w264],[w93,w139,w165,w193,w205,w227],[w28,w93,w139,w165,w193,w227],[w93,w139,w165,w197,w206,w227],[w84,w93,w139,w165,w193,w227],[w21,w93,w139,w165,w193,w227],[w93,w139,w165,w193,w206,w227,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_4 : LevelN true n76_T 7 n76_d7_4 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 512 7 [0x47a6b90924ce34,0x124100404012b546,0x5d03419028100805,0x16510271389c0403,0x124441a441640804,0x80449019243422,0x100049248000649,0x68081c0d011101c,0x12406040e00c081c,0x88081a000100004,0x111002022200604,0x80403022200800,0x2ec1aba8880003,0x20044901ddc0403,0x9032320c8001600,0xc80000005e03372,0x10c0000941100000,36,0x2f219000003222,0x2ea32,0xd47e02058084c1a,0x89200ba5eadc3f,0xec04021a8080402,0x57b1c0080523,0x87a02010080002,0xaee35015f00402,0x2010080402,0xc06032480c0603,0x806030080c077d,0x16478590182c0693,0xc78030180c9224,0x1ad2603018912803,0x12478030000c0003,0x40201000000603,0x40201008040201,0x40201008040201,0x2304408040040201,0x889201008040222,0x44422110884449,0x230ce8c338040201,0xf4020146088448c,0x40201008040201,0x204408110207a01,0x4780300804066b,0x40201008047801,0x40201008040601,0xc0201008040601,0x200608018f00695,0xd2a030180c0603,0xf006081e0207895,0xd2c3c4b0f0063c,0x201003008040201,0x5f80203040201019,0x40201010040203,0x80402008040202,0x40435010d40402,0x1a00202008040401,0x80201010040202,0x402011a8040235,0x40201008040201,0x810021a8092002,0x206a90012400408,0x212e354b8d41035,0x40208040203208,0x40201008040201,0x40201008041001,0x883201008040201,0x4442211088448c,0x889222248040201,0x4020146088448c,0x4028c33a30ce01,0x644419008f40201,0x47a0100888d619,0xc0601008040201,0xc78031e00c0603,0x406010080c0201,0x4020101e02fe01,0x4023c018040203,0x4020100804023c,0xd2a03008040201,0x254066001978063c,0xf0c03c2f0f12a03,0x180485e302587896,0x8040100804bc6b,0x86a021a8080402,0x40401008080201,0x40202008040581,0x40235008046a02,0x40201008040201,0x7c0435012400401,0xd52002480084002,0x25c6a971a8806a1f,0xd03e6b106083e20,0x40201008046801,0x140000000040001,0x140805020100a04,0x68338411068d783,0x47a3d00888106b,0x80602008040601,0x8047a3d]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_5 : List (List Nat) := [[w93,w98,w139,w165,w193,w206,w227],[w93,w139,w165,w206,w227,w250],[w93,w139,w165,w193,w227,w255],[w15,w93,w139,w165,w193,w227],[w82,w104,w193,w206,w227,w262],[w104,w188,w193,w206,w227,w262],[w104,w189,w206,w227,w250,w262],[w104,w189,w206,w227,w262,w264],[w104,w189,w193,w227,w255,w262],[w15,w104,w189,w193,w227,w262],[w104,w189,w193,w205,w227,w262],[w28,w104,w189,w193,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_5 : LevelN true n76_T 7 n76_d7_5 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 512 7 [0x201008040001,0x140804028000200,0x880000020140a04,0x6080d0000019,0x203000087a02,0x7a00008000000,0x2306400218880000,0x60886431210c6443,0x88860021e0c0043,0x4400c28648619,0x43001100032,0xc84400110000000,0x64320010c6444,0x6188800460c84432,0x1108644218004843,0x8023d010201008,0xf47a011a8047a35,0x47a3d000f47a01,0x40402008047a00,0xec043501240043d,0x80002000087002,0xe06a3b1a8080402,0x80435000d46400,0x30e38c30ec0035,0x402011e808043d,0xc0201018040203,0xf0063c0180c0603,0xf402010080c0203,0x4023c018040203,0x4020100804023c,0xd2a03000040200,0x69301a50063c,0x1263c4a0f00003,0x24c4894000007832,0x10340904810006b,0x6240404c400c0809,0x1649204c50100004,0x7034042c8113404,0x103803020703404,0x100004000103803,0x8061c24810389a,0x630358b048000602,0x271c1ac68243400,0xc059001e3c0403,0x26801920100c0591,0x164b2272c9649200,0x9c4e09148244e59,0x1c8b2592c8fcb259,0x1644e592cd6ce547,0x164b2592c964b259,0x164b2592c964b259,0x164b2592c964b259,0xa8122b2c964b259,0x164b2592c824562b,0x164b23f2c964b259,0x164b2592c964b259,0x2716092c964b259,0x504b004ac9c00,0x1209000000000,0xa40029138032609,0x1f412093e8241375,0x2400093e9f41200,0x24fa2a049f4127d,0xc4979427000127d,0xa85409048241200,0x245609150a8562b,0x241209150005600,0x160138d048245609,0x520ac282c16a5a5a,0x9c4e271389eb856,0x6541209048241249,0x241209048241209,0x241259048241209,0x24120904824b209,0x1686258cb168b009,0x24562b158ac562b,0xac5609048241209,0x24120904824562b,0xfb1e3e048ac1397,0xb309f014945802,0x87c02010000400,0x12405641780b3202,0x1f4007d161f45977,0xb343e1f0f8007d,0x1f47e3e1f1f47c02,0x27f282c000fcfa3e,0x27c58020127c019b,0x11c8e2cce27f2c2c,0x1247c49000bc0047,0x67406031f0087c02,0xcfa470180c8e03,0x11d46035000c8e47,0x11c06472380c7c47,0xa1400323e408e49,0x60001a954603,0x280924901a949203,0xfa7d001f5407d,0xb27d239f4b247,0x28146003628c62a0,0x9200501254631,0xa4e60323e448e49,0xf3c030189c4e03,0xebc03a500c8e03,0x1cce6491380c4e27,0x11c8e732380ce673,0x1645673239cc8e03,0xa8e6032c9cc5673,0xac54731580c562b,0xac562b398ace62b,0x11c8e03cf91c0673,0xac562b158ac8e2b,0x8043e012940402,0x1d0043e1f008e83e,0x1b07c02158ac042a,0xf85647158f87c02,0x9c04293a0087d92,0x9c04a80152c0427,0x1d0e8742489c0427,0x16456741f1d07c74,0xa8e82b2c9d05674,0xac5674159d0562b,0x562b158ace82b]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_6 : List (List Nat) := [[w104,w138,w165,w193,w227,w255,w262],[w55,w74,w104,w193,w206,w227],[w55,w104,w139,w193,w227,w255,w262],[w89,w104,w139,w165,w206,w227,w262],[w89,w139,w165,w206,w227,w262],[w104,w139,w165,w227,w250,w255,w262],[w94,w104,w139,w165,w206,w227,w262],[w94,w139,w165,w206,w227,w262],[w104,w139,w165,w227,w255,w262,w264],[w18,w104,w139,w165,w206,w227,w262],[w92,w139,w165,w193,w206,w227,w262],[w101,w139,w165,w193,w227,w255,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_6 : LevelN true n76_T 7 n76_d7_6 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 1024 6 [0x8020080b00802,0x80200802008a9,0x108aa008020083f,0x8020080200802,0x16459008020fc02,0xc030fc3f00000,0x10051640400859,0x164590148716405,0x14590145916405,0x10590145901459,0x10591640421859,0x164041640416459,0x88041640416404,0x164040200801019,0x53004164590103f,0x164591645957c04,0x88080201908808,0x164591643f16459,0x1f4aa1f4aa0bc3f,0xfc3f0fc3f0fc3f,0xe8aa2a8350d43f,0x2c3f099a00fc26,0xe0590fc3f0fc3f,0xfc380ec3f1643f,0x1643f0e0591643f,0x180002459,0xc8000000002008,0x4c42100000,0x8421,0x2c0b00000,0x1930c8005e419,0x190c81900000,0x2c0b0001906400,0x2c3202c0b0c800,0x2c0b0000b02c0b,0x2c0b02c0002c0b,0x90000b02c0b,0x90000900032,0xb0000000000,0xa0c80a0c80b,0xc80b0c8000c832,0x2c0b02c0b0000b,0x2c0b02c0b02c00,0xb0000b0000b,0x1c001987d00000,0xcc0019800,0x2c000000601800,0x6018000000b,0x2c00001a110000,0x186110000000b,0x198660000065032,0x260000ec0010000,0xe0000ec3210032,0xec3b0e03808400,0x24080280602409,0x8d4e68da208408,0x240a0281a06808,0x85320845608409,0x1594d1582108421,0x20080200802161,0x6540a0242302023,0x2008020080240a,0x240a02008085a4,0x200a0240902009,0x846b0842108421,0x1ac331ac331ac6b,0x200802c0808c08,0x240a024080200b,0x24560242102421,0x24080240802456,0x28ab0282102821,0x280802808028ab,0x8421085a508421,0x20080200802008,0x2b4ad0200802008,0x1c330cc070b02c,0x69c06018064cda6,0x2c0b098016a5a8,0x98260f40159c0b,0x694266900601806,0x6a82c2b5962b42c,0x9d4380e03f0fe76,0x2b0380e03f0fdab,0xe0380e1ac0e021,0x6b4070cc380e038,0x84070cd4e0cc07,0x281a02009025ae,0x1935118090240a,0x1c33118210181d,0x2c08118070cc33,0x246b1196802c0b,0x20080240a65c0a,0x2008085ac02008,0x14040100502008,0x80b0100501404,0x80100c0200806,0x10020080201802,0x8010100300800,0x802008020080b,0x8360d40200835,0xdc36100360d802,0x8360083600800,0xd4020080200836,0x8020180600802,0x20000202c0b,0x2c020093600802,0x3d004020080b,0x6c00300daf69800,2]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_7 : List (List Nat) := [[w92,w104,w139,w165,w193,w227,w262],[w92,w139,w165,w193,w227,w255,w262],[w92,w139,w165,w193,w227,w262],[w104,w137,w165,w193,w227,w255,w262],[w54,w104,w139,w193,w227,w255,w262],[w17,w104,w139,w165,w193,w227,w255,w262],[w104,w139,w165,w193,w227,w252,w255,w262],[w104,w139,w165,w193,w227,w252,w262],[w1,w104,w139,w165,w193,w227,w262],[w104,w113,w139,w165,w193,w227,w262],[w104,w139,w165,w193,w216,w227,w262],[w139,w165,w193,w216,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_7 : LevelN true n76_T 7 n76_d7_7 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 1024 6 [0x8020080600802,0x8021240300802,0xd8020083500802,0x9b10dc0200926,0xdc020080000800,0x97c5a40200965,0x9ac020080266435,0x6c9a70000068035,0x87d0080200802,0x8060080b00835,0x8020080100800,0x8020080b00801,0xd4020083500802,0xd8020083710040,0x9b4008366cda8,0x8020080200837,0x8370083500835,0xd8330080000836,0xdc02005b500801,0xd4020f80200402,0x20f8020f802,0xf8020f80200002,0xc8001083510835,0x108351083500035,0x1b60dda10d800,0xd9b70dda90d837,0x8026e0000dc00,0x8350080200806,0x8020080200002,0xf8350080200802,0xfc020080200802,0xd402009b900835,0xdba6a8000003f,0x8020d4026ec03,0x8350f8020d402,0x802008020d43f,0x8060080200833,0x8020080200802,0x100400fc026f002,0x867008696f5ab,0xe03b0080102c02,0x6e03d02c0700803,0x1243f0fc490040b,0x4020780202c06,0x40b6d006019b0,0xd4496ec3f0083e,0x6f8380ec67a183f,0x2cb20f8b110802,0x2c26018390183a,0x4760cc331d80b,0x4490781e079bf,0x2c0b02c2600401,0x124420f80100449,0x16459164590f842,0xe03b1645916459,0xe0380e0380e03b,0x8490e0030e1c0,0x9c10080200802,0x8020080200402,0x8ac0080200802,0x8350080200838,0x2c020080601802,0x878008330080b,0x4020080b02c02,0x8020f83500801,0x983a1643516402,0xc0100c0309826,0x840300c3c00c03,0xc680840300c21,0x1a00300c0000c00,0x97d1240300c68,0x6743c00c4900c03,0x1243c19c0300c03,0xc031a02100000,0x7c2000c030f003,0xc030781e00c03,0xd6300d4f00c01,0x800300c1e07803,0xc036783c00d6b,0xc030803c08003,0xd50080200801f,0x11c030080300c03,0x7803078030f003,0x11c0300c0300c03,0xc1e0780311c03,0x783c0783c0781e,0x1a43c00c3c0f003,0xf01e0783c1a43c,0x781e078030781e,0x781f0781e00c1e,0x781e0781e0781e,0xc1e078030781e,0x781e0040307833,0x781e0041e07803,0x781e]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_8 : List (List Nat) := [[w104,w139,w165,w193,w227,w254,w262],[w139,w165,w193,w206,w227,w244,w262],[w104,w139,w165,w193,w227,w253,w262],[w104,w115,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w208,w227,w262],[w25,w139,w165,w227,w262,w264],[w11,w139,w165,w206,w250,w262],[w139,w165,w189,w227,w250,w255,w262],[w139,w165,w189,w227,w255,w262,w264],[w18,w139,w165,w189,w206,w227,w262],[w139,w165,w185,w193,w227,w262],[w26,w139,w165,w193,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_8 : LevelN true n76_T 7 n76_d7_8 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 1024 6 [0xe80b2c8472c469,0x2c0b098760e476,0xcc030cc0b1d803,0x781e541c21d833,0x9801715c470c1e,0x5f8015b00b02c0b,0xc471a59f1a447,0xf0380e29271803,0xec380e1c7a443c,0xc380e0380ec38,0x14020e0380e003,0x10590000401404,0x590c80501005,0x2c060000600000,0x6e1b80002c00,0xc060000200c00,0x6e1b80200400,0x400000,0x4000100b02c00,0x8021f40200802,0x2c0b0080201806,0x8020000200002,0x4020080201802,0x80202c0b00802,0x83e0d40200401,0x8590080200802,0xe000000590d402,0x4020e00300838,0x1240b1253a02cb9,0x124040080306809,0x1ccbd1cc4712467,0x4011cc0601873,0x1cc471cc4700401,0x18bd0040100401,0x401004012f406,0x4012f4692f469,0x4010040100401,0x78be0181e00401,0x401004010181e,0x4017200107801,0x4010040107801,0x41e0040100401,0x18060180600401,0x18060180601806,0x406018060181b,0x18060040601806,0x24090180601806,0x24090240902409,0x18060f43d0f43d,0x280a0280a01806,0x18060f43d0f43d,0xf43d0f43d01806,0x74060180601806,0x1f47d1f4060f406,0x12c7d2a87d2a87d,0x247d0cc4e1f433,0x30c0b1f4091f40b,0x2a87d0247d3087d,0x247d0247d0247d,0x247d0247d0247d,0x24aa028aa0287d,0x28aa028aa024aa,0x30c0902409024aa,0x24c330cc2308c3,0x93080902409,0x1f47d1f40065032,0x2a87d000001f47d,0x1f47d1f4070007d,0x1f4061f40b00033,0x187d1f5c91387d,0x1f40b1f4441f406,0x3182c12c7d0b07d,0xb1962b42c31cc7,0x1c2c2b42c0b02c,0x7285a0b0070cc2c,0x42c018060b006,0x18060b00102c0b,0x319cb0b0582802c,0xcc2c3182c0b0c6,0x25cc3200702407,0x65c0a024bc2f009,0x240a0240902409,0x18090183311809,0x1c33024071181d,0x321cb1180b02c46,0xf83e2f0bc2f0bc,0x1f43e2a87d66842,0xb07d0f87d0f83e,0x1f47d1f47d0b07d,0xf87d0f87d0f87d,0xb0aa2b4aa0f8aa,0x1087d2a8aa1f4aa,0xb02c27caa108aa,0x4470f83e1f49f,0xf83e0f8010f87d,0x7349f7242c1f401,0x7389f7282c27c7d,0x78491f42f1f42c,0x2f4bd0781e1cc73,0x781e1cc730781e,0x781e0781e11c1e,0x11c010781e1cc01,0x1cc731cc732f473,0x787311c7311c73,0x1cc732f47307873,0x78bd1a4bd1a4bd,0x2f873078bd078bd,0x7873078730781e,0x781e078730781e,30]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_9 : List (List Nat) := [[w139,w165,w189,w193,w227,w254,w262],[w41,w139,w164,w193,w227,w255,w262],[w41,w139,w165,w227,w250,w255,w262],[w41,w139,w165,w227,w255,w262,w264],[w18,w41,w139,w165,w206,w227,w262],[w41,w139,w165,w193,w227,w254,w262],[w44,w139,w165,w206,w227,w262,w264],[w44,w139,w165,w193,w205,w227,w262],[w139,w165,w220,w227,w262,w264],[w139,w165,w193,w218,w227,w262],[w59,w139,w165,w206,w227,w264],[w59,w139,w165,w193,w205,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_9 : LevelN true n76_T 7 n76_d7_9 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 1024 6 [0x2c84711d9f1a447,0x1a4472c44711c47,0x11c0b1d87602c69,0xcc3311c4702c76,0x11c1e741cf11c76,0x2c0b004470781e,0x318c631cc631c01,0x318c631847334c6,0x35cd7108350d4c6,0x35cd735c7d1f4d7,0x35cda364aa2a8d7,0xd6358d6358d7,0x7d00000,0x70000000033,0x60000b00006,0x440000b000db,0x661983200000,0xaa364aa36caa,0x364da2b4dc000ad,0x1c2c0b0262b4d9,0x18062b4072b433,0x2b40102c0b004e0,0xb02c2b4ad01806,0x2b4d735cad380ad,0x369d12b4df33cad,0x28ad368ad2b4da,0x25d2374070cc07,0x24080281a21009,0x1c460180611809,0x2c0b1180702833,0x2100a0240902846,0x21084210dd7440a,0x2ccb11c261a484,0xcc691d80b1d876,0x1a40b1d8691a433,0x2c0b0069e0781e,0xc6911c471a401,0x36869750691a403,0x368da364da364da,0x368da3680300cda,0x24090d00701c02,0x1c0101806004ea,0x2c0b0040701c07,0x158070180601c01,0x2c0701c0701cab,0x2c0701c0701c0b,0xc7300c0300c07,0xc0b00c0600c3c,0xc0b00c0300c03,0xc0100c0b00c76,0x2c0300c7600c3c,0x7540b00c0b02c0b,0xb0560080300c03,0x1806018060b0e0,0xf43d01c0701c07,0x1806018060f43d,0x1c070180601806,0xf43d0f43d01c07,0x18060180601806,0x4060180101806,0x18060040601806,0x1c070180601806,0x18060180601c07,0xc060f40601c06,0xc0600c3e00c3e,0xc0300c0300c0b,0xc0100c7600c0b,0xc0b0180602c01,0x2c0b1d80300401,0xc010040100476,0x1d8030040100401,0x40602c7602c06,0xc010040100401,0x4010040302c01,0x4010040100401,0x4010040100401,0x4010040100401,0x4010040100401,0x3bcef1240700401,0x1c010040100449,0x1c0701c0701c07,0x1c010040100407,0x1c0701c0701c07,0x40101c0100407,0x4010040100401,0x1c0701c0701c07,0xf0010040100407,0x4010043c00401,0x4010f00100401,0x43c0040100401,0x3c4f10f00100401,0xf00b1d87602c3c,0x2c0b1d83c00401,0xf00b0f0760f076,0xf00b0f03c0f03c,0x401004010f076,0x2c7602c761d83c,0x7580b004010f076,0x4010043c]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_10 : List (List Nat) := [[w59,w139,w165,w196,w206,w227],[w50,w59,w139,w165,w193,w227],[w139,w145,w165,w193,w206,w227,w262],[w132,w139,w165,w193,w206,w234,w262],[w60,w139,w165,w206,w227,w262],[w139,w165,w193,w219,w227,w262],[w132,w139,w165,w193,w254,w262],[w57,w139,w165,w193,w206,w227],[w135,w139,w165,w206,w227,w250,w262],[w135,w139,w165,w206,w227,w262,w264],[w135,w139,w165,w193,w227,w255,w262],[w15,w135,w139,w165,w193,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_10 : LevelN true n76_T 7 n76_d7_10 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 1024 6 [0x4010040100401,0x4070040100401,0x4010040100401,0x3bcef1240100401,0x40701c0701c49,0x1c0701c0100401,0x40701c0701c07,0x1c0701c0100401,0x1c010040100407,0x1c0701c0701c01,0x40101c0100407,0x43c0040100401,0xf03c0f03c0043c,0x4010f0010043c,0xf1d602c010043c,0x4010040100401,0x43c004010f001,0x4010040100401,0x3c4f10f00100401,0x1d80b1d87602c3c,0xf0760f07602c0b,0x1d8760f00b0f00b,0x147602c7602c76,0x14050140401404,0x14040140501005,0x2c050140601805,0x1403014020140b,0x1c0501404014aa,0x14050100501407,0x2a8aa02c0b2a8aa,0x14052a8aa02c0b,0xf4050140501405,0x14aa014050143d,0x10040040101405,0x2c0b2a8aa01405,0x1c0701c0702c0b,0x1c0701c0701c07,0x1c0701c0701c07,0x1c0701c0701c06,0x1c0b01c0701c07,0x3d41b2ac0a028ab,0x1c0701c0706cf5,0x281b02c0b02c0b,0x1c0701c07028f5,0x1c0702c0b02c0b,0x2c0b01c0701c07,0x1c0702c0b02c0b,0x11c0311c0301c07,0xc0302c031d803,0x1d80302c0300c03,0x1d80b02c0302c03,0xc1e0780302c76,0x2c0b1d80b02c76,0x2c1e1d80302c0b,0x1d80b1d87600c0b,0x2c0b1d80b1d80b,0xc0b02c031d80b,0x2c0b004031d801,0x2c760041e02c03,0xcf802c0302c76,0xea002c0302c0b,0x2c0b1d80302c76,0x2c0b0040311c0b,0xea10040b02c03,0xc7600c4700c47,0xc4700cf900c0b,0x1d87602c0b00c0b,0x2dd83e4f975c0b,0x3e87602c0b02c0b,0x2c7602c7602c0b,0x1d80b02c7602c0b,0x1000010040000b,0x4010040400401,0xd4010f00100401,0x4010003c00435,0x40100401000,0x40000400004,0x10040000400004,0x103c010fe010fe,0xf000010320103c,0x764220003c0d435,0xf435000001acfe,0x43c,0x18000007d00032,0x3310c0000006,0x18000000000000,0xb02c0000006,0x10c000000b02c00,0xdc000000caa4,0x32000ff00000,0x281a000ff3fc00,0x1c070240a028fd,0x18060185600409,0xd06e01c010041b,0x2c0b02cfd00407,0x180a0280100467,0x286b0285601806,0x3f4330ccdf37c0a,0x3f41b06c0a028fd,0x68330280a028fd,0x832008020081a,0x806018020087d,0x8000080b02c02,0x8060080200800,0x2c020084700802,0xc83d004020080b,0x8020080200002,0x6c000000200867,0xc0219c0300c33,0x40300c3e00c03,0xc0200c0300c03,0xc3200c0300c67,0xc070180300c7d,0xc0000c0b02c03,0xc0b02c0300c00,0x30c80100403,0x6c000006700c03,51]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_11 : List (List Nat) := [[w135,w139,w165,w193,w205,w227,w262],[w28,w135,w139,w165,w193,w227,w262],[w134,w139,w165,w206,w227,w250,w262],[w134,w139,w165,w206,w227,w262,w264],[w134,w139,w165,w193,w227,w255,w262],[w15,w134,w139,w165,w193,w227,w262],[w134,w139,w165,w193,w205,w227,w262],[w28,w134,w139,w165,w193,w227,w262],[w6,w10,w139,w165,w193,w206,w227,w262],[w8,w139,w164,w165,w193,w227,w255,w262],[w58,w139,w165,w193,w206,w227,w262],[w8,w55,w139,w165,w193,w227,w255,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_11 : LevelN true n76_T 7 n76_d7_11 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 512 7 [0xc78030580c0603,0x2c16030185c0c03,0xc06030f00c0603,0xc0676019b80601,0x2f402010180c160b,0x3f406031980c0603,0xcdfafd7ebfc0603,0x1940402010080603,0x80402010040402,0x80403018086602,0x1804021a8081602,0x1b8040b058080406,0x8160b01008f002,0x86602690040202,0x1fafd7ebfdfa02,0x180032001f40000,0x8600,0x10c000b0002c0006,0x7680066000006400,0x340081c0ccc00,0x240e3419c160b03,0x1c0206030040e09,0x4160b0081c140a,0xcd5656828180d05,0x4160b058286c3633,0x804020d0686705,0x2c0406010d4047d,0x80402000080002,0xd404010102c0402,0x7680033010080400,0xcc06031986c0000,0xc06030180bb600,0xc06038300c0403,0x2c0606018f0067d,0xc16030000c0003,0x3000f00601,0xce6030180c661b,0xc060b01818063c,0xcec036a00c0603,0xc063c01804060b,0x4160b030180c0633,0xc0603ee0cc0705,0x80402010080402,0x804020180c0433,0x2c0406010d40474,0x816023c009a802,0x4160602198d40401,0xd40805550120b05,0x8fa0202aa8083c,0x1612001982c0e7d,0x100a05020140804,0x1404053e814fa05,0x1f40a00028100a03,0x3a8fa7d028140805,0x1f4faea751f4faea,0x1c020b3e808fa02,0x10a84800660b]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_12 : List (List Nat) := [[w8,w139,w165,w250,w255,w262],[w8,w139,w165,w193,w227,w252,w262],[w8,w139,w165,w193,w254,w262],[w111,w139,w165,w206,w227,w262,w264],[w111,w139,w165,w193,w205,w227,w262],[w139,w165,w212,w227,w262,w264],[w139,w165,w193,w210,w227,w262],[w139,w141,w165,w206,w227,w262],[w139,w165,w193,w211,w227,w262],[w42,w139,w165,w193,w227,w255,w262],[w105,w139,w165,w193,w227,w255,w262],[w55,w139,w165,w193,w206,w227,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_12 : LevelN true n76_T 7 n76_d7_12 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 1024 6 [0x1f4331980701c66,0x1f40b19aa51f466,0x198331980b1f466,0x1987d1983319866,0x1987d1987d1987d,0x1980b1f4661f40b,0x198331986619833,0x4310c02c7d1987d,0x42433198660cc0b,0x198664310902c0b,0x4280b4290c02d0c,0x1980b199094250c,0x108420cc761d909,0xf80b0180602ea6,0x4010781e0040b,0x2c3e1d80102c0b,0x2c0b4240b02c76,0x2c0b02c0b02d09,0xc0b4290d02c33,0x80202c0b02c0b,0xcc3300c0b02c03,0xcf800ea70cc03,0xcc034340100c0b,0x3e00302c0100c33,0xc4700c4700c01,0x4343300c0b00d0a,0xc0b00c3311c03,0xcc0b4290a02d0a,0x2c0b428334350d,0x4280b4250d02d0a,0x4280b4280b02d0d,0x1d0d02c0b4340b,0x4090280a02407,0x1c0701c0101806,0x1c0102c0b00407,0x1c0a0280701806,0x1c0701c0b02c07,0x1c0701c0b02c07,0xc0300c0702c07,0xc0600c3c00cbd,0xc0300c0300c0b,0xc0b00c7600c0b,0xc7600c032f401,0x2c0b02c0300c0b,0x280200c0302c0b,0x18060180a0280a,0xf40701c0701c06,0x18060183d0f43d,0x1c060180601806,0xf43d0f40701c07,0x1806018060183d,0x18060040601806,0x18010180601801,0x1c060180601806,0x18060180701c07,0x183d0180701806,0x180b0f8bd2f469,0x4010040102c06,0x4011d80b02c76,0x2c060180b00401,0x2c760040100401,0x401004011d80b,0x4010040100401,0x180b1d80b01876,0x2c010040100401,0x2c010040177401,0x4010040100401,0x4010040b00401,0x240901c0701c07,0x24090240902409,0x2c0b01c0701c07,0x1c0701c0702c0b,0x1c0701c0701c07,0x1c0701c0601c07,0x1c0b01c0701c07,0x1c071605a16858,0x2c0b02c0b01c07,0x1c0701c0701c07,0x2c0b02c0b02c0b,0x2f46901c0701c07,0x2c761d80b1a4bd,0x2c760781e0781e,0x2c0b02c0b1d80b,0x2f41e02c761d80b,0x2c0b02c762f41e,0x2c0b02c0b1d869,0x1d80b02c1e1d80b,0x1d80b1d80b1d876,0x1d80b02c0b1d80b,0x1d80102c0b02c76,0x40b1d80b0040b,0x80202c7602c76,0x18020d4021f402,0x20000202c02,0x1f4020080200802,0x4020d40200402,0xc030f43d00000,0x2a8020080200801,0x2c02018021f402,0x8020000200002,0x124020080201802,0x4020087d00802,0x802008022a83d,0xf4000000100802,0x4020040300c3d,0x401004010040b,0x10040108822032,0x404040100401004,0xf43d0040c4040c,0x100400401]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_13 : List (List Nat) := [[w139,w165,w193,w234,w255,w262],[w137,w139,w165,w227,w255,w262,w264],[w54,w139,w165,w227,w255,w262,w264],[w18,w139,w165,w227,w255,w262],[w2,w18,w139,w165,w227,w262],[w137,w139,w163,w165,w193,w227,w262],[w137,w139,w165,w193,w227,w252,w262],[w107,w139,w165,w193,w227,w255,w262],[w54,w73,w139,w165,w193,w227,w262],[w17,w139,w165,w193,w227,w252],[w136,w139,w165,w193,w227,w254,w262],[w53,w139,w165,w193,w227,w254,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_13 : LevelN true n76_T 7 n76_d7_13 :=
  levelStep_fast (nl := 203) (nx := n76_x6) (hintWords 1024 6 [0x2b40b108aa2a842,0x2a8330ccaa02cad,0xf4010f43d0f43d,0x2a80b0f4010f514,0x2a8aa2a8aa2a8ad,0x2a8012a83d2a83d,0x2d152b4aa2a83d,0xf43d0f43d2a916,0x43d0f43d0f401,0x4012a83d0f4aa,0x401004aa0f4aa,0x1806004010f43d,0x16807168ad2b5a6,0x78010182c01c01,0xf4010f43d02c3d,0x169aa0180601806,0xb006018060cc5a,0xcc060181b019de,0x183d018060183d,0x180677c2c0b0ad,0x18ad01c010cc07,0x18060043d0f401,0x780062b5ab01806,0x1806018ad0ccad,0x183d0cc06018cf,0x1c070183d01806,0x1c0701c0701c07,0x180701c0601806,0x1c0701c0701c06,0x745cb6b00702c07,0xcc0701c0701e9c,0x2c0b1143301806,0xcc0701c0701c45,0x2c0b1143301806,0x1c070cc0701c45,0x2c4501c0701c0b,0xcc0702c0611406,0x18330183301807,0x1c3301c3301833,0x114061140b01810,0x1c0701c0701c0b,0x18060180701c07,0x1c0b01c0701c07,0x1c07a75d2731ae,0x1140b02c4501c07,0x2c4501c0701c07,0x1c0b01c071140b,0xf83e0d43501c07,0x2a8aa0f87d2a83e,0x1f43d0f43c0f83e,0x6e4350087d1083e,0x8020cc3e0d402,0xcc420f43d00c42,0x1806785de05415,0x180b0f8420f9b0,0x1d8010047602c06,0x1f43d02c3d07801,0xf43d0f41e00401,0xcc3e0f9bb00401,0xf47d0f41e0f47d,0xf43d0f41e4641e,0xc1e7883d0783d,0x802008020f41e,0x18021f4020d402,0x20000202c02,0x8020080200802,0xd4010080b00936,0x8020080200802,0x77c00000020d43f,0xd40219c0300de3,0xd4020d4024d802,0x11c470080200835,0x8350d4350f43d,0xf43d0f8690d402,0xf835009bc0d402,0x780150543310833,0x40100401005e4,0x4010040100401,0x3c0b0040100401,0x4010040b00401,0x124491240100401,0x1d80b1d87602c49,0x4010047602c0b,0x1d80b1d87602c01,0x4010047602c0b,0x2c7602c761d801,0x4010040100476,0x4010040100401,0x1a4697081e07801,0x1d8391d91902eb0,0x2c7600c0b02c1e,0x11c760040100c33,0x1d80b02c1e0041e,0xe9f71ab2006b1,0x781e0cc3300c33,0x7a033a88470781e,0x781e0781e4641e,0x781e0780300c1e,0x79e911c471a402,0x1d8391d91f02c1e,0xcc691d80b02c1e,0x1a40b1d86900433,0x71c011d80b0041e,0x1a5ea0783376069,0x78690cc331a469,0x781e0791f0781e,0x781e078690781e,0x781e]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7 : List (List Nat) := (((n76_d7_0 ++ (n76_d7_1 ++ n76_d7_2)) ++ ((n76_d7_3 ++ n76_d7_4) ++ (n76_d7_5 ++ n76_d7_6))) ++ ((n76_d7_7 ++ (n76_d7_8 ++ n76_d7_9)) ++ ((n76_d7_10 ++ n76_d7_11) ++ (n76_d7_12 ++ n76_d7_13))))
theorem n76_l7 : LevelN true n76_T 7 n76_d7 := (LevelN_append (LevelN_append (LevelN_append n76_l7_0 (LevelN_append n76_l7_1 n76_l7_2)) (LevelN_append (LevelN_append n76_l7_3 n76_l7_4) (LevelN_append n76_l7_5 n76_l7_6))) (LevelN_append (LevelN_append n76_l7_7 (LevelN_append n76_l7_8 n76_l7_9)) (LevelN_append (LevelN_append n76_l7_10 n76_l7_11) (LevelN_append n76_l7_12 n76_l7_13))))
def n76_x7 := toC16 n76_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len7 : 168 = n76_d7.length := by decide +kernel
def n76_d8_0 : List (List Nat) := [[w104,w139,w165,w198,w206,w227,w262],[w104,w139,w165,w193,w206,w217,w227,w262],[w104,w139,w165,w193,w217,w227,w262],[w139,w165,w193,w217,w227,w262],[w85,w104,w139,w165,w193,w227,w262],[w104,w139,w165,w193,w206,w227,w245,w262],[w139,w165,w193,w206,w227,w245,w262],[w5,w139,w165,w193,w206,w227,w262],[w86,w104,w139,w165,w193,w206,w227,w262],[w103,w139,w165,w193,w206,w227,w262],[w104,w139,w165,w193,w206,w227,w263],[w93,w104,w139,w165,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_0 : LevelN true n76_T 8 n76_d8_0 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 512 7 [0x681209020281404,0x70061b020381008,0x6c4203030124006,0x6c081b0001c0814,0x2032080c8100e00,0x484321c0c8200817,0x101404910281204,0x100a04028100a09,0x140805020140805,0x140819020140819,0x100a04028100a04,0x100a19020140805,0x6020100c3205,0x243400918683209,0x4900403048203408,0xc0419018084203,0xc3200040003202,0x180c03018f00603,0x8406040f0780603,0xc4203018180604,0xc2a030e80c0203,0xf47a03018783c03,0x100a03018f87803,0xc0805020140805,0x14080502014083f,0x804031f8f00a04,0x1004203010080603,0xc0403020108221,0x80602018080602,0x1004030100c0403,0x78083e1f0108442,0x680c0490018381a,0x504221019043c41,0x3a040e8002a04,0x4943c1c100f40815,0x124c3d0e0703c04,0xf808420249c843e,0x140805020140805,0x700a04028100a04,0x100a04e80100a04,0x140805020140805,0x1408052e8100a04,0x7c0003010080728,0x4a8401a001043529,0xe560201880821a,0x806029680c052c,0xf8832f00080012e,0xf83c06030787c42,0xf83a3e0a8f80c06,0x180c1e1e8783c3d,0x1082a4203018841e,0x187a1e0f0f4841d,0x782a060f0180c06,0x1043d30030f40c15,0x182a1d0a8183a06,0xf42a061e81a623d,0x548221018f43c1e,0x140a04028100805,0x80602018080604,0x84203010840732,0x10d269021a00403,0x178421a300108e47,0x1a8c06a0d1780814,0x6604198003804,0x194c01c300040933,0x1268010e124c004,0x11c0869024d4d247,0x140805020140805,0x19c08050219c0a04,0x100a04028100a04,0x1240a04029240805,0x68006a0d084bc00,0x1800060350684260,0x6400000009200,0xccdc000006cda00,0xcc00000e8740000,0xcc00040e0000833,0x1b80000038000000,0xc801389b8000136,0x100a05028000139,0x100804f10000805,0x13a190140805,0x20001a0c8001200,0x80600001d67600,0x4f004210000e5600,0x124000800010093d,0xda0019000e200,0x700033000cc006e,0x2600000cc0000,0x1b80007000280009,0xc8dc32368c8e200,0xc8645d000cc6433,0xc81432090000033,0x1e4646e1901c0009,0xccda00369b8da6e,0x18da0b00000666e,0x1c33059b82e33,0x1b8666e0d9b8dc06,0x33198cc6600,0x46615198186601,0x1b86633030002833,0x663300074666e,0x2cdc01000cc006e,0x1e86604008cc1600,0xcc340b021ec6604,0x2c661a030102e06,0x540c3301804080e,0x28011980c0c04,0x2c6634008106633,0x4f802331982c080e,0x140805020100804,0x100a04028100a04,0x100805020140805,0x140805020140805,0x100a04028100a04,0x1f00003010080605,0x6c681a000cc3433,0xc6602018d0661a,0x806021980c0433,0x33000d0001d,0x140805020100a33,0x3209000000805,0x4fc0400018203400,0x8041080c0002,0x1f40000001240008,0x2c00000381c0000,0x150a800000b,0x100007000126636,0x160b000003800,0x28432005068000,0x1009eb000140a00,0x10744000028632,0x110801021028a00,0x180201008110a01,0x381601008040817,0x102a010080c0204,0x40814008040601,0x40e00008106600,0x1008040208c0201,0x140805020140805,0x100a04028100a04,0x100a04028100805,0x140805020140805,0x80403028100a04,0x101a0c8200003,0xc0201008040201,0x406020080c7a02,0x200008080602,0x2150e04422180801,0x102e080c8681604,0x1c0080e058203408,0xc3c04928783803,0x4d8000b02194e01c,0x204608058003804,0x21809464321c0823,0x140805020150e04,0x100a04028100a04,0x101004028101005,0x140805020140805,0x141004028100a04,0xc0402018200a04,0x6800080d0641000,0x80608040681008,0x81003011a00747,0x200008000200403,0x1014052c82c1008,0x240859028200859,0x64340404014b205,0x124101a040243209,0xe5c02248084203,0x22c0804001269000,0x64101904221108b,0xf43801040201008,0x4dc3801009247a3d,0x20100100812801c,0x1251688040200808,0x1408672c815108b,0x1492590219cb204,0x681019249640a04,0x2046080d5241008,0xc054b0400c934a,0x1240008005301002]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_1 : List (List Nat) := [[w93,w104,w139,w165,w193,w206,w227],[w93,w139,w165,w193,w206,w227,w262],[w93,w139,w165,w193,w206,w227],[w104,w189,w193,w206,w227,w262],[w104,w138,w165,w193,w206,w227,w262],[w55,w104,w139,w193,w206,w227,w262],[w104,w139,w165,w206,w227,w250,w262],[w104,w139,w165,w206,w227,w262,w264],[w104,w139,w165,w193,w206,w227,w255,w262],[w104,w139,w165,w193,w227,w255,w262],[w15,w104,w139,w165,w193,w227,w262],[w27,w104,w139,w165,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_1 : LevelN true n76_T 8 n76_d8_1 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 1024 6 [0x22c050380802008,0x220040146701004,0x641a0104901405,0x5380308c1a0654d,0x5400000d4f00802,0x108b22c0400049,0x701a0200422088,0x8c1a0640448419,0x70030040408c08,0x70030f4044983d,0x4e000070044d001,0x220045040007004,0x2200422c045448b,0x10050100501005,0x10050100501005,0x14040140401404,0x14040140401404,0x640000c0200803,0x8030002306952,0x4010095400d53,0x20010040102c01,0x40102c0100401,0x4010040102001,0x4010040105c06,0x5001004010380b,0x54010040100401,0xcc010040100401,0x40101c0100401,0x208822c8802001,0x4010040802008,0x4881248812401,0x4080040800401,0x4080200802001,0x19c8b19c0100401,0x408004010048b,0x4010040100408,0x20080640802001,0x4080040100408,0x4230040800555,0x4010f40100401,0x5560040100401,0x4010040100401,0x4080040100557,0x4080040100408,0x4670040800449,0x4230200156019,0x4015680100559,0x22c8808d5c0055b,0x4080641902088,0x7088070010f43d,0x4080641902088,0x1748b174010f43d,0x20010f43d0048b,0x41908c0857419,0x483d57c015783d,0x25220242704960,0xf9270f84726c27,0x5081c4e41c4d447,0x5444909d4609c49,0x48470240902409,0x24120241211c09,0xac095841202412,0x242b0242b04809,0x249c0ad620242b,0x249c0ad630242b,0xf96511d640f847,0x59c3e0ac2b59847,0x14051242b0ac49,0x140b0140e03808,0x6805214120140a,0xc050201a01419,0x519c030141c,0x2c080200500005,0x140519c5902c05,0x140a014130289a,0x68050641a0149a,0x14030140301408,0x20121640001400,0x1403014080141a,0x14670140001402,0x164050200516459,0x200000c0200803,0x20590000806819,0x8031640806808,0x20030086700d68,0x20000200200c02,0x149a2140516400,0x24590140901459,0x14190280501412,0x16405164050200a,0x4c5904c0504c05,0x28050280a01408,0xfc050200801419,0x4e8051245901528,0x2c080200550c05,0x14491640b0140e,0x143f014080140a,0x14880148801459,0x220590140802059,0x1643f0fc595a459,0x28080201902808,0x164080200802859,0xfc491656a0fc59,0x20591645902059,0x124590200802059,0x24090c80a02800,0x54064a4210cc00,0x50330842101800,0xcc000cc0001c00,0x640902c0001c00,0x5ac190180005c06,0x6408064005b00b,0x5481902c000380b,0x5880a0240957419,0x24000243202800,0x2400,0x64000240002400,0x28320640900009,0x320c80002832,0x64320283202432,0x84000640a0c80a,0x2419000210856d,0x20080641906409,0x80200806419,0x20090641900008,0x280a0280902008,0x84010840902409,0x8406085300192a,0x4ec071581400421,0x20075101b1581b,0x200e02c0802001,0x2155005490200b,0x240e0180802408,0x256f0216e02006,0x240a0296302809,0x158090840908409,0x24080200915809,0x24080240802408,0x840a0840802409,0x200a2ac0a2ac0a,0x28080280802808,0x84080280902408,0x2021084215c021,0x20080200802008,0x20080200902408,0x20090200802008,0x20080217102009,0x8020d40200802,0x780b0080201806,0x18020083300802,0xcc020080600802,0x80401c020cc02,0x804018020081c,0x8025c80200806,0xf401008020780b,0x8020083e0d402,0x70020140200802,0x8120080401404,0x1035008020d43f,0x8050100517402,0x8020e03f0d413,0x802068400843b,0xc0000cae08409,0x84020080208421,0x1240300c020e002,0x108420080202002,0xe80b0083e0f835,0x98060083901924,0x70080f02caf,0x8070003300833,0x8150192b00973,0x9765d57400806,0x80f02d470983d,0xf95e0f5535280b,0xd442009641083e,0x8380083b0083e,0x9770080000800,0xe16800a2000802,0xd43b0d6120f802,0xd4000d43200038,0xd5780d40200a1f,0x16a108350e210,0xe0002b8385b43b,0x5c0380e03b00802,0x8421084382b838,0x5ed7a5e4000e000,0x4035f0020e002,0x4030557d08403,0xc030840305021,0xf0030f00300c03,0x84212b0032d403,0x84032b02100cae,0x11c3c1a46900c68,0x1c212500b00c47,0x2cb724c0700cb6,0xc330000700c10,0x24c0100c0700033,0x1240b00c1002c68,0x1a44711d5f00554,0xc470f06900d65,0xc0000c9300c94,0x11c0324c6700c00,0x930f0940f067,0x24c490f0000f032,0x8494000491a43c,0x849324c002dc93,0x93000932dc93,0x8020180400849,0x10020180200833,0x10050100401433,0x24020080401405,0x8080680200819,0x200200c032b802,0x1f4020080212402,0x8020180600802,0x18020080202c0b,0x20cc0200802,0x2c0b0080200002,0xd4020f40100802,0xd43f008020083e,0xcb8084000003f,0x20840000c02]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_2 : List (List Nat) := [[w104,w139,w165,w193,w205,w227,w262],[w28,w104,w139,w165,w193,w227,w262],[w104,w139,w165,w193,w206,w226,w227,w262],[w17,w104,w139,w165,w193,w206,w227,w262],[w25,w139,w165,w193,w227,w262],[w11,w139,w165,w193,w206,w227,w262],[w139,w165,w188,w193,w206,w227,w262],[w139,w165,w189,w206,w227,w250,w262],[w139,w165,w189,w206,w227,w262,w264],[w139,w165,w189,w193,w227,w255,w262],[w15,w139,w165,w189,w193,w227,w262],[w139,w165,w189,w193,w205,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_2 : LevelN true n76_T 8 n76_d8_2 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 512 7 [0xd0a471e210d203,0x20061704064100b,0xc02030702c1008,0x84061e01dfc3d7e,0xc673c0580c2801,0x2010010182e8a33,0x696080580c1c0b,0x1a407663491c8f56,0xc10030400c8e3c,0x11c06470180c0603,0xf01008018201003,0xc783c018207808,0x20103c348f0d23c,0x20320801820103c,0x201019040200608,0x201008040201008,0x20422101e004203,0x81008040201021,0x40465341940401,0x80402328082b2e,0x200435010d40402,0x1a08002040200419,0x8102104102f802,0x2c04851f0d50842,0x200c020b8183208,0x767a0b010381608,0x200202059003a02,0x530100b010381608,0xace421f0faae01,0x200408010f86a42,0x2010021f0087c02,0x206a081a8201002,0x201035210d48435,0x203208040201035,0x201008040201008,0x8040201008,0xe0700000fa00,0xf47a000002c1600,0x40004008040000,0x3800026040000,0x200,0x402000002c1600,0x100a00001246400,0x100a042c8000805,0x640009001646405,0x20000000020001a,0x782000080608,0x1008000000421,0x8000200000,0x41783058040801,0x100a0b0202c0249,0x680805028100a04,0x203408048641219,0x5f00449010840649,0x2117400000201003,0x1c2e070c82d0abb,0xf47b2f0082c1608,0xcc660700804923d,0x124160b058200207,0x2ed74495d2ec0201,0x20b2672caec1059,0x2010080c924b2ba,0x1000040209379,0x280c47030240c08,0x180c06030188e06,0x540c470a8182a47,0x281212c20f40c3d,0x242409030181209,0x287a1e048f4121d,0x283a0a098280c06,0x540c1e1e878143d,0x7b0a061e8182a1e,0x1f47a1e0f0f40cc1,0x1cfa093e824fa0c,0x1f414aa051f41aaa,0x1812063e82d8407,0x1f428011991c167d,0x4fa15030cc7c06,0x2cfa0119824127d,0x2a8fa12009f416c2,0x1f48e7d049f4127d,0x1f4fa093e9f4fa47,0x2a8147d611f42409,0x1f5543e5511d5409,0x2a8260a3eaa814aa,0x1f412c204b0954c2,0x1f466c2c30cc1209,0x2466c20d8258409,0x11cfa33238cc7c7d,0x308fa1d1f3098433,0x4c241219b08fac2,0x42409090281361,0x4020b008240201,0x40201048241209,0x40209090242401,0x40201008040209,0x2414010082c020a,0x4c0201008041409,0x4140100828260a,0x180201008040201,0x381601008040217,0x402010a0040201,0x40201008540201,0x40e01008046601,0x2f00201008040201,0x402095e2f18809,0xf40201008040201,0x40201008040201,0x240201008040201,0x24fa09555881409,0x1f4127d04824127d,0x24fa093e9f4fa7d,0x29547d049f4127d,0x2a8faaa052a81409,0x29540955024faaa,0x50660904aa814aa,0x1f42a06048240c7d,0x24fa1503824fa09,0x240e7dc30cc127d,0x2cfa0604818fa0b,0x1f41609059f58809,0x1f5904bc3938fa09,0x2f188c4048241209,0x1f412bc04b1188bc,0x24120904b10fabc,0x26c60a0482412bc,0x241209048241209,0x241209048241209,0x241209048241209,0x28140a048281209,0x28140a05028140a,0x24120904824140a,0x241206048500209,0x240e09008270a06,0x412070486c1209,0x240209058241609,0x241206048181209,0x2f0b4c82c620b458,0x2412bc5e2f178bc,0x2f178bc048241209,0x62412090482412bc,0x590843e1f0257809,0xf87c7d1f1f47caa,0x1f4fa7d3e8b0fa2c,0x1f47c7d1f1f47c7d,0x2a95a3e212a8fac6,0xf8faaa551f5542c,0x2a98caa212a87caa,0x1f40c2c031f4162c,0xccfa3e3e81cfa0b,0x1f7143e1f0f80e7d,0xf8fa15030f87c06,0x1f416cb059f47a3e,0x1f598c6c38b0fa3d,0x62058c61631858c6,0x1f48e47238b198c6,0x3198c491f124fac6,0x11c8e7d3e91c7c3e,0x508e012391d54aa,0x11c8e47009f48e7d,0x11c8ecd502819a15,0x1248ecd6691c8e3e,0x1f48eaab29a48e47,0x280faa02391cfa47,0x1f48e7d3e9f4fa7d,0x2a99e4734aa8face,0x1a4faaa551f554a0,0x1cfa0b502a99caa,0x1f40e7d059f40ea0,0x48e073e8ccfa47,0x1f4027d05b38167d,0x2819c7d6833990a0,0x1f59c7d501259cc8,0x11d7b663491c8e49,0x1cce647429cc8e73,0x11ce6473991ce673,0x1cd78735e1cc8e73,0x2f4e6735e91d08bd,0x1a57a695e91d7a47,0x2ce6bd5e2f578bd,0x11c16735e1cd7873,0x11c8e1e398500247,0x1cc1647009cf161e,0x5780b398cc8e47,0x2f0027305af01673,0x1cd78735e2f18873,0x2f0e6bc39af178c4,0x11f1847239cd78bc,0x2f178bc23af08e47,0x178bc]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_3 : List (List Nat) := [[w28,w139,w165,w189,w193,w227,w262],[w139,w165,w193,w206,w227,w232,w262],[w139,w147,w165,w193,w206,w227,w262],[w41,w139,w164,w193,w206,w227,w262],[w41,w139,w165,w206,w227,w250,w262],[w41,w139,w165,w206,w227,w262,w264],[w41,w139,w165,w193,w227,w255,w262],[w15,w41,w139,w165,w193,w227,w262],[w41,w139,w165,w193,w205,w227,w262],[w28,w41,w139,w165,w193,w227,w262],[w131,w139,w165,w193,w206,w227,w262],[w130,w139,w165,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_3 : LevelN true n76_T 8 n76_d8_3 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 512 7 [0x349a43e1f1d0e83e,0xf8e8151f0047c3e,0x2f0ca3e1f0f80274,0xf87cbc5e1d18874,0x2f08ebc1f0f87cd3,0x1d07cd2b39087c3e,0x1d0e8741f214e83e,0x1d178741f1d07c74,0x1d1a43e42348e8bc,0x2f1a44269109a474,0x18e80b3a34978d2,0x1d0163e059d00c74,0x5780b3a0747c3e,0x2f0027405af01674,0x1d178745e2f18874,0x2f178bc3a2f178bc,0x1000040201008bc,0x800020000800,0x1e8080419800081c,0xe04198101204,0x2a808aa020100004,0x295404550115404,0x240807020280004,0x115404050101a04,0x28000a6a029a8aa,0x101600000cda833,0x29a8060002c0806,0xcc8400050cda81b,0x180801000006669,0x3506669030000204,0x140a0007484d4,0x2c0801000cc00d4,0x140205008101600,0x480a010282c0a09,0x141205028480a05,0x240a01028040a09,0x40a09008141205,0x40a0b028040a01,0x180201008150a05,0x381601008040a17,0x40205008040205,0x40a33008040a01,0x150a01008040e01,0x19c0a01028040a09,0x40a0100814ce05,0x2140201008040a85,0x4020942a15aa09,0xf40201008040201,0x40201008040201,0x40285008040201,0x2f026040404c0801,0x35c08d602028080a,0x11ac04050101404,0x2408040202c140b,0x101404420240804,0x12408490235c08d6,0x28080442011ac04,0x11ac044221008d8,0x29ac490212408d6,0x2908d66bb5dac0a,0x21014d60521108d8,0x35b1ad76b3590884,0x359acd642359ae49,0x2800d642211ac84,0x281400048255419,0x1c0033050180006,0xe00050006600,0x2c140600018120b,0x281600058281400,0x2412095502800d8,0x900024000a,0x1200048000000,0x2a814aa050240009,0x25540a002a95400,0x29540a5536014aa,0x2800dd6e639b600,0x21108d86c0281209,0x210000a42029b0d8,0x210140a04829b000,0x241209040281409,0x280c0a03028020a,0x28141b0501c1401,0x28160a008280e0a,0x18120a05004140b,0x24140a050280c09,0x38012df050241209,0x2508092b024ac09,0x281209048241284,0x28140a05028140a,0x28140a05029080a,0x381be0a05024120a,0x211088470375bf8f,0x24120a052110884,0x29088442210140a,0x2101590050241409,0xf87caa57908040a,0x2b40c02032b41602,0x10804330001c040b,0x80c02210080e00,0x2d623d011080406,0x2a884021e9081602,0x95a02210f87c3e,0x804000100004da,0x2b47c026d0080402,0x154aa002a95aaa,0x10884aa010088442,0x2b4004255369558d,0x804da00385b58e,0x2b5c2dac7ab5b4ad,0x19c00da001a4d269,0xc84026d008ce42,0x1a40601019a40601,0xd54030180c0603,0x1a4d2e201b3c0669,0x19cd203711a40642,0xc8e4755084d203,0x2d9e070181d9e0b,0xd203198000e03,0x2c060b718040607,0x11c8eaa3480c0269,0xdc6036780cd247,0x11c06e3018000600,0x2a954005533d54cf,0x1a554e355124d200,0x38c00e471b759e00,0x38c00cf33b8dbacf,0x11d7a083480c9200,0x21006845e82c06bc,0xc3c030080c16bd,0xccd20b01804061e,0x2100203059a4d203,0x1a406014202c060b,0x2f406692391c8ebd,0xc06030180d0803,0x21006840191c0647,0x1a57a035eaf57abd,0x21108bd34af4d203,0x3617a03422f508bd,0x211b0bd4200d0884,0x21108845ea117a84,0x1a4d203c89a406bd,0x211088442210d284,0x80202210080202,0x3480402010080442,0x21004d8690088402,0x1088402731080484,0x348104201210d284,0x80cd205809783e,0x74840b0102da406,0x2100202059088402,0x10804014202c040b,0x34804421f0f87cd2,0x87c021f0090802,0x349a4d2692100484,0x349088469109a442,0x211b0d242211a484,0x211088469211a484,0x180a844221108d2,0x40a0a028200a06,0x140c06058141205,0xf806010282c3406,0x47c03030142a06,0x66051f0000e05,0x2c0a0b0f0040a07,0x280a0a02814023d,0xc0a1a028180a05,0x147c03030140c3e,0xf40a3e000140015,0xf00a3c1e8f40a1e,0x147c020284c0605,0xf00a3c028f00a00,0x180003010080605,0x840c3d000543421,0xc7c0201819ce1a,0x806021080c0421,0x18083d00078003e,0x280809020040806,0x140c04058147c04,0x1808010282c0806,0x100e05008100c05,0x40a07021a40a3e,0x100204058141604,0x100a3e020100869,0x180a06020140805,0x100a04028100a04,0x100a04028100805,0x140805020140805,0x80403028100a04,0x2a1a6e8180003,0xc0c670d3740c3d,0x1a406023480c7c02,0x3c001f0080602,61]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_4 : List (List Nat) := [[w44,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w220,w227,w262],[w59,w139,w165,w193,w206,w227,w262],[w59,w139,w165,w193,w206,w227],[w132,w139,w164,w165,w193,w206,w227,w262],[w55,w132,w139,w165,w193,w206,w227,w262],[w132,w139,w165,w206,w227,w262,w264],[w132,w139,w165,w193,w205,w227,w262],[w135,w139,w165,w193,w206,w227,w262],[w139,w165,w206,w227,w249,w250,w262],[w139,w165,w206,w227,w249,w262,w264],[w139,w165,w193,w227,w249,w255,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_4 : LevelN true n76_T 8 n76_d8_4 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 1024 6 [0x10330100701c04,0x147b0100a01009,0x1006014060100b,0x1406010010140b,0x10070140101006,0x14070100c01409,0x100b0140b01001,0x10040101c01001,0x1404014040145d,0x10070140401404,0x14040140701005,0x10050100501004,0x10050100501005,0xc050100501005,0x54070000300802,0x6480702c0005407,0x540200c073ac0b,0x99300c0205403,0xb0001500803,0x2c3e1083e0700b,0x18060f80b01806,0xf4070743e01c3e,0x180602c3d02c0b,0x1c42018061080b,0x2c0b0f40707442,0x1c06018060183d,0xf4060540705406,0x1c063b40b65006,0xf4060401d03c06,0x1c150183d01995,0x4010043d01c0b,0x40b004010040b,0x4010040b00401,0x1801004010040b,0x2c010040100417,0x414004010040e,0x4150040100401,0x40b0040100401,0x4010040700401,0x1c0b124ba2e849,0x4010040102c07,0x40101c0b02c07,0x40102c0102c01,0x40102c0701c0b,0x1c0b02c0700401,0x2c0102c0100401,0x4010040100401,0x1c0b01c0b01c07,0x6580101c0100401,0x4013c00102c01,0x4010043d00401,0x40165c0100401,0x54010040100401,0x1c0102c0100401,0x2c0102c0100401,0x1c0102c0102c01,0x664013c00b00598,0x2c010041500401,0x124ba2e85d01c01,0xf40102c0701c0b,0x1c15124070043d,0xf40102c0701c0b,0x1c152e8070043d,0x1c070043d01c01,0xf40101c1501c15,0x303201c1500415,0x3d0320c80101005,0x4040c8070c805,0xc832010320c804,0x380b0c83205c0b,0xc8350f4350c83c,0xc832010040043c,0x4010c8320380b,0x124321f4051f405,0xc832010320c804,0xc83201c070c832,0xc020080302c0b,0x1405000320c800,0xc8320143202c05,0x2c0b0c83202c0b,0x668050140101405,0x1c050140101405,0x14050140501405,0x140501c0701405,0xc050080502c0b,0x140566caa01405,0x14050c80501c00,0x14050140501405,0x380b014050280b,0x14050f43d01405,0x14052a80500401,0x401014050380b,0x14052a80501405,0x2c050140501405,0x2a8aa02c0b2a8aa,0x1c072a8aa02c0b,0x1c0a01c0701c0c,0x1c0101e3a01c07,0x1c0601d9401807,0x1c0701c1400407,0x380b01c0700407,0x8f80101c0701c07,0x380601c0701c07,0x9100701c0701807,0x241b0245602456,0x1c0702407024ee,0x2c0b02c0701c07,0x6c0701c0701c0b,0x1c0701c1b3b8ee,0x1c0b02c0b02c07,0x1c0701c0701c07,0x2c0b02c0701c07,0x1c0701c0b02c0b,0x1c0701c0701c07,0x1c0701c0701c07,0x2c0301c0b01c07,0xc6902c0b00c0c,0x1d80b00e3b02c0b,0x1d80b00c1702c0b,0xc0100c0e02c0b,0xc0b00d9d0780b,0x2c0b1d8140040b,0x380b02c0b00403,0x8fc0102c0b02c03,0x1d80311c0311c03,0xc0300c0302c03,0x1d80b00c0b11c0b,0x2c0b00c0b00c0b,0x3b8ee00c0b1d876,0x2c7602c0b1d803,0x3dc7600c0b02c0b,0x2c761d80302c0b,0x2c7602c7602c76,0x3b80b00c7602c0b,0x2c7602c036780b,0x1d80b1d80b3b80b,0x20050280a0140b,0x240501c0502805,0x5c060701a02c05,0x380b3f01a01805,0x54060700300405,0x50010700301805,0xcc050cc0001c05,0x70fd0040501c00,0x706702c050380b,0x140a0140591c01,0x6805068050140a,0x1a403014031a405,0x330143300005,0x19c71014fd19c05,0x14030143201432,0x14320140001402,0x8030143201432,0x69a00280000c02,0x69a10281a000fc,0xda200803028fc,0xc0269003009a3,0xcc003f40069402,0x1f4001f4001f400,0x7024001f400,0x1c070000700009,0x2c7d0007d02c00,0x1384b1f4001f400,0x330cc0012c4e,0x247d0247d92000,0x2c0701c0b02800,0x138004000b02d00,0xcc000003312c33,0x18000247d0187d,0x4010002c0701c0b,0x404004010002c0b,0x2c00024fb01c09,0x187d02c0002c00,0x4000002c7d01800,0x247d02c0002c7d,0x1cfb02c0901c0b,0x24090240902409,0x24070240702409,0x1c0701c0701c09,0x1c090240b02c09,0x1605a1685802407,0x9240901c330cc07,0x28090240902409,0x1c093ec0b02cfb,0x1601b1680702407,0x18090040901c1b,0x3ecfb0180900409,0x24093ecfb02c0b,0x30090240901c07,0x1c0b01c0b01c09,0x243301c0702407,0x240b02c0b02c01,0x1c0601c0902401,0x24fb02c0902406,0x1f4001f4001f400,0x70f8001f400,0x1c07000070003e,0xf87d0007d0f800,0x1c0b1f4001f400,0x330cc0002c07,0xf87d0f87d92800,0xf83e0f83e10800,0x1c001240b02c49,0x2c000003301c33,0x180002c7d0187d,0x1c0b01c0b01c0b,0xcc0001c3302c1b,0x2c0011c4711c3e,0x187d0f80002c00,0xf4000f87d01800,0xf47d02c0002c7d,0xf83e02c0b1243e]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_5 : List (List Nat) := [[w15,w139,w165,w193,w227,w249,w262],[w139,w165,w193,w205,w227,w249,w262],[w28,w139,w165,w193,w227,w249,w262],[w139,w165,w193,w206,w227,w247,w262],[w8,w139,w165,w166,w193,w206,w227,w262],[w8,w139,w161,w165,w193,w206,w227,w262],[w134,w139,w165,w193,w206,w227,w262],[w7,w139,w165,w193,w206,w227,w262],[w8,w139,w165,w193,w206,w227,w235,w262],[w139,w165,w193,w206,w227,w233,w262],[w8,w139,w164,w165,w193,w206,w227,w262],[w8,w55,w139,w165,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_5 : LevelN true n76_T 8 n76_d8_5 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 1024 6 [0x11c001f4471f400,0x1c0b11c4711c47,0x3e11c4702c07,0x11f4471f401,0x11c0b02c4711c47,0x7d0007d00049,0x1c470007d0007d,0x1c0001c0011c00,0x2c7d0007d00007,0xcc330000b01c07,0x1f4471f64b00000,0x2c0b1246900047,0xcc070cc0700049,0x1f4071f40b00000,0x6c0702c070000b,0x11c33000070cc0b,0x40002c0002c00,0x47d02c0002c7d,0x1cc0b1cc471cc47,0x1cc471cc4702c73,0x2c4711c0b11c0b,0x2cfb02c0b02c0b,0x2c731cc0b1cc0b,0xcc0b11c4711c47,0x11c739304702c33,0x2cfb1a44711c73,0x2d001cc0b3ec0b,0x2d0002c0b1ccfb,0x3ec7302c0b02cfb,0x2c0b3ec7302c0b,0x11c0b02cfb02cfb,0x44702c4711c33,0x78470047307873,0x11c0c11cfb11cfb,0x4fb02c0b02c0b,0x47302c0b02c0b,0xf83e0f8741d03e,0x1d1001d00b0f83e,0xf8330f80b3ec0b,0xf8740043e02c3e,0x11cfb0f83e00474,0x2c740f8740f8fb,0x2c3e02c0b1d074,0x2c0b02c0b0f83e,0x2c7402c0b3ec0b,0xcc3302c0b1d074,0x1d03e1d24d0f80b,0x2c0b3ec420f83e,0x3ec0b4000b02cfb,0x2c061d00b02c0b,0x3ec0b02c061d00b,0xf80c0f80b3ec0b,0x4fb02c0b02c0b,0x47402c0b02c0b,0x24000240002400,0x4000040002c00,0x4000000000000,0x40002c0002400,0x4010000900400,0x40102c090240b,0x330cc0000401,0x268010280100400,0x4010040100400,0x2c000040100401,0x400000fb02d00,0x2c0105c0101801,0x4010040003801,0x4000040100401,0x400000010043d,0x4000040100401,0x4010040100401,0x1c003ec0000400,0xfb0040000400,0x14010040100401,0x14050cc0501405,0x147b014050140a,0x147d0147d0147d,0x147d0147d0147d,0x1405014050147d,0x147d0140501405,0x1c0502c7d01405,0x14050cc0301405,0x1f4050000507402,0x1f40502c0512405,0xcc7d1f43306c7d,0x2805014050141d,0x14050143301005,0x147d0147d01433,0x14040107d0147d,0x14050147d0147d,0x10040140501405,0x1f4051f4050147d,0x50080500c05,0x1f4051f4051f405,0x6c7d1f47d01405,0x101d0cc7d1f433,0x240401c040cc33,0x2c050540402804,0x2c040180501804,0x18050180400405,0xcc0401c0500404,0x40501c0402805,0x40402c0502c04,0x174040100407004,0x10050100501005,0x14330100501005,0x10050100501033,0x14040140401404,0x14040140401404,0x8030140401404,0x69a640c0000c02,0x69a74141a0007a,0xda8008034147a,0xc026a803009a9,0xcc00414006ac02,0x14010140b00405,0x1467014010140a,0x14170180100401,0x140e02c0100401,0xc010140100c01,0x4013ec0100001,0x14050140501401,0x14030140b0141a,0x14000140001403,0x2c010040503001,0x80500c0503005,0x4050cc0500005,0x80200c0500405,0x300b4040b00003,0x4010040100400,0x4030f40200c01,0x8030080100c02,0x1f4010000100001,0x2c7d0cc7d0cc7d,0xf47d0047d0307d,0x2c7d1f47d1f47d,0x2c051f40100405,0x147d1f47d1f40c,0x1f4050147d0147d,0x1f4050140595005,0x2d011f4071f47d,0x1f40c0307d0307d,0x300200c0200c7d,0x1f47d0007d0000c,0x2a8aa124050147d,0x40b0340d02c49,0xcc332a80100401,0x409004012a8aa,0x3401004012a849,0x34aa02c0100401,0x2a8aa004aa004aa,0x2a8012a8aa2a8aa,0x4012a80d2a80b,0x4aa034012a801,0x4200b2a80100401,0x4012a8aa0340b,0x40b0041700406,0x401004012a80e,0xf4012a80100401,0x4012a8aa00401,0x4012a80100401,0x2a8010040100401,0x2a8072a80d2a801,0x4aa034012a801,0xc8320040100401,0x3d0491f40101005,0x4041f43312405,0x280b0100a02804,0xf0350d43c02c0a,0x40b02c0101004,0x124491f4051f405,0x2c0b0c80401032,0x3007404074040b,0xc02008030300b,0x1405000330cc00,0x31010140b02c05,0x300c125ad0300c,0x6b8050140101405,0x4050143301405,0x14050140501405,0xf40502c0502805,0x14053ec0500405,0x401014050380b,0x14050140501405,0x14054040701405,0xc05008050300b,0x14050cc3301405,0x14050300505400,0x14052a80501405,0x310102c0501405,0x300c125af0300c,0x42c0c]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_6 : List (List Nat) := [[w8,w139,w165,w206,w227,w250,w262],[w8,w139,w165,w206,w227,w262,w264],[w8,w139,w165,w193,w227,w255,w262],[w8,w15,w139,w165,w193,w227,w262],[w8,w139,w165,w193,w205,w227,w262],[w8,w28,w139,w165,w193,w227,w262],[w111,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w212,w227,w262],[w139,w140,w165,w193,w206,w227,w262],[w52,w139,w165,w206,w227,w262,w264],[w52,w139,w165,w193,w205,w227,w262],[w42,w139,w165,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_6 : LevelN true n76_T 8 n76_d8_6 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 1024 6 [0x1f4330000701c00,0x24e1f40a0000a,0x1f406000061f433,0x2c000240900033,0x2c7d018000187d,0x2c0002c7d40400,0x1f4001f4004047d,0x1c001f4001f400,0x70240002400,0xb1f4001f40b,0xcc330cc7d0007d,0xcc330cc1500033,0x4040b01c0702c00,0xcc330010102c0b,0xcc000cc336c033,0x4050102c0701c0b,0x30074050102c0b,0x2c0002d010000c,0x300b0300702d01,0x6c3301c0701c07,0x93c1b028330281b,0x18330183300433,0x30090240900433,0x300b02c0b02c01,0x1c0601c0c03001,0x158091580c03006,0x1c0906c090cc09,0x1c0901c0902407,0x1c090240b02c0c,0xcc1b06c3302407,0x2c0c01c330cc07,0x300701c0c0300b,0x1c1b0cc1b0cc07,0x300c02c0b0300c,0x300c01c070300c,0x1c0702c0702c07,0x300b0cc0701c0c,0xcc0201c070080c,0x9407d108021087d,0x18020187d02c02,0x83e0f80002c7d,0x8060080600833,0x80b1f43d00833,0x87d0083d1f40b,0x87d0087d0087d,0x1c3e0003e00007,0xcc02008020cc02,0x1c0b1f4021f402,0x330cc0002c07,0x2dad0cc0200833,0xcd0901c006bc0b,0x2d090003301db0,0x6c0702c0700802,0xcc330cc070cc0b,0x2d0a0010a02c00,0xcc0202c026c433,0xcc030cc0300403,0xc0701c0300403,0x1f46900c691f433,0xc071f40b00e51,0x11c470000b1f407,0x2c0302c7d00403,0xc3300c030047d,0xcc030cc030cc03,0xcc3302c0301c03,0xcc0302c3300c33,0xc7d00c7d00c15,0x700c7d00c7d,0x1f40301c4700047,0x2c0701c0b1f403,0x2c49000330cc00,0x1c3301c001240b,0x2c1b01c0b00033,0x2c0002c0001c33,0xcc3300c0b02c03,0xe520cc6900c69,0x2c0c00c0c0300b,0xc1e00c0100c0b,0x3ec4711c0100c1e,0x2c0302c0b00403,0x11c0311c030040c,0xc0302c0303003,0x11c4702c0300c03,0xc0b00c0b11c0b,0xc0b0300c02c0c,0xcc3302c030cc33,0xc0c02c0b0300b,0x2c030300b4040c,0x2c0b0300b4040b,0xc0b0300b0300b,0xcc036c8330cc33,0x2c0c0cc0c0cc0b,0x8010080b02c0b,0x8010081d0081d,0x1081d0740202c0b,0x2c0294c1d10802,0x2c0b018020180c,0x2c01008fb0f83e,0x8010300b0080b,0x81d0080200802,0x2c024040c0081d,0xcc020cc330080c,0xf802030330300b,0x2c02030020f802,0xf80b0f83e02c02,0x2c0c0080b0080b,0xcc3302c0b0300c,0x2c0c02c0b0300b,0x2c0b0300b4040b,0x2c0b0300b0300b,0x1c070140b02c0b,0x28050280502005,0x187d02c0502405,0x40502c7d01805,0x4030180501803,0x30050240001c05,0x2c7d0040501c00,0x14050047d02c05,0x1f4050140a0140a,0xc0500c051f405,0x1c000140001c05,0x19c7d0147d19c05,0x1403014070140b,0x14130140001402,0x8030140b01413,0x1c1501c0000c02,0x2db301c0b00015,0xc150080301d0e,0xc026d00300815,0x2c0002c0005402,0x180b0f80a02813,0xf8060183e02c06,0x2c3d01c1d0f807,0x2c060180b0f40b,0x28070280601869,0xf40b02c3d01c1d,0x18070180601806,0x183d0181501c15,0x18070190f02db5,0x6d83d018101a40f,0x2c07054060f406,0x2c01004010f407,0x24120040102c01,0x2c0701c0b02412,0x2c070040100401,0x40b0040101c0b,0x2c010040100401,0x40102c0100401,0x40105c0600401,0x4010380b00401,0x4010040105001,0x4010040105401,0x1c010040102c01,0x1c0702c0100401,0x1c01004010040b,0x2c010040702c0b,0x4010040100401,0x2c0702c0701c01,0x4010040100407,0x4010f40100401,0x4010040100401,0x1c010040100401,0x1c0901c0701c01,0x280701db301c07,0x6d40601c0700407,0x500101c0701807,0x1c0101c0701c07,0x1c0101c0701c0b,0x1c0e0180701c07,0x2a5f01c0701c06,0x380e037c0a0280a,0x2c0701c0701cdf,0x1c0701c0b02c0b,0x1c0a0280a02807,0x1c0a01c0701c07,0x1c0702c0b02c0b,0x1c0701c0701c07,0x2c0b02c0b01c07,0x1c0701c0702c0b,0x1c0701c0701c07,0x1c0701c0701c07,0x2c0b1d80702c07,0x2db402c0b1d847,0x2c7602c764440b,0x2c7602c7605c0b,0x2c0b004760380b,0x2c0b02c766e01e,0x1d80b02c7605001,0x2c0b1d80b02c01,0x2c692f4bd1a401,0x1a4691a40b1d876,0x2c7602c0b1d869,0x1d87602c0b02c0b,0x1d8bd1a4bd1a40b,0x2c6902c0b02c0b,0x1d80b02c0b02c0b,0x1d8761d80b02d12,0x1d80b1d80b1d80b,0x2c761d80b02c0b,0x1a40b1d80b02c0b,0x100b1d80b1d80b,0x240402c0400401,0x2c050380402804,0x2c040180501804,0x18050180400405,0xcc0401c0500404,0x40501c040cc05,0x40402c0502c04,0x12404010043d004,0x10050100501005,0x10050100501005,0x4040140400405,0x14040140401404,0x14040140401404,0x8030140401404,0x68d82100000c02,0x68842100100084,0xdb90080300484,0xc022100300849,0x4002100021002]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_7 : List (List Nat) := [[w139,w165,w193,w206,w227,w248,w262],[w138,w139,w165,w193,w227,w255,w262],[w105,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w206,w227,w234,w262],[w55,w74,w139,w165,w193,w206,w227],[w55,w139,w165,w193,w227,w255,w262],[w17,w55,w139,w165,w193,w206,w227],[w139,w165,w227,w250,w255,w262],[w139,w165,w227,w255,w262,w264],[w18,w139,w165,w206,w227,w262],[w137,w139,w165,w193,w206,w227,w262],[w137,w139,w165,w193,w227,w255,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_7 : LevelN true n76_T 8 n76_d8_7 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 1024 6 [0x3ec0044c0044c00,0x4000f40002c00,0x330000026800,0x2c000240003800,0xfb02c0001c00,0x2cfb3ec0b44c01,0xcc000043d0f401,0x28331740000033,0x2c01028000cc33,0x43d0f4010040b,0xfb02d0002c00,0x5d00018fb02c00,0x1800038fb02c0b,0x4fb02cfb02c01,0x33004330f400,0x4010183d00400,0x4013ec0101800,0x1004003ec01,0x10040002c01,0x4070000b02c01,0xf40202c3d00801,0x9843d0f4021083d,0xe4060f43d0f402,0x3c0b0f43d01802,0xf4020cc0001c02,0x18020f40201c00,0xf4010f40201802,0xf8020f9680083d,0x80b0080f00a35,0x8020080000800,0xf4020f40f0f402,0x2c0f03c0b0f401,0x83d0025519c00,0x43d0f4010f402,0xf02c3902c00,0xf4010f4020083d,0x4010043d0f43d,0x4010003d00001,0x14010083d00801,0x28050200500401,0x2c050240502c05,0x2c1a018050181a,0x54061240300405,0x50011240301805,0xcc050cc0001c05,0x20080040501c00,0x4490040b0140b,0x28050280501423,0x141a0141a01405,0x14000140301403,0x14080200101400,0x28050680122001,0x50080500c05,0x20050040504c05,0x30080200c05,0x4000201a0640a,0xc010201a0200a,0xc02124036e802,0x80080300808,0x2a8aa04c0100008,0x40b0280a02c13,0xcd9b2a8010f43d,0xcc1c2a8aa0cc33,0x4092a8330cc09,0x2e630040b0340b,0xf4aa004aa028aa,0x2a8aa028aa2a8aa,0x2a80b2a8072a80a,0x2caa0040a2a80d,0x2a8010f43d004aa,0x2a8aa0340b4200b,0x2c17420060280b,0x4062a80e0340b,0x2a8010340b0340b,0xcc016f0330f43d,0x183d004aa0f4aa,0x3401018aa00401,0x4aa0340100401,0x4aa02c012a801,0x2a80b02c012a801,0x4010100100407,0x4040040508c01,0x14040040400405,0x140e0040522001,0x14010040500401,0x98c010140101401,0x38010100100405,0x10040040400404,0x10010040422c01,0x4040040400401,0x401011bb00404,0x10045a48b22004,0x14040148801088,0x14040140401404,0x10050100401404,0x10050100501005,0x4010040501005,0x380e05c2203801,0x4010f40100422,0x2a83e0f43d2a801,0x2c3d2a9ba0f43d,0xe4060f43d0f4aa,0x3c0b0f43d018aa,0x6f0330f4aa01caa,0x54070f4aa0f4aa,0x18aa0183d0f4aa,0x1083d0f4010f43d,0x2c42108aa2a96a,0x6bc492a80b2b4ad,0x43d0f43d0f4aa,0x2c3d0043d03c3d,0x2a8aa2a8aa2b4aa,0x4aa0f4aa0f4aa,0xf40f0f43d2a83d,0x2a80f02c3902caa,0xf4010f43d0f43d,0x4010043d0f43d,0x4aa03c3d2a801,0x43d0f4010043d,0x5401004012a801,0x401004aa00401,0x4010040100488,0x2e801004aa004aa,0x4010040100401,0x4010040100401,0x2ec012a80e00401,0x2c012a801004aa,0x4012a801004aa,0x4aa004aa004aa,0x1c012a8aa004aa,0x2e8ba2a8aa124ba,0x40102cef3bc0b,0x2a90b42caa00401,0x2a8012a8ef2a80b,0x2a8aa2a8aa2a801,0x2caa0040100401,0x4aa2a80e02c17,0x61d6d2a8010043d,0xcc33054078d98e,0x2c060180b01db0,0x2c390540601815,0xcc33054070e40b,0x2c060180b01e58,0x2c390540601815,0xcc0f03c070e40b,0x2c0702c07050b6,0x180b0180601806,0xe4390180f02c0f,0x621700e40602c06,0x1c1b06c078dd8f,0x2c3d99806019bd,0x3c060180f0f40b,0x1a6501c1b06c07,0xf40b02c3d6f806,0x401b03c060180f,0x1c3d01c0b01c14,0xf5bf01c0603c06,0x180f0183d0180f,0x2c0f018060180f,0x1c3301c3303c0f,0x503301c3301c33,0x380701dc00cc07,0x380b0380702c0e,0xce38641895c407,0xcc3301c330741d,0xcc0e02c0b03807,0xcc3301c330741d,0x1c0e02c0b03807,0x3807050336fc33,0x1c0e0380b02c0e,0x140b038070380b,0x28050700501806,0x2c050f80502805,0x2c1a0180501806,0x54060f80300405,0x14010f80301805,0x10143e00007,0x140b0780101407,0x141c014010f40b,0x14060143e01405,0x14060f8030141a,0xf8000143e00c06,0x141e014000cc05,0xc05018050683d,0x50f802014ee,0x78050f4050cc05,0x30080200c05,0xf4000541a3b806,0xc064601a3b806,0xc023b8030f802,0x3e00803008ee,0x18060083d0001e,0x108020f83e5cc02,0x180602c020f83e,0x1c0202c1e01802,0x1c000cc020f800,0x783d0083e0f802,0x83d0f40b0080b,0x83e0f8020f977,0xf8000081e00806,0x183e008000cc02,0x78020f80201802,0x78060181e0f402,0x7043e0003310800,0x783d0f83e00802,0x7815018000f41e,0x18020080600015,0x1918079bd0183d,0x1e0003e3b83e,0x83d009c20f43d,62]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_8 : List (List Nat) := [[w54,w139,w165,w193,w227,w255,w262],[w17,w139,w165,w193,w227,w255,w262],[w139,w165,w193,w227,w252,w255,w262],[w139,w165,w193,w227,w252,w262],[w1,w139,w165,w193,w227,w262],[w129,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w227,w254,w262],[w9,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w227,w253,w262],[w133,w139,w165,w193,w206,w227,w262],[w1,w17,w139,w165,w193,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_8 : LevelN true n76_T 8 n76_d8_8 :=
  levelStep_fast (nl := 168) (nx := n76_x7) (hintWords 1024 6 [0xf8aa0f835108aa,0x2a8060183570c35,0xd4062a8060d40b,0x2a8330d4072a80b,0x108420d4070d442,0x2caa02c350f4aa,0x2a8aa5e0350f435,0x78060181e0d442,0xd43e2a8330f8aa,0x783d7103e0d442,0x2a8352a8350f41e,0x2a8330d4422a835,0x108350183510835,0x2a8aa0d4aa0d406,0x18aa0541e05406,0x6f8060f4060d435,0x1a4691a4064681e,0x19c3d0f4aa078aa,0xf401108350f435,0x2c3d0f40102c3d,0xf40102c3d0f401,0xf4070f40102c3d,0xf43d018010e406,0x40b0f43d03c0b,0x4060f4100f401,0x43d0f40f01801,0x124671257901c07,0x2c0702c0701c0b,0xf43d0f43d01c0b,0xf4010f40b0f401,0x2c0702c0701c0b,0xf43d0f43d01c0b,0xf4010f40b0f401,0x1c0b01c0b01c07,0x1c0101c3d01c3d,0x4010043d0f43d,0x1c3d0f40700401,0x714010f4010f407,0x5e8010043d0f43d,0x180602c3e1083e,0x40b0cc3e02c0b,0x41e0f41e0f43d,0x183d019c20f43d,0xf43d004490f43d,0x2c0b0180602c01,0xf43d0040b0cc42,0xf43d0041e0f41e,0xf43d0183d01a6a,0x2c010f43d00467,0x4060780b0e406,0xf4390f4060183d,0x18060040f0f40b,0x183d0183d0180b,0xf43d0183d0041e,0x1c010051b0f41e,0xf40101c3d0783d,0x783d0040100401,0xf43d0f43d0043d,0xf4060180601801,0x5401018010f43d,0x3c0b124671257b,0x2db11240b02c0f,0x2c010041e07801,0x2c0f03c0b0040b,0x780102e5919c0b,0x40b02c010041e,0x2c0f02c3902c0b,0x40f02c3907801,0x3c0b03c0b03c01,0x3c1e0040146c0f,0x3c0b004100040b,0x3c15005c50040b,0x108010f8010f801,0x4390180110801,0x4100543303c06,0xf8420f97c03c15,0xf80b02c060180b,0x40b02c0102c33,0x1080b02c060180b,0x40b02c0102c33,0x180f02c390180b,0x40f02c0f01801,0x18050040b02c01,0x140a0143301406,0x1f40b0143e0140a,0x140b1f40601406,0xc060140600c01,0x14090000101401,0x1f401014070000c,0x14011f40b0140b,0x147d0140501405,0x1805018030147d,0x50000701403,0x2c7d0147d01407,0x80500c0501805,0xf4050cc0500005,0x80200c0502c05,0xcc070cc0600003,0xcc0b06c060f400,0xcc030f80200c06,0x8030083300c02,0x6003d0000b0003e,0x3c0f02e396458c,0x6c8330cd9e02c0b,0x3e6f0781e7180b,0x3c0f02c0f02c0b,0x968330ce4602c0b,0x3dc70781e9b80b,0xe40b02c0f02c0b,0xe41e02c0b03c0b,0x3c0b02c1e03c0b,0x50100cc0b03c0b,0x3c0b02c0b03c0b,0x3c1e02c0b03c1e,0x141c0140100405,0x14490140a0140a,0x1f406014061f40b,0x140600c010140b,0x70140100c06,0x14070000c01409,0x1f40b0140b1f401,0x14050140501401,0x14030147d0147d,0x50000701403,0x1f4051f40101407,0xc0501c0502c01,0x54050000500805,0xc0502c0500405,0x404070000300802,0x30070040003007,0x540200c010300b,0x80c00c0212403,0xb0000c00803,0x2c3e1083e60801,0x743e01c0b01806,0x4010180600407,0x180602c0102c0b,0x4070744201c0b,0x2c0b0040101806,0x3c070e40601c01,0x4010180600406,0x40103c0b03c06,0x4100040603c06,0x40f0040101c0b,0x4010140f00401,0x2c050280502c05,0x180b02c0512405,0x40502c0b01805,0x18050540602c03,0x1c050500102c03,0x1c0002c0502c00,0x140b02c0b00405,0x14150040b0040b,0x140b0140501405,0x1403014030140b,0x140002c0502c00,0x2ec010140b02c01,0xc0502c0502c01,0x2c050000500805,0xc0502c0500405,0x2c0b0000300802,0x2c0b0040002c0b,0x2c0200c0102c0b,0x80b00c0202c03,0xb0000b00803,0x4100040100401,0x4010040100401,0x4010040100401,0x41002c0100401,0x401005c500401,0x40b004010040b,0x4010040b00401,0x1801004010040b,0x2c010040100439,0x40102c010040f,0x2c491244912401,0x2c0b02c0b02c0b,0x40102c010040b,0x2c0b02c0b02c01,0x2c010040b02c0b,0x2c0b02c0100401,0x4010040b02c0b,0x4010040100401,0x40b00401]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8 : List (List Nat) := (((n76_d8_0 ++ n76_d8_1) ++ (n76_d8_2 ++ n76_d8_3)) ++ ((n76_d8_4 ++ n76_d8_5) ++ (n76_d8_6 ++ (n76_d8_7 ++ n76_d8_8))))
theorem n76_l8 : LevelN true n76_T 8 n76_d8 := (LevelN_append (LevelN_append (LevelN_append n76_l8_0 n76_l8_1) (LevelN_append n76_l8_2 n76_l8_3)) (LevelN_append (LevelN_append n76_l8_4 n76_l8_5) (LevelN_append n76_l8_6 (LevelN_append n76_l8_7 n76_l8_8))))
def n76_x8 := toC16 n76_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len8 : 107 = n76_d8.length := by decide +kernel
def n76_d9_0 : List (List Nat) := [[w104,w139,w165,w193,w206,w227,w262],[w139,w165,w189,w193,w206,w227,w262],[w41,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w206,w221,w227,w262],[w23,w139,w165,w193,w206,w227,w262],[w132,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w206,w227,w249,w262],[w8,w139,w165,w193,w206,w227,w262],[w52,w139,w165,w193,w206,w227,w262],[w138,w139,w165,w193,w206,w227,w262],[w55,w139,w165,w193,w206,w227,w262],[w139,w165,w206,w227,w250,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l9_0 : LevelN true n76_T 9 n76_d9_0 :=
  levelStep_fast (nl := 107) (nx := n76_x8) (hintWords 512 7 [0x2024120904c2613,0x5c32170bc80320e,0x4842821070382208,0x49042150e48c2b22,0x724d250a8702814,0x4a811290e0565127,0x4b6592b070201c0e,0x4c272f09848252e,0x8410190c8202412,0x4838120e0483812,0x23381204022601c,0x4cba13108203219,0x23365d09974265d,0x641019044c42608,0x203211044c83208,0x4d04208088226608,0x2270219bcd84335,0x4ec10089d4e4d008,0x24240a9784c2412,0x241209090481212,0x242409238248e09,0x2812bc048481212,0x11c1409048282413,0x28260a098287c0a,0x241c09052f01413,0x488e0e0485c1217,0x542447090242814,0x48121509048133c,0x267c12090267a12,0x25781204839780e,0x325793f04af012bc,0x2592bca00257809,0x11c7d4223d047c47,0x2f093441f2f17943,0x4814110984c92bc,0x5c1417050381412,0x282a69098281c0a,0x514261305050d213,0x210260a0a84c260a,0x4c27b109838140e,0x29081309048240a,0x70d242211a5080a,0x490884338483812,0x1a4146905028140a,0x51c260a09828260a,0x210148409829080a,0x29bc84a4029080a,0x1a414de425241484,0x530d242a59a69442,0x2110867a69090884,0x181209210242467,0x480c140911c1206,0x242412090242409,0x787a1e048f4121d,0x182a06238780c06,0x182406dc9082847,0x1083a420a84c8412,0x180c061e8783c3d,0x380c17030380c06,0x543c14030782e06,0x19d01e0a0187a06,0x11c2a06238482806,0x187a060a0f40c14,0x543a12030543a15,0xf41c06328f42406,0xf43c1e1e8480c0e,0x4c8e15030502847,0x181c06dd11c2606,0x480c0e0305c0c17,0x540c15238540c12,0x181c3d0a8182a47,0x11c84470e1947a0e,0x1828470f0180c1e,0x748e150a0488e12,0x183c3d0f0787a47,0x540c060a11c3c06,0x787a420e9082a47,0x780c06030187a1e,0x187a060a8782806,0x540c47033a43c14,0xf40c141e8182847,0x547a1e0f0f42a06,0x1c26150a81c2c15,0x540e0e03eec2a13,0x382a070b81c2e17,0x5442a150a8500e0e,0x1c28140abb82a07,0x382a0b0a81c2412,0x6fb7a15058380e0e,0x1c0e0b09070241c,0x4824120a849dc0b,0x2c3812038542a15,0x3b816070382c240b,0x1c2a1503bb82a15,0x2c0e0baa82c1754,0x1c2a070a81c0e07,0x1c0ef605d580e0b,0x55ddc070abb82a15,0x1c16070a854160b,0x24120909024240b,0x4812470491c1209,0x242409090cc2a12,0x3ec12fb048482412,0x11c7c3e23bec1209,0x2786120a8cc6615,0x3ec9213090481212,0x3ec12fb04bec92fb,0x381209813eeb209,0x3ec2e09070242e09,0xf88e09813eeb409,0x2428471f5708f5b,0x5748e15238481212,0x482c33af0f9f6fb,0x26be1219bedf649,0x542a1204839f60e,0x4c6613b049c6615,0x4042f01070339b61,0x546614198381817,0x4824330a0cc2a33,0x5901c0c07032c633,0x40418120e04839d0,0x54661d0e8cc1901,0x702a12090486615,0x32030106048180c,0xcc6615198743a33,0x404196706032cc15,0x58196880832020c,0x302c0cb48301901,0xcc676b19da86633,0x302b6d0e830196c,0x1c24130981c660c,0x1c2613055b82612,0x5c0e170b84c0e0e,0x1a42607070382607,0x4cd21303dbc2a13,0x4c0e150981c2814,0x4fb60b0701c1c0b,0x2c0e070584c140a,0x542a07349088469,0x1c16670582cce07,0x1c1469051a41607,0x4c2a130984c1413,0x1c160705828160b,0x2c0e15038540e07,0x1080e078802ee207,0x2ee46903854d215,0x2c0e0b03854840b,0x4d3529008381c0e,0x381c01ef2682601,0x381c0e0085c1c17,0x42a010a0041c0e,0x5d13415008500215,0x3824010aa6ac601,0x3b64123384a601c,0x47a3d008381c0e,0x381c0e09070241c,0x381c0e090041c0e,0x19f7e011e8f4020e,0x4020e07004cfd1,0x382e0e070047a3d,0x381c0e070041c0e,0xf4ca01ba8f40201,0x41c01008041c01,0x482613008041c0e,0x381c0abb04c2401,0x42e0e0b8281c01,0x4c020e07038140e,0x42801098042a01,0x54261300ddc2613,0x281531098382601,0x41c0a050382613,0x126ce49aa8047a3d,0x2af001070381c01,0x47a3d00828140a,0x2826010504c1413,0xf47a01070381c0e,0x281c0e0b8281c01,0x4020e070381401,0x38023d32806f23d,0x381c01070040201,0x6ce913f995e8020e,0x5a2b2150a0502814,0x382e170b85c2e15,0x5428140a0502e0e,0x5c2e170b857a7c4,0x5ec28140b8381c17,0x5c2e170b8502814,0x382e17070382e17,0x5c2e0e0705c1c0e,0x17070381c0e]) n76_cfg n76_l8 n76_len8 rfl (by decide +kernel)
def n76_d9_1 : List (List Nat) := [[w139,w165,w206,w227,w262,w264],[w139,w165,w193,w206,w227,w255,w262],[w139,w165,w193,w227,w255,w262],[w15,w139,w165,w193,w227,w262],[w27,w139,w165,w193,w206,w227,w262],[w139,w165,w193,w205,w227,w262],[w28,w139,w165,w193,w227,w262],[w139,w165,w193,w206,w226,w227,w262],[w17,w139,w165,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l9_1 : LevelN true n76_T 9 n76_d9_1 :=
  levelStep_fast (nl := 107) (nx := n76_x8) (hintWords 512 7 [0x502814da5268133,0x381ddcb4d6aac14,0x501c0e070381c0e,0x5c7a9c5e08502814,0x381c0e070381c0e,0x502814be050280e,0x381c0e070381c0e,0x381c0e070381c0e,0x381c0e070381c0e,0x1087d34070381d7d,0x507c1e030183c3e,0x54283e0a8182a06,0x480d7e1f0f8663e,0x783c3d090f82a06,0x50841e030183c3d,0x5428420a8182a06,0x4c0de9211086642,0x783c3d099082a06,0x3c0c390303c0c3d,0x543c14030787206,0x380c17030380c06,0x603c14030f42e06,0x5028330a0506606,0xf42a14030540c14,0x540c0f1e83c0c14,0xf43c1e1e8502833,0x181c3d07018ca3d,0xe41fb5a55066a15,0x5fc2b6aad8541e39,0x7901e0fbafac2a15,0x7578c15078e4720f,0x3fc1800a857d415,0x601f7b1c83ef20f,0x3c1e39078e41e39,0x502814078601f7c,0x3f0782c083c1e15,0x5028140a6102a0f,0x2d96c100a0502814,0x4028140c0502810,0x6da97429b1942810,0x5aeb815082d96c10,0x2d8206508040ca15,0x1942bd6e385420b6,0x4028b6081942010,0x4702014080416d1c,0x540c65080402a10,0x1b0a3e09018243e,0x7c084130304c8415,0x182e170a0181c06,0x540c0e070540c17,0x540c140a01c3014,0x4dcca3d070181c3d,0x2c0c06058f8843e,0xcc7c071f0180c3e,0x18163d0582c7a07,0x1c8406031081606,0xf4160b1e81c6642,0x500c07030180c06,0x2c28061e8182a07,0xcc2a060a01c0d1d,0x187a060a0f42814,0x50e703d0382c0e15,0x501c0e0703b6f4c,0x776d95dab8502814,0x381c0e070381c0e,0x72384140a050280e,0x381c0e0703ae5d7,0x381c0e070382e0e,0x381c0e070381c17,0x530c140a0381c0e,0x381c0e0a0382814,0x54ca15328541c0e,0x382e0e071942a65,0x6102a650a8541c0e,0x5368939070501c15,0x5782a0e070381db8,0x381c0e070382b6d,0x57b1c90a8381c0e,0x5c1c0e070381c0e,0x381c0e070381c0e,0x4e81c0e070381c0e,0x2c0e0705924ce49,0x1242a01008f47a01,0x1240e1200e1c9212,0x2c020b058040e15,0x47a3d0082c0e07,0x7e4670999c2a01,0x2c02070a99c0e13,0x4023d03804020b,0x380e170b8380e0e,0x5c0e07070041c0e,0x2c1c070081c1c07,0x542a010a004020e,0x5402140a8500388,0x40e15008547a01,0x380e0e00804020e,0x381c0b07054020e,0x2ec6010a8041c07,0x7380389058480212,0x7e80b09804260b,0x3802170705c160e,0x50ca01070381c0b,0x6102b8a008540214,0x54020e0702c2801,0x38164933926760e,0x2c023d1e804160e,0x2c1c0b0082c6633,0x4160e0702fca01,0x2c6633058047a3d,0x6f401058381601,0x2c2e0b058047a3d,0x38160e05804160e,0xf4ca01c08f40201,0x41c01008041c01,0x1c0e058381615]) n76_cfg n76_l8 n76_len8 rfl (by decide +kernel)
def n76_d9 : List (List Nat) := (n76_d9_0 ++ n76_d9_1)
theorem n76_l9 : LevelN true n76_T 9 n76_d9 := (LevelN_append n76_l9_0 n76_l9_1)
def n76_x9 := toC16 n76_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len9 : 21 = n76_d9.length := by decide +kernel
def n76_d10_0 : List (List Nat) := [[w139,w165,w193,w206,w227,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l10_0 : LevelN true n76_T 10 n76_d10_0 :=
  levelStep_fast (nl := 21) (nx := n76_x9) (hintWords 512 7 [0x5c2e0e9bc8a4320,0x49a4a149248c280e,0x3a7e0e074a67b27,0x5273380a0382e17,0x381d3e944f2773a,0x5c1c170705c1d2a,0x4b01c0e0bc5c1d2b,0x525d2d0a03a2e0e,0x1941c0e98852612f,0x1340703a6732]) n76_cfg n76_l9 n76_len9 rfl (by decide +kernel)
def n76_d10 : List (List Nat) := n76_d10_0
theorem n76_l10 : LevelN true n76_T 10 n76_d10 := n76_l10_0
def n76_x10 := toC16 n76_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len10 : 1 = n76_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 11 :=
  lowSearch n76_B n76_l10 (by decide +kernel)


def raw : Nat := 7378847309380450552
def wit : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [5]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [15, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n76_T) (V := 13) (p0 := 4) (p1 := 36) (p2 := 39) (p3 := 55)
    (by decide +kernel) (by decide +kernel) n76_B n76_L h hlt

end PEqualNP.Outside.V_meta_128059__k13

theorem PEqualNP.Outside.V_meta_128059__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7378847309380450552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7378847309380450552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128059__k13.upper, PEqualNP.Outside.V_meta_128059__k13.lower⟩
