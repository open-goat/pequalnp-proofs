import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127846__k13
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

def A : Nat := 0xaaaa
def B : Nat := 0xa0a0a0a
def C : Nat := 0x33330000
def D : Nat := 0xaaaaaaaa
def E : Nat := 0xf0f0f0f0
def F : Nat := 0xfcfcfcfc
def G : Nat := 0xff00ff00
def H : Nat := 0xffff0000
def I : Nat := 0xffffcccc
def J : Nat := 0xffffeeee
def K : Nat := 0xfffff0f0
def L : Nat := 0xfffffcfc
def M : Nat := 0xa0a00000a0a
def N : Nat := 0x222200002222
def O : Nat := 0x303000003030
def P : Nat := 0x313000003130
def Q : Nat := 0xaa000000aa00
def R : Nat := 0xaaaa0000aaaa
def S : Nat := 0xeeee0000eeee
def T : Nat := 0xf0f00000f0f0
def U : Nat := 0xfafa0000fafa
def V : Nat := 0xfcfc0000fcfc
def X : Nat := 0xff000000ff00
def Y : Nat := 0xffaa0000ffaa
def Z : Nat := 0xffcc0000ffcc
def AA : Nat := 0xfff00000fff0
def AB : Nat := 0xffff0000aaaa
def AC : Nat := 0xffff0000f0f0
def AD : Nat := 0xe000e000e000e
def AE : Nat := 0xf0000000f0000
def AF : Nat := 0xaa00aa00aa00aa
def AG : Nat := 0xaaaaaa00aaaaaa
def AH : Nat := 0xcc00cc00cc00cc
def AI : Nat := 0xee00ee00ee00ee
def AJ : Nat := 0xf000f000f000f0
def AK : Nat := 0xf0aafa00f0aafa
def AL : Nat := 0xf800f800f800f8
def AM : Nat := 0xfa00fa00fa00fa
def AN : Nat := 0xfc00fc00fc00fc
def AO : Nat := 0xff000000ff0000
def AP : Nat := 0xff00aa00ff00aa
def AQ : Nat := 0xff00cc00ff00cc
def AR : Nat := 0xff00f000ff00f0
def AS : Nat := 0x202020202020202
def AT : Nat := 0x202222202022222
def AU : Nat := 0x2aa02aa02aa02aa
def AV : Nat := 0x302030203020302
def AW : Nat := 0x700070007000700
def AX : Nat := 0x808080808080808
def AY : Nat := 0xa000a000a000a00
def AZ : Nat := 0xa020a020a020a02
def BA : Nat := 0xa0a0a0a0a0a0a0a
def BB : Nat := 0xa0a2a2a0a0a2a2a
def BC : Nat := 0xa0aaaaa0a0aaaaa
def BD : Nat := 0xaaa0aaa0aaa0aaa
def BE : Nat := 0xc080c080c080c08
def BF : Nat := 0xc0c0c0c0c0c0c0c
def BG : Nat := 0xe000e000e000e00
def BH : Nat := 0xe0e0e0e0e0e0e0e
def BI : Nat := 0xf000f000f000f00
def BJ : Nat := 0xf0a0f0a0f0a0f0a
def BK : Nat := 0xf0c0f0c0f0c0f0c
def BL : Nat := 0xf0f00000f0f0000
def BM : Nat := 0xf0f0a0a0f0f0a0a
def BN : Nat := 0xf0f0c0c0f0f0c0c
def BO : Nat := 0xf0f0f000f0f0f00
def BP : Nat := 0xf0f0f0f0a0a0a0a
def BQ : Nat := 0xf0f3f3f0a0a2a2a
def BR : Nat := 0x2020303020203030
def BS : Nat := 0x20f020f020f020f0
def BT : Nat := 0x20f020f022ff20fc
def BU : Nat := 0x2200220022002200
def BV : Nat := 0x2222222222222222
def BW : Nat := 0x2222222233332222
def BX : Nat := 0x22aa22aa22aa22aa
def BY : Nat := 0x22ff00cc22ff00cc
def BZ : Nat := 0x22ff20fc22ff20fc
def CA : Nat := 0x2a2a2a2a2a2a2a2a
def CB : Nat := 0x3030303030303030
def CC : Nat := 0x3030303033333030
def CD : Nat := 0x3232303032323030
def CE : Nat := 0x3232323232323232
def CF : Nat := 0x3300330033003300
def CG : Nat := 0x3303330033033300
def CH : Nat := 0x3322332233223322
def CI : Nat := 0x3330333033303330
def CJ : Nat := 0x3333000033330000
def CK : Nat := 0x3333222233332222
def CL : Nat := 0x3333303033333030
def CM : Nat := 0x3333330033333300
def CN : Nat := 0x3333333033333330
def CO : Nat := 0x3333333322222222
def CP : Nat := 0x3333333330303030
def CQ : Nat := 0x3c3c3c3c3c3c3c3c
def CR : Nat := 0x4444444444444444
def CS : Nat := 0x44cc44cc44cc44cc
def CT : Nat := 0x4c4c4c4c4c4c4c4c
def CU : Nat := 0x5050505050505050
def CV : Nat := 0x5054505450545054
def CW : Nat := 0x50f050f050f050f0
def CX : Nat := 0x5500550055005500
def CY : Nat := 0x550055005f005f00
def CZ : Nat := 0x55005500ff00dd00
def DA : Nat := 0x55005f0055005f00
def DB : Nat := 0x5500ff005500ff00
def DC : Nat := 0x5550555055505550
def DD : Nat := 0x5555000055550000
def DE : Nat := 0x5555444455554444
def DF : Nat := 0x555544445f5f4c4c
def DG : Nat := 0x5555505055555050
def DH : Nat := 0x5555545455555454
def DI : Nat := 0x5555777750507070
def DJ : Nat := 0x5f005f005f005f00
def DK : Nat := 0x6666666666666666
def DL : Nat := 0x66cc66cc66cc66cc
def DM : Nat := 0x7700770077007700
def DN : Nat := 0x8080808080808080
def DO : Nat := 0x8800880088008800
def DP : Nat := 0x8888888888888888
def DQ : Nat := 0x888888aa888888aa
def DR : Nat := 0x8888aaaa8888aaaa
def DS : Nat := 0x88aa88aa88aa88aa
def DT : Nat := 0x8a8a8a8a8a8a8a8a
def DU : Nat := 0x9898989898989898
def DV : Nat := 0xa000a000a000a000
def DW : Nat := 0xa0a0a0a0a0a0a0a0
def DX : Nat := 0xa0a0a0a0aaa0aaa0
def DY : Nat := 0xa0a0a0a0aaaaa0a0
def DZ : Nat := 0xa0a0a0a0aaaaa8a8
def EA : Nat := 0xa0a0a0a0ffffa0a0
def EB : Nat := 0xa0a0aaaaa0a0aaaa
def EC : Nat := 0xa0a0b0b0a0a0b0b0
def ED : Nat := 0xa0a0f0f0a0a0f0f0
def EE : Nat := 0xa0a8a0a8a0a8a0a8
def EF : Nat := 0xa0aaa0aaa0aaa0aa
def EG : Nat := 0xa0f0a0f0a0f0a0f0
def EH : Nat := 0xa2a2a0a0a2a2a0a0
def EI : Nat := 0xa2a2a2a2a2a2a2a2
def EJ : Nat := 0xa8a8a8a8a8a8a8a8
def EK : Nat := 0xaa00aa00aa00aa00
def EL : Nat := 0xaa00ff00aa00ff00
def EM : Nat := 0xaa22aa22aa22aa22
def EN : Nat := 0xaa88aa88aa88aa88
def EO : Nat := 0xaaa0a0a0aaa0a0a0
def EP : Nat := 0xaaaa0000aaaa0000
def EQ : Nat := 0xaaaa00aaaaaa00aa
def ER : Nat := 0xaaaa0a0aaaaa0a0a
def ES : Nat := 0xaaaa2020aaaa2020
def ET : Nat := 0xaaaa8888aaaa8888
def EU : Nat := 0xaaaa8a8aaaaa8a8a
def EV : Nat := 0xaaaaa0a0aaaaa0a0
def EW : Nat := 0xaaaaa8a8aaaaa8a8
def EX : Nat := 0xaaaaaaaa00000a0a
def EY : Nat := 0xaaaaaaaa00002222
def EZ : Nat := 0xaaaaaaaa0000aaaa
def FA : Nat := 0xaaaaaaaa00aa00aa
def FB : Nat := 0xaaaaaaaa02020202
def FC : Nat := 0xaaaaaaaa8888aaaa
def FD : Nat := 0xaaaaaaaaa0a0a0a0
def FE : Nat := 0xaaaaaaaaaaaa8888
def FF : Nat := 0xaaaaaaaaaaaaa0a0
def FG : Nat := 0xaaaaaaaaaaaaaaaa
def FH : Nat := 0xaaaaaaaaffffeeee
def FI : Nat := 0xaaafaaaaaaafaaaa
def FJ : Nat := 0xaaccaaccaaccaacc
def FK : Nat := 0xaafaaafaaafaaafa
def FL : Nat := 0xaaffa0f0aaffa0f0
def FM : Nat := 0xaaffaaaaaaffaaaa
def FN : Nat := 0xaeaeaeaeaeaeaeae
def FO : Nat := 0xafaaafaaafaaafaa
def FP : Nat := 0xafafaaaaafafaaaa
def FQ : Nat := 0xb0b0b0b0b0b0b0b0
def FR : Nat := 0xba30ba30ba30ba30
def FS : Nat := 0xbb00bb00bb00bb00
def FT : Nat := 0xbbbabbbabbbabbba
def FU : Nat := 0xbbbbaaaabbbbaaaa
def FV : Nat := 0xbbbbbbaabbbbbbaa
def FW : Nat := 0xc0c0c0c0c0c0c0c0
def FX : Nat := 0xc0c0f0f0c0c0f0f0
def FY : Nat := 0xc0c4c0c4c0c4c0c4
def FZ : Nat := 0xc0ccc0ccc0ccc0cc
def GA : Nat := 0xc8c8c8c8c8c8c8c8
def GB : Nat := 0xcc00cc00cc00cc00
def GC : Nat := 0xcc88cc88cc88cc88
def GD : Nat := 0xccc0ccc0ccc0ccc0
def GE : Nat := 0xcccc8888cccc8888
def GF : Nat := 0xcccccc00cccccc00
def GG : Nat := 0xcccccccccccccccc
def GH : Nat := 0xccccccccffffcccc
def GI : Nat := 0xcccceeeecccceeee
def GJ : Nat := 0xccccfcfcccccfcfc
def GK : Nat := 0xccfc0000ccfc0000
def GM : Nat := 0xccfc88f8ccfc88f8
def GN : Nat := 0xccfcccfcccfcccfc
def GO : Nat := 0xccffccccccffcccc
def GP : Nat := 0xcececececececece
def GQ : Nat := 0xcfcccfcccfcccfcc
def GR : Nat := 0xcfcecfcecfcecfce
def GS : Nat := 0xcfcfcccccfcfcccc
def GT : Nat := 0xdcdcdcdcdcdcdcdc
def GU : Nat := 0xdd00dd00dd00dd00
def GV : Nat := 0xdd00fd30dd00fd30
def GW : Nat := 0xdddcdddcdddcdddc
def GX : Nat := 0xddddccccddddcccc
def GY : Nat := 0xe0e0e0e0e0e0e0e0
def GZ : Nat := 0xeac0eac0eac0eac0
def HA : Nat := 0xeaeaeaeaeaeaeaea
def HB : Nat := 0xecececececececec
def HC : Nat := 0xee00ee00ee00ee00
def HD : Nat := 0xeecceecceecceecc
def HE : Nat := 0xeeee0000eeee0000
def HF : Nat := 0xeeeecccceeeecccc
def HG : Nat := 0xeeeee0e0eeeee0e0
def HH : Nat := 0xeeeeeeeecccceeee
def HI : Nat := 0xeeeeeeeeeeeeeeee
def HJ : Nat := 0xf000f000f000f000
def HK : Nat := 0xf000f000ff00fc00
def HL : Nat := 0xf000ff00f000ff00
def HM : Nat := 0xf0a0f0a0f0a0f0a0
def HN : Nat := 0xf0f00000f0f00000
def HO : Nat := 0xf0f0c0c0f0f0c0c0
def HP : Nat := 0xf0f0f0f0f0f0f0f0
def HQ : Nat := 0xf0f0f0f0fff0fff0
def HR : Nat := 0xf0f0f0f0fffff0f0
def HS : Nat := 0xf0f0f0f0fffffcfc
def HT : Nat := 0xf0f0fafaf0f0fafa
def HU : Nat := 0xf0f0fff0f0f0fff0
def HV : Nat := 0xf0f0fffaf0f0fffa
def HW : Nat := 0xf0fcf0fcf0fcf0fc
def HX : Nat := 0xf0fff0f0f0fff0f0
def HY : Nat := 0xf100f100f100f100
def HZ : Nat := 0xf2f2c0c0f2f2c0c0
def IA : Nat := 0xf2f2f2f2f2f2f2f2
def IB : Nat := 0xf3f3f0f0f3f3f0f0
def IC : Nat := 0xf500f500f500f500
def ID : Nat := 0xf5f0f5f0f5f0f5f0
def IE : Nat := 0xf5f0f5f0fff0fff0
def IF : Nat := 0xf5f5c4c4f5f5c4c4
def IG : Nat := 0xf5f5f0f0f5f5f0f0
def IH : Nat := 0xf5f5f4f4f5f5f4f4
def II : Nat := 0xf800f800f800f800
def IJ : Nat := 0xf8f0f8f0f8f0f8f0
def IK : Nat := 0xf8f8f8f8f8f8f8f8
def IL : Nat := 0xfa00fa00fa00fa00
def IM : Nat := 0xfaf0faf0faf0faf0
def IN : Nat := 0xfafac8c8fafac8c8
def IO : Nat := 0xfafaf0f0fafaf0f0
def IP : Nat := 0xfafaf8f8fafaf8f8
def IQ : Nat := 0xfafafafafafafafa
def IR : Nat := 0xfafefafefafefafe
def IS : Nat := 0xfbf8fbf8fbf8fbf8
def IT : Nat := 0xfcf0fcf0fcf0fcf0
def IU : Nat := 0xfcfc0000fcfc0000
def IV : Nat := 0xfcfcccccfcfccccc
def IW : Nat := 0xfcfcfcfcfcfcfcfc
def IX : Nat := 0xfdf0ccc0fdf0ccc0
def IY : Nat := 0xfdf0ddc0fdf0ddc0
def IZ : Nat := 0xfdf0fdf0fdf0fdf0
def JA : Nat := 0xfdfdccccfdfdcccc
def JB : Nat := 0xfefefefefefefefe
def JC : Nat := 0xff000000ff000000
def JD : Nat := 0xff005500ff005500
def JE : Nat := 0xff00aa00ff00aa00
def JF : Nat := 0xff00dd00ff00dd00
def JG : Nat := 0xff00f000ff00f000
def JH : Nat := 0xff00fc00ff00fc00
def JI : Nat := 0xff00ff000000ff00
def JJ : Nat := 0xff00ff00aa00aa00
def JK : Nat := 0xff00ff00f000f000
def JL : Nat := 0xff00ff00ff00ff00
def JM : Nat := 0xff0eff0eff0eff0e
def JN : Nat := 0xff0f0000ff0f0000
def JO : Nat := 0xff0fff00ff0fff00
def JP : Nat := 0xff30ff30ff30ff30
def JQ : Nat := 0xff33ff00ff33ff00
def JR : Nat := 0xff50ff50ff50ff50
def JS : Nat := 0xff55ff00ff55ff00
def JT : Nat := 0xffaa0000ffaa0000
def JU : Nat := 0xffaaffaaffa0ffa0
def JV : Nat := 0xffaaffaaffaaffaa
def JW : Nat := 0xffccffccffccffcc
def JX : Nat := 0xffcfccccffcfcccc
def JY : Nat := 0xffeeccccffeecccc
def JZ : Nat := 0xfff00000fff00000
def KA : Nat := 0xfff0f0f0fff0f0f0
def KB : Nat := 0xfff0ff00fff0ff00
def KC : Nat := 0xfff0fff0fff0fff0
def KD : Nat := 0xfff8fff8fff8fff8
def KE : Nat := 0xfffaaaaafffaaaaa
def KF : Nat := 0xfffafffafffafffa
def KG : Nat := 0xfffcccccfffccccc
def KH : Nat := 0xfffcfffcfffcfffc
def KI : Nat := 0xffff0000ffff0000
def KJ : Nat := 0xffff0000ffffff00
def KK : Nat := 0xffff0a0affff0a0a
def KL : Nat := 0xffff2222ffff2222
def KM : Nat := 0xffff3030ffff3030
def KN : Nat := 0xffff5050ffff5050
def KO : Nat := 0xffff5500ffff5500
def KP : Nat := 0xffffa0a0ffffa0a0
def KQ : Nat := 0xffffaa00ffffaa00
def KR : Nat := 0xffffaaaaffffaaaa
def KS : Nat := 0xffffcccc00000000
def KT : Nat := 0xffffccccaaaa8888
def KU : Nat := 0xffffccccf0f0c0c0
def KV : Nat := 0xffffccccfcfccccc
def KW : Nat := 0xffffccccffffcccc
def KX : Nat := 0xffffcfcfaaaa8a8a
def KY : Nat := 0xffffeeeeffffeeee
def KZ : Nat := 0xfffff000fffff000
def LA : Nat := 0xfffff0f0fffff0f0
def LB : Nat := 0xfffffcfcfffffcfc
def LC : Nat := 0xffffff00ffffff00
def LD : Nat := 0xffffffccffffffcc
def LE : Nat := 0xfffffff0fffffff0
def LF : Nat := 0xffffffff00000000
def LG : Nat := 0xffffffff00002222
def LH : Nat := 0xffffffff00003030
def LI : Nat := 0xffffffff0000aaaa
def LJ : Nat := 0xffffffff0000ff00
def LK : Nat := 0xffffffff0a0a0a0a
def LL : Nat := 0xffffffff20f020f0
def LM : Nat := 0xffffffff22222222
def LN : Nat := 0xffffffffa0a0a0a0
def LO : Nat := 0xffffffffaa00aa00
def LP : Nat := 0xffffffffaaaa8888
def LQ : Nat := 0xffffffffaaaaaaaa
def LR : Nat := 0xffffffffcccccccc
def LS : Nat := 0xfffffffff0f0f0f0
def LT : Nat := 0xfffffffffcfcfcfc
def LU : Nat := 0xffffffffffff0000
def LV : Nat := 0xffffffffffffcccc
def LW : Nat := 0xfffffffffffff0f0
def n0_T : Nat := 0x88fa88fa88fa88fa
def n0_R : List Nat := [0,1,2,3]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n0_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 2) rfl rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,16]
def n1_QM : List Nat := [1,4,32,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[FG,FQ],[HA,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 2 = n1_d1.length := by decide +kernel
def n1_d2 := [[FG,HI,HP],[CR,FG,HP],[FG,FW,HP],[CB,FG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 2) (nx := n1_x1) (hintWords 2 512 [2]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 4 = n1_d2.length := by decide +kernel
def n1_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 4) (nx := n1_x2) (hintWords 4 256 [0xe4]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x1aa01aa01aa01aa
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n2_B n1_B n1_L (by decide +kernel)
def n2_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,32,0x80,0x100]
def n2_QM : List Nat := [1,4,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0,1,2,3,4]
def n2_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4600000440]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0x2e2e2e2e2e2e2e2e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,32]
def n3_QM : List Nat := [1,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d2 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 1 = n3_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 :=
  lowSearch n3_B n3_l2 (by decide +kernel)
def n4_T : Nat := 0x2e002e002e002e
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32]
def n4_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x1e1e1e1e1e1e1e1e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,16]
def n5_QM : List Nat := [1,32,64,0x80]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d1 := [[HI,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1 : LevelN true n5_T 1 n5_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2 := [[FG,HI,HP],[HI,HP],[BV,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2 : LevelN true n5_T 2 n5_d2 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 512 [0]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 3 = n5_d2.length := by decide +kernel
def n5_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3 : LevelN true n5_T 3 n5_d3 :=
  levelStep_fast (nl := 3) (nx := n5_x2) (hintWords 8 170 [0x5458]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)
def n6_T : Nat := 0x256025602560256
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n6_B n1_B n1_L (by decide +kernel)
def n6_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,16,64,0x200]
def n6_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2]
def n6_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0x606060606060606
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4]
def n7_QM : List Nat := [1,8,16,32,64,0x80]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 63 2 6 64 65 0xfff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d1 := [[IQ,IW],[BA,BF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1 : LevelN true n7_T 1 n7_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 2 = n7_d1.length := by decide +kernel
def n7_d2 := [[FG,HP,IW],[BA,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2 : LevelN true n7_T 2 n7_d2 :=
  levelStep_fast (nl := 2) (nx := n7_x1) (hintWords 2 512 [2]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 2 = n7_d2.length := by decide +kernel
def n7_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 2) (nx := n7_x2) (hintWords 4 256 [0xc6]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x1a001a001a001a
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n8_B n7_B n7_L (by decide +kernel)
def n8_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,16]
def n8_QM : List Nat := [1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,1,2,3,4]
def n8_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23000440]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)
def n9_T : Nat := 0x35a035a035a035a
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n9_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n9_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s3 : SliceProp true n9_R n9_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
def n9_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
  · exact n9_s3
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(1,[]),(2,[(1,1,2)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,16,64,0x100,0x200]
def n9_QM : List Nat := [1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [3,4,5,2,0,7,6,1,8]
def n9_d3 := [[GG,HP,JV,KC],[BI,GG,HP,JV],[FO,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x16e]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 3 = n9_d3.length := by decide +kernel
def n9_d4 := [[GG,HP,JL,JV],[FG,GG,HP,JL,KC],[BI,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4 : LevelN true n9_T 4 n9_d4 :=
  levelStep_fast (nl := 3) (nx := n9_x3) (hintWords 16 128 [0xa374b378941a9050055050]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 3 = n9_d4.length := by decide +kernel
def n9_d5 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5 : LevelN true n9_T 5 n9_d5 :=
  levelStep_fast (nl := 3) (nx := n9_x4) (hintWords 16 128 [0xb2a233337327333244494424423333]) n9_cfg n9_l4 n9_len4 rfl (by decide +kernel)
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 :=
  lowSearch n9_B n9_l5 (by decide +kernel)
def n10_T : Nat := 0x6e6e6e6e6e6e6e6e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32,64]
def n10_QM : List Nat := [1,16,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 7 5 3 8 0x1249 0x7fff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d1 := [[EI,GG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1 : LevelN true n10_T 1 n10_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2 := [[DW,FG,GG],[BA,FG,GG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 512 [1]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 256 [0xe4]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0x1afa1afa1afa1afa
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n11_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n11_B n3_B n3_L (by decide +kernel)
def n11_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n11_s0
  · exact n11_s1
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n11_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0,1,2,3]
def n11_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0x2828282828282828
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,32]
def n12_QM : List Nat := [1,2,4,16,64,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 63 2 6 64 65 0xfff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[DP,DW],[BA,BV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 2 = n12_d1.length := by decide +kernel
def n12_d2 := [[DP,FG,HP],[BA,FG,GG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 2) (nx := n12_x1) (hintWords 2 512 [2]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 2) (nx := n12_x2) (hintWords 4 256 [0x6c]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x2c2c2c2c2c2c2c2c
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,32]
def n13_QM : List Nat := [1,2,16,64,0x80]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 31 3 5 32 0x421 0x7fff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[GG,GY],[GT,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 2 = n13_d1.length := by decide +kernel
def n13_d2 := [[GG,HI,HP],[BV,GG,HP],[DW,GG,HP],[CU,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 2) (nx := n13_x1) (hintWords 2 512 [2]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 4 = n13_d2.length := by decide +kernel
def n13_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 4) (nx := n13_x2) (hintWords 4 256 [0xe4]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x1ac01ac01ac01ac0
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n14_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s3 : SliceProp true n14_R n14_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n14_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s4 : SliceProp true n14_R n14_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n14_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s5 : SliceProp true n14_R n14_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n14_B n1_B n1_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,3,2],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
  · exact n14_s3
  · exact n14_s4
  · exact n14_s5
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,1,2)]),(4,[(3,1,2)]),(4,[]),(1,[]),(5,[]),(0,[]),(3,[]),(3,[(0,0,2)]),(2,[(0,0,1)]),(0,[(0,0,1)]),(4,[(0,1,2),(1,0,3)]),(5,[(0,1,2),(1,0,3)]),(1,[(0,0,2)]),(5,[(0,1,2)]),(0,[(0,0,2),(0,0,1)]),(2,[(0,0,2),(0,0,1)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(0,[(0,0,2)]),(2,[(0,0,1),(0,0,2)]),(5,[(3,1,2)]),(3,[(3,0,2)]),(2,[]),(2,[(0,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[0,2]],[6,7,9,11,12],[0,1,2,3,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [64,0x80,0x200,0x800,0x1000]
def n14_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 24 24 2047 5 11 2048 0x100200400801 0x7fffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [2,0,4,5,6,3,7,17,20,1,18,22,10,14,9,8,16,21,11,15,12,13,19,23]
def n14_d2 := [[GZ,HJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
def n14_d3 := [[GZ,HP,JL],[EK,FW,HJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 1) (nx := n14_x2) (hintWords 32 102 [0x1cec3dca5616a]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 2 = n14_d3.length := by decide +kernel
def n14_d4 := [[EK,FW,HP,JL],[CB,EK,HP,JL],[EK,GG,HJ,HP],[CB,CX,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 2) (nx := n14_x3) (hintWords 32 102 [0x2310d681a80800641390060948000c4073c000cb400385894e109]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5 := [[EK,GG,HP,JL],[CB,FG,HP,JL],[FG,GG,HJ,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5 : LevelN true n14_T 5 n14_d5 :=
  levelStep_fast (nl := 4) (nx := n14_x4) (hintWords 32 102 [0x110421084410bc2b9ac6b109a248651944210b71a53301084235286118468c4c02101a21084264e006104190a0014a5394e5]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 3 = n14_d5.length := by decide +kernel
def n14_d6 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l6 : LevelN true n14_T 6 n14_d6 :=
  levelStep_fast (nl := 3) (nx := n14_x5) (hintWords 32 102 [0x1105a31096c9842ddb83213051884519865]) n14_cfg n14_l5 n14_len5 rfl (by decide +kernel)
def n14_x6 := toC16 n14_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len6 : 1 = n14_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 7 :=
  lowSearch n14_B n14_l6 (by decide +kernel)
def n15_T : Nat := 0x9898989898989898
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,16,0x80]
def n15_QM : List Nat := [1,2,4,32,64]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 31 3 5 32 0x421 0x7fff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := []
def n15_d1 := [[CE,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1 : LevelN true n15_T 1 n15_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2 := [[FG,GG,IQ],[CB,FG,GG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 512 [0]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 256 [0x6c]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)
def n16_T : Nat := 0xaa20aa20aa20aa2
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,32,0x80,0x200,0x800]
def n16_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3,4]
def n16_d4 := [[FG,GG,HP,JL]]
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
def n17_T : Nat := 0xacacacacacacacac
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,32,0x80]
def n17_QM : List Nat := [1,2,16,64]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d2 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 1) rfl rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 1 = n17_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 3 :=
  lowSearch n17_B n17_l2 (by decide +kernel)
def n18_T : Nat := 0x98b898b898b898b8
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n18_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n18_B n15_B n15_L (by decide +kernel)
def n18_Z : List SliceD := [(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n18_s0
  · exact n18_s1
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x8000]
def n18_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,1,2,3]
def n18_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x41e4]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0x1bb01bb01bb01bb0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n19_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n19_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n19_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s3 : SliceProp true n19_R n19_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n19_B n17_B n17_L (by decide +kernel)
def n19_Z : List SliceD := [(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,3,[2,1,0],true)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
  · exact n19_s3
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[2]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [16,32,0x80,0x100,0x200,0x800,0x1000]
def n19_QM : List Nat := [1,2,4,8,64,0x400,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,3,4,1,5,2,6]
def n19_d3 := [[EG,FG,GG,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
def n19_d4 := [[DW,FG,GG,HP,JL],[CU,FG,GG,HP,JL],[FG,GG,HJ,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 1) (nx := n19_x3) (hintWords 16 128 [0x3684201]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 3 = n19_d4.length := by decide +kernel
def n19_d5 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5 : LevelN true n19_T 5 n19_d5 :=
  levelStep_fast (nl := 3) (nx := n19_x4) (hintWords 16 128 [0x343904400330b44a8337000100]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_x5 := toC16 n19_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len5 : 1 = n19_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 :=
  lowSearch n19_B n19_l5 (by decide +kernel)
def n20_T : Nat := 0xaf20af20af20af2
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n20_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n20_B n3_B n3_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n20_s0
  · exact n20_s1
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(1,1,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,4,5,6,7,9,11],[0,2,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,16,32,64,0x80,0x200,0x800]
def n20_QM : List Nat := [1,4,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,1,2,3]
def n20_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3254]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)
def n21_T : Nat := 0xaad8aad8aad8aad8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n21_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n21_B n17_B n17_L (by decide +kernel)
def n21_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xff,3,[1,2,0],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n21_s0
  · exact n21_s1
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(1,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,4,32,0x100,0x400,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [3,0,1,2]
def n21_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)
def n22_T : Nat := 0xaaecaaecaaecaaec
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := []
def n22_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)
def n23_T : Nat := 0x28a028a028a028a
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,0x80,0x200]
def n23_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := []
def n23_d3 := [[FG,GG,HP,JL]]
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
def n24_T : Nat := 0xaac4aac4aac4aac4
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n24_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n24_B n17_B n17_L (by decide +kernel)
def n24_Z : List SliceD := [(0xf0f,4,[0,3,1],false),(0xf0f0,3,[0,1,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n24_s0
  · exact n24_s1
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,6,7,9,11,13,15],[0,1,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,64,0x80,0x200,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,8,16,32,0x100,0x400,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2,3]
def n24_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x1e44]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0x2c802c802c802c8
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n25_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n25_B n12_B n12_L (by decide +kernel)
def n25_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n25_s0
  · exact n25_s1
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,64,0x80,0x200]
def n25_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,1]
def n25_d3 := [[BX,GG,HP,JL],[FG,GG,IT,JL],[EN,GG,HP,JL],[BK,FG,GG,JL],[AH,CF,FG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3 : LevelN true n25_T 3 n25_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 5 = n25_d3.length := by decide +kernel
def n25_d4 := [[FG,GB,GG,HP,JL],[FG,GG,HP,JL,JW],[AH,FG,GG,HP,JL],[CF,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 5) (nx := n25_x3) (hintWords 8 170 [0x36a442d0]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 4 = n25_d4.length := by decide +kernel
def n25_d5 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5 : LevelN true n25_T 5 n25_d5 :=
  levelStep_fast (nl := 4) (nx := n25_x4) (hintWords 8 170 [0x926c689240001000000]) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)
def n26_T : Nat := 0x8fa08fa08fa08fa
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,16,32,64,0x80,0x800]
def n26_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := []
def n26_d3 := [[FG,GG,HP,JL]]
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
def n27_T : Nat := 0x2eee0e002eee0e
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,4,[1,3,2,4],false) :=
  mkSlice (w := 0) n27_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaaaaaa,5,[4,2,1,3],true) :=
  mkSlice (w := 1) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n27_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0x44444444,3,[4,2,3],true) :=
  mkSlice (w := 2) n27_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0xf0f0f0f0,6,[0,3,1,4],false) :=
  mkSlice (w := 4) n27_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s5 : SliceProp true n27_R n27_T (0xff00ff,4,[0,4,1,2],false) :=
  mkSlice (w := 0) n27_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s6 : SliceProp true n27_R n27_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n27_B n4_B n4_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,5,[4,2,1,3],true),(0x33333333,5,[0,2,3,4],false),(0x44444444,3,[4,2,3],true),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,4,[0,4,1,2],false),(0xffff0000,4,[0,1,2,3],false)]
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
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[]),(6,[]),(5,[]),(4,[]),(4,[(3,1,3)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,2,3,9,10,11,13,14,15,17,18,19,21],[0,4,5,6,7,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n27_QM : List Nat := [1,16,32,64,0x80,0x100,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 8 8 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [1,0,4,2,3,6,5,7]
def n27_d6 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6 : LevelN true n27_T 6 n27_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xf25d26bb6d448c30c30d1851451443281]) n27_cfg (LevelN_nil true n27_T 5) rfl rfl (by decide +kernel)
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 1 = n27_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 7 :=
  lowSearch n27_B n27_l6 (by decide +kernel)
def n28_T : Nat := 0x3a803a803a803a8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n5_B n5_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,32,0x80,0x100,0x200]
def n28_QM : List Nat := [1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,3]
def n28_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3805]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)
def n29_T : Nat := 0xeee2eee2eee2eee2
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n29_B n17_B n17_L (by decide +kernel)
def n29_Z : List SliceD := [(0xf0f,3,[3,0,1],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n29_QM : List Nat := [1,4,8,16,0x100,0x1000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0]
def n29_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)
def n30_T : Nat := 0xa9a8a9a8a9a8a9a8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n30_B n15_B n15_L (by decide +kernel)
def n30_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[3,5,7,8,11,13,15],[0,1,2,4,6,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,32,0x80,0x100,0x800,0x2000,0x8000]
def n30_QM : List Nat := [1,2,4,16,64,0x200,0x400,0x1000,0x4000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,1,2,3,4]
def n30_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)
def n31_T : Nat := 0x1efe1efe1efe1efe
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n31_B n10_B n10_L (by decide +kernel)
def n31_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n31_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,1,2]
def n31_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)
def n32_T : Nat := 0x2fe02fe02fe02fe
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n32_B n3_B n3_L (by decide +kernel)
def n32_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n32_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0]
def n32_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)
def n33_T : Nat := 0x256fefe0256fefe
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n33_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0x33333333,5,[0,3,2,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[(3,0,1)]),(0,[]),(0,[(0,1,3)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,20,22,25],[0,8,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n33_QM : List Nat := [1,0x100,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [2,0,1,3]
def n33_d5 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5 : LevelN true n33_T 5 n33_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xeaa4]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)
def n34_T : Nat := 0x28002800280028
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n7_B n7_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,5],[0,1,2,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,32]
def n34_QM : List Nat := [1,2,4,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 16383 2 14 16384 0x4001 0xfffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,1,2,3,4]
def n34_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x2fc02fc02fc02fc
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n5_B n5_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n35_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [1,0,2,3]
def n35_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)
def n36_T : Nat := 0xac00ac00ac00ac0
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n36_B n13_B n13_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [64,0x80,0x200,0x800]
def n36_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,1,2,3,4]
def n36_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)
def n37_T : Nat := 0x78a078a078a078a
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n37_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n37_B n10_B n10_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(2,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,0x80,0x100,0x200,0x400]
def n37_QM : List Nat := [1,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [3,0,1,2]
def n37_d3 := [[DP,FG,IK,JL],[AF,DP,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 2 = n37_d3.length := by decide +kernel
def n37_d4 := [[DP,FG,HP,JL],[EK,FG,GG,HP,JL],[AF,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 2) (nx := n37_x3) (hintWords 8 170 [0x5a10501]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 3 = n37_d4.length := by decide +kernel
def n37_d5 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5 : LevelN true n37_T 5 n37_d5 :=
  levelStep_fast (nl := 3) (nx := n37_x4) (hintWords 8 170 [0x1b6c925b6c61430c1221]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)
def n38_T : Nat := 0xeacaeacaeacaeaca
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n38_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)
def n39_T : Nat := 0x285f7c00285f7c
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaaaaaa,6,[1,4,2,3],false) :=
  mkSlice (w := 1) n39_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0x33333333,6,[2,0,4,3],false) :=
  mkSlice (w := 0) n39_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xff00ff,6,[0,4,1,2],false) :=
  mkSlice (w := 0) n39_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xffff,5,[1,3,2,0],false) :=
  mkSlice (w := 0) n39_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n39_B n34_B n34_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaaaaaa,6,[1,4,2,3],false),(0x33333333,6,[2,0,4,3],false),(0xff00ff,6,[0,4,1,2],false),(0xffff,5,[1,3,2,0],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(4,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[2,3,4,5,6,8,9,10,11,12,14,19,21],[0,1,7,13,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x4000,0x80000,0x200000]
def n39_QM : List Nat := [1,2,0x80,0x2000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,3,1,2,4]
def n39_d7 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7 : LevelN true n39_T 7 n39_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xb64c85b6c80400c00003216db492000]) n39_cfg (LevelN_nil true n39_T 6) rfl rfl (by decide +kernel)
def n39_x7 := toC16 n39_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len7 : 1 = n39_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 8 :=
  lowSearch n39_B n39_l7 (by decide +kernel)
def n40_T : Nat := 0xafff2000afff2
def n40_R : List Nat := [0,1,2,3,4]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaaaaaa,5,[4,2,3,1],true) :=
  mkSlice (w := 1) n40_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n40_B n32_B n32_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaaaaaa,5,[4,2,3,1],true),(0x33333333,4,[0,2,3,4],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(1,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,4,5,6,7,8,9,10,11,12,13,14,15,17,19],[0,2,3,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000]
def n40_QM : List Nat := [1,4,8,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [1,0,5,2,3,4,6,7]
def n40_d5 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x7d6d103089248]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)
def n41_T : Nat := 0x3e3e3e3e3e3e3e3e
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16,32]
def n41_QM : List Nat := [1,64,0x80]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 7 5 3 8 0x1249 0x7fff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := []
def n41_d1 := [[GG,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1 : LevelN true n41_T 1 n41_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2 := [[GG,HI,HP],[BA,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2 : LevelN true n41_T 2 n41_d2 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 512 [1]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 2 = n41_d2.length := by decide +kernel
def n41_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 4 256 [0x6c]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)
def n42_T : Nat := 0x3e003e003e003e
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n7_B n7_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,16,32]
def n42_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,1,2,3,4]
def n42_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)
def n43_T : Nat := 0x38a038a038a038a
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n43_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n43_B n3_B n3_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,0x80,0x100,0x200]
def n43_QM : List Nat := [1,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1]
def n43_d3 := [[AF,GG,HP,JL],[FG,GG,IW,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 2 = n43_d3.length := by decide +kernel
def n43_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 2) (nx := n43_x3) (hintWords 4 256 [0x78]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)
def n44_T : Nat := 0x3ee03ee03ee03ee
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n44_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
def n44_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n44_s0
  · exact n44_s1
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n44_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,3,1,2]
def n44_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xf090]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)
def n45_T : Nat := 0x388fa000388fa
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x55555555,5,[2,1,4,3],false) :=
  mkSlice (w := 0) n45_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n45_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n45_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xff00ff,5,[0,2,1,4],false) :=
  mkSlice (w := 0) n45_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n45_B n0_B n0_L (by decide +kernel)
def n45_Z : List SliceD := [(0x55555555,5,[2,1,4,3],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0x33333333,5,[0,2,4,3],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,5,[0,2,1,4],false),(0xffff,4,[0,1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
  · exact n45_s5
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[]),(2,[(1,0,2)]),(1,[]),(4,[(1,0,3)]),(2,[]),(4,[]),(3,[]),(2,[(1,0,1)]),(4,[(1,0,1)]),(0,[(1,0,1)]),(2,[(1,0,3)]),(0,[(1,1,3)]),(0,[(3,1,2)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(0,[(2,0,3),(2,2,3)]),(0,[(2,2,3)]),(3,[(1,0,3)]),(0,[(0,1,2)]),(0,[(1,0,3),(1,2,3)]),(0,[(1,2,3)]),(2,[(2,0,2)]),(3,[(2,0,3)]),(4,[(2,0,3)]),(0,[(1,2,3),(1,0,3)]),(4,[(2,0,3),(1,1,4)]),(4,[(1,1,2)]),(3,[(1,1,2)]),(0,[(2,0,3),(1,1,3)]),(2,[(1,2,3)]),(4,[(3,2,3)]),(3,[(3,1,2)]),(2,[(1,1,3),(1,2,3)]),(2,[(2,2,3)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,3,4,5,6,7,11,15,16,17],[0,2,8,9,10,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000,0x10000,0x20000]
def n45_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 37 37 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,3,8,5,9,7,1,2,6,4,26,16,17,20,23,25,15,33,19,30,24,32,22,21,28,35,12,14,18,27,10]
def n45_d2 := [[AP,GM,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2 : LevelN true n45_T 2 n45_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n45_cfg (LevelN_nil true n45_T 1) rfl rfl (by decide +kernel)
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 1 = n45_d2.length := by decide +kernel
def n45_d3 := [[GM,JL,KI,KR],[AJ,AP,GE,KI],[AK,GG,JW,KI],[R,GF,KC,LC],[R,CM,KC,LC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 1) (nx := n45_x2) (hintWords 64 85 [0x965]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 5 = n45_d3.length := by decide +kernel
def n45_d4 := [[AM,FG,GG,KC,KI],[U,BL,FG,GG,JL],[FG,GG,HV,JL,KI],[CK,FG,JL,KC,KI],[AJ,CK,FG,JL,KI],[AJ,AP,FG,GG,KI],[V,GG,HP,JL,KR],[AJ,GG,JW,KI,KR],[GE,JL,KC,KI,KR],[AJ,GE,JL,KI,KR],[BM,GE,HP,JL,KI],[AP,GE,HP,JL,KI],[CK,JL,KC,KI,KR],[AJ,CK,JL,KI,KR],[GG,KC,KI,KR,LC],[AJ,AP,GG,KI,KR],[CM,HP,JL,KI,KR],[R,AJ,GG,JW,KI],[R,GG,HP,JW,LC],[R,GG,HP,KC,LC],[R,GG,KC,KI,LC],[R,GG,KC,LC],[AK,GG,JL,KI],[R,CM,HP,JL,KI],[R,GF,HP,JL,LC],[R,CM,HP,JL,LC],[FG,GG,JS,KC,KI],[AN,FG,GG,KC,KI],[AJ,FG,JW,KI,KW],[FU,GG,JL,KC,KI],[AJ,FU,GG,JL,KI],[FG,GG,JQ,KC,KI],[AR,FG,GG,KC,KI],[FP,GG,JL,KC,KI],[FG,GG,JO,KC,KI],[CN,FG,HP,JL,KI],[FG,GW,JL,KC,KI],[FT,GG,JL,KC,KI],[FG,GF,KC,KI,LC],[CM,FG,KC,KI,LC],[FG,GG,JZ,KC,LC],[AA,FG,GG,KC,LC],[GG,JL,KC,KE,KI],[FG,JL,KC,KG,KI],[CN,FG,JL,KC,KI],[FI,GG,JL,KC,KI],[CG,FG,HP,JL,KI],[CM,FV,HP,JL,KI],[CM,DQ,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 5) (nx := n45_x3) (hintWords 64 85 [0x235a9a29a1c71c9e9a1b6e75529969a6952]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 49 = n45_d4.length := by decide +kernel
def n45_d5_0 := [[GG,HP,JL,KI,KR],[BH,FG,GG,HP,JL,KI],[AI,FG,GG,HP,JL,KI],[S,FG,GG,HP,JL,KI],[FG,GG,HI,JL,KC,KI],[AJ,FG,GG,HI,JL,KI],[FG,GG,IQ,IW,JL,KI],[CE,FG,GG,HP,JL,KI],[FG,GG,IQ,JL,KC,KI],[BL,FG,GG,IQ,JL,KI],[AM,FG,GG,HP,JL,KI],[U,FG,GG,HP,JL,KI],[FG,GG,HP,JV,JW,KI],[CH,FG,GG,HP,JL,KI],[BJ,FG,GG,HP,JL,KI],[Y,FG,GG,HP,JL,KI],[CK,FG,GG,HP,JL,KI],[CK,FG,HP,JL,KI],[FG,GG,JL,KC,KI,KR],[AJ,FG,GG,JL,KI,KR],[BM,FG,GG,HP,JL,KI],[AP,FG,GG,HP,JL,KI],[GG,HP,IW,JL,KI,KR],[GG,HP,JL,JW,KI,KR],[GG,HP,JL,KI,KR,KW],[GE,HP,JL,KI,KR],[CK,GG,HP,JL,KI,KR],[CK,HP,JL,KI,KR],[GG,HP,JL,KC,KI,KR],[GG,JL,KC,KI,KR],[AJ,GG,JL,KI,KR],[GG,HP,JL,KI,KR,LA],[BM,GG,HP,JL,KI,KR],[GG,HP,JL,KI,KR,LC],[AP,GG,HP,JL,KI,KR],[R,GG,HP,IW,JL,KI],[R,GG,HP,JL,JW,KI],[R,GG,HP,JL,KI,KW],[R,GG,HP,JL,KC,KI],[R,GG,JL,KC,KI],[R,AJ,GG,JL,KI],[R,GG,HP,JL,KI,LA],[R,GG,HP,JL,KI,LC],[R,GG,HP,JL,LC],[R,AO,GG,HP,JL],[FG,GG,GX,HP,JL,KI],[FG,GG,HP,IG,JL,KI],[FG,GG,HP,JL,JS,KI],[DD,FG,GG,JL,KC,KI],[AJ,DD,FG,GG,JL,KI],[FG,HP,IW,JL,KI,KW],[FG,GG,IW,JL,KC,KI],[FG,GG,IW,JL,KI,LA],[FG,GG,HP,JL,KH,KI],[AN,FG,GG,HP,JL,KI],[FG,GG,HP,JL,KI,LB],[V,FG,GG,HP,JL,KI],[FG,HP,JL,JW,KI,KW],[AJ,FG,GG,JW,KI],[BK,FG,GG,HP,JL,KI],[FG,GG,HP,JW,KI,LC],[FG,GG,HP,JL,KI,LD],[Z,FG,GG,HP,JL,KI],[FG,GG,JL,KC,KI,KW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 49) (nx := n45_x4) (hintWords 128 73 [0xf1ec98840810a9560157855cb4284081020458ac02a260002a10a488250400a9503c28f0a3c005129c00d0639305060128216981834a2818c0a001800c18284,0x1a6e5cb972e5cb8072f0c1a3469b013264c86040813b3208d1a74e4d19041808102e0cb76c4da302ecda845e081340cc97065850a062850a0102199940cc5694,0x210081b8723044116cb0f9f227889e3c78041570011d3c0000780003087e19f9a345c01326009800068d3a34e1f3d]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5_1 := [[AJ,FG,GG,JL,KI,KW],[BN,FG,GG,HP,JL,KI],[AQ,FG,GG,HP,JL,KI],[FU,GG,HP,JL,KI],[FG,GG,HP,IB,JL,KI],[FG,GG,HP,JL,JQ,KI],[CJ,FG,GG,JL,KC,KI],[AJ,CJ,FG,GG,JL,KI],[CI,FG,GG,HP,JL,KI],[FG,GG,JL,KC,KI,LA],[BL,FG,GG,JL,KC,KI],[FG,GG,HP,KC,KI,LC],[FG,GG,HP,JL,KI,LE],[AA,FG,GG,HP,JL,KI],[FG,GG,JL,KC,KF,KI],[DC,FG,GG,JL,KC,KI],[FG,GG,JL,KC,KH,KI],[CI,FG,GG,JL,KC,KI],[FG,GG,KC,KI,LC],[FG,GG,JL,JZ,KC,KI],[FG,GG,JL,KC,KI,LE],[AA,FG,GG,JL,KC,KI],[AE,FG,GG,JL,KC,KI],[CL,FG,GG,HP,JL,KI],[AR,FG,GG,HP,JL,KI],[FP,GG,HP,JL,KI],[FG,GG,GS,HP,JL,KI],[FG,GG,HP,JL,JO,KI],[FG,GF,HP,JL,KI,LC],[CM,FG,GG,HP,JL,KI],[CM,FG,HP,JL,KI,LC],[CM,FG,HP,JL,KI],[BO,FG,GG,HP,JL,KI],[FM,GG,HP,JL,KI],[FG,GG,GO,HP,JL,KI],[FG,GG,HP,HX,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_1 : LevelN true n45_T 5 n45_d5_1 :=
  levelStep_fast (nl := 49) (nx := n45_x4) (hintWords 128 73 [0x58e0694e12222d1213440921400cf10204899d3664b468dd392cccb22032a01e2125288901c009702044703180454440185420a1888806144430e10000147c1,0x60c0098000142a142f1aa04356a4c7c1d02006165a17a0a3d30e5230000142c5040c283]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5 : List (List Nat) := (n45_d5_0 ++ n45_d5_1)
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := (LevelN_append n45_l5_0 n45_l5_1)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 100 = n45_d5.length := by decide +kernel
def n45_d6 := [[FG,GG,HI,HP,JL,KI],[FG,GG,HP,IQ,JL,KI],[FG,GG,HP,JL,JV,KI],[FG,GG,HP,JL,KI,KR],[GG,HP,JL,KI,KR],[R,GG,HP,JL,KI],[DD,FG,GG,HP,JL,KI],[FG,GG,HP,IW,JL,KI],[FG,GG,HP,JL,JW,KI],[FG,GG,HP,JL,KI,KW],[CJ,FG,GG,HP,JL,KI],[FG,GG,HP,JL,KC,KI],[FG,GG,JL,KC,KI],[AJ,FG,GG,JL,KI],[FG,GG,HP,JL,KI,LA],[BL,FG,GG,HP,JL,KI],[FG,GG,HP,JL,KI,LC],[AO,FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6 : LevelN true n45_T 6 n45_d6 :=
  levelStep_fast (nl := 100) (nx := n45_x5) (hintZip n45_h 619 (hintWords 32 102 [0x10840140461184614846107c60087e319042f946517c2310441087e107c6017c62f909f087e51949f08fe118461087c1ffc1f1805f1887f1902108ca128421,0x3e057dfffa814f8154fd1f4fd3e108421084210842108421087e81a008f83e31b40df811f6ffe8ffd23fa409f8109fa5a9fa421f8862f8c64fffe3f946519400,0x3ff07fe017ca5f93e4f8a62117e2288a52ffe308c22fef60ffc02ffc44f93e5297ff290a4294bff8c23093fad7fe0080000081f0101f0141f07c20f815ff800f,0x4659be607fe017c82f93e41084411042f97e522febffc6118486f9bff014008940084000103e0203e028021003e3000a5f8be2f93e4ffc00014052fcbf18461,0x40109ff97e527c61187ff10842fb3ec1099f133ff3ffe711c4761fe7210841104461084610e4210fffffe210be211042fafebfafeb12c4bffcdff9be6f9846,0x1f0480000040203e0283e008400f8c001080000802f93e410be2fffff2fcbf2d6a2f8c230ffeefb8040009f0009f00040f8080283e008400f8c00213e2f8800,0x400085f]) (hintWords 256 64 [0x5d5c5b5a5958571d483b2b56555453522551504f4e4d4c4b4a49482547464544434241403f3e3d3c3b3a3938373635343332310d302f2e2d2c2b0b2a29282726,0x5c594e446c655f564d43382a7b7a7978776b647675554c42377473297271706f6e6d5a584b412d6c6b6a69686762665c65645e574a3d636261605a5f5e493c31,0x245188878685717770848382628161504f466f2e807f7e7d716e7c])) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 18 = n45_d6.length := by decide +kernel
def n45_d7 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l7 : LevelN true n45_T 7 n45_d7 :=
  levelStep_fast (nl := 18) (nx := n45_x6) (hintWords 64 85 [0xd88d48d09cc9232271c08bc7b87207b47247b07aea0e9a032039c32439831c3943]) n45_cfg n45_l6 n45_len6 rfl (by decide +kernel)
def n45_x7 := toC16 n45_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len7 : 1 = n45_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 8 :=
  lowSearch n45_B n45_l7 (by decide +kernel)
def n46_T : Nat := 0xfbbb0000fbbb0
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x55555555,5,[4,2,3,1],false) :=
  mkSlice (w := 0) n46_B n6_B n6_L (by decide +kernel)
def n46_Z : List SliceD := [(0x55555555,5,[4,2,3,1],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[4,5,7,8,9,11,12,13,15,16,17,18,19],[0,1,2,3,6,10,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [16,32,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n46_QM : List Nat := [1,2,4,8,64,0x400,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [0,1,2,3,4,5]
def n46_d5 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5 : LevelN true n46_T 5 n46_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2c24b400000]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)
def n47_T : Nat := 0x2ee02ee02ee02ee
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n47_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := []
def n47_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3 : LevelN true n47_T 3 n47_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)
def n48_T : Nat := 0x6fe06fe06fe06fe
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n48_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n48_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n48_B n7_B n7_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400]
def n48_QM : List Nat := [1,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0,1,2,3]
def n48_d4 := [[FG,GG,HI,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
def n48_d5 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5 : LevelN true n48_T 5 n48_d5 :=
  levelStep_fast (nl := 1) (nx := n48_x4) (hintWords 8 170 [0x69a010099640201461]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)
def n49_T : Nat := 0x1afffa001afffa
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,0,8),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x55555555,4,[2,3,1,4],false) :=
  mkSlice (w := 0) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n49_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n49_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n49_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n49_B n8_B n8_L (by decide +kernel)
def n49_Z : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0x3030303,3,[0,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
  · exact n49_s5
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(3,[]),(2,[]),(1,[]),(1,[(1,0,1)]),(5,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20],[0,2,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000]
def n49_QM : List Nat := [1,4,0x10000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 7 7 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [1,2,0,3,6,4,5]
def n49_d6 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6 : LevelN true n49_T 6 n49_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x249cb22512b34f26516a34e2c30241210a22118]) n49_cfg (LevelN_nil true n49_T 5) rfl rfl (by decide +kernel)
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)
def n50_T : Nat := 0x8333a0008333a
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xaaaaaaaa,4,[4,1,2,3],true) :=
  mkSlice (w := 1) n50_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n50_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xffff,4,[0,2,3,1],false) :=
  mkSlice (w := 0) n50_B n32_B n32_L (by decide +kernel)
def n50_Z : List SliceD := [(0xaaaaaaaa,4,[4,1,2,3],true),(0xf0f0f0f,5,[0,1,4,3],false),(0xffff,4,[0,2,3,1],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,3)]),(1,[(1,1,2)]),(2,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,3,4,5,8,9,12,13,19],[0,2,6,7,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,16,32,0x100,0x200,0x1000,0x2000,0x80000]
def n50_QM : List Nat := [1,4,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 5 5 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [1,0,2,3,4]
def n50_d5 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5 : LevelN true n50_T 5 n50_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x49263408]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)
def n51_T : Nat := 0x2ca02ca02ca02ca
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n51_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n51_B n17_B n17_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xff,3,[1,0,2],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n51_s0
  · exact n51_s1
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,8,64,0x80,0x200]
def n51_QM : List Nat := [1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [0,1]
def n51_d3 := [[BA,GG,HP,JL],[AH,FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3 : LevelN true n51_T 3 n51_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 2 = n51_d3.length := by decide +kernel
def n51_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4 : LevelN true n51_T 4 n51_d4 :=
  levelStep_fast (nl := 2) (nx := n51_x3) (hintWords 4 256 [0xd8]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)
def n52_T : Nat := 0xa8eca8eca8eca8ec
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
def n52_Z : List SliceD := []
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by simp [n52_Z]
def n52_C : List (Nat × List (Nat × Nat × Nat)) := []
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n52_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := []
def n52_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3 : LevelN true n52_T 3 n52_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 1 = n52_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 4 :=
  lowSearch n52_B n52_l3 (by decide +kernel)
def n53_T : Nat := 0x6e006e006e006e
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n53_B n10_B n10_L (by decide +kernel)
def n53_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,8,32,64]
def n53_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [2,0,1,3,4]
def n53_d4 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4 : LevelN true n53_T 4 n53_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x124a3488]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)
def n54_T : Nat := 0xaca0aca0aca0aca
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n54_B n3_B n3_L (by decide +kernel)
def n54_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n54_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := [0]
def n54_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3 : LevelN true n54_T 3 n54_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 1 = n54_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 4 :=
  lowSearch n54_B n54_l3 (by decide +kernel)
def n55_T : Nat := 0xaafcaafcaafcaafc
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n55_B n17_B n17_L (by decide +kernel)
def n55_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n55_s0
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n55_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := [0]
def n55_d3 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3 : LevelN true n55_T 3 n55_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 1 = n55_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 4 :=
  lowSearch n55_B n55_l3 (by decide +kernel)
def n56_T : Nat := 0x1accfa001accfa
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n56_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n56_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n56_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n56_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n56_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0xf0f0f0f0,4,[4,3,0,1],true) :=
  mkSlice (w := 4) n56_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s6 : SliceProp true n56_R n56_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n56_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s7 : SliceProp true n56_R n56_T (0xffff,4,[1,0,2,3],false) :=
  mkSlice (w := 0) n56_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s8 : SliceProp true n56_R n56_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n56_B n8_B n8_L (by decide +kernel)
def n56_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0x33333333,5,[0,2,4,3],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[4,3,0,1],true),(0xff00ff,5,[0,1,2,4],false),(0xffff,4,[1,0,2,3],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
  · exact n56_s6
  · exact n56_s7
  · exact n56_s8
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[(2,0,3)]),(2,[(1,1,3)]),(4,[]),(2,[]),(3,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[]),(0,[(0,1,3)]),(2,[(0,0,2)]),(3,[(1,1,2)]),(8,[(1,2,3)]),(8,[(2,2,3)]),(2,[(1,0,3)]),(8,[(1,0,3)]),(8,[(2,0,3)]),(0,[(1,0,2)]),(6,[(3,1,2)]),(6,[(0,2,3)]),(6,[(0,1,2)]),(2,[(2,1,3)]),(6,[(2,2,3)]),(0,[(2,0,2)]),(2,[(0,1,2)]),(2,[(2,2,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[1,3,4,5,6,7,10,11,14,15,17,19,20],[0,2,8,9,12,13,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [2,8,16,32,64,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x100000]
def n56_QM : List Nat := [1,4,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 28 28 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [7,0,5,3,6,8,10,4,2,9,13,1,14,23,16,21,15,20,17,18,24,19,25,11,22,12,26,27]
def n56_d4 := [[AI,AJ,FG,GG,KI],[FG,GG,HE,JL,KC],[AJ,FG,GG,HE,JL],[CU,FG,GG,JL,JZ],[GG,HP,IU,JL,JV],[GG,HP,JV,KB,KI],[GS,HP,JL,JV,KI],[HP,JL,JV,JY,KI],[AF,AN,GG,HP,KI],[AF,GG,HP,IU,JL],[AF,GS,HP,JL,KI],[AF,GG,HP,JO,KI],[AJ,FG,GG,JS,KI],[AJ,FG,GG,IU,JL],[FG,GG,JW,JZ,KC],[AA,FG,GG,JW,KC],[DC,FG,GG,JL,JZ],[AJ,FG,GS,JL,KI],[AJ,FG,GG,GK,JL],[AJ,FG,JL,JX,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4 : LevelN true n56_T 4 n56_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [13]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 20 = n56_d4.length := by decide +kernel
def n56_d5 := [[AI,FG,GG,HP,JL,KI],[FG,GG,HE,HP,JL],[FG,GG,HI,JL,KC,KI],[AJ,FG,GG,HI,JL,KI],[AJ,FG,GG,IQ,JL,KI],[FG,GG,HN,IQ,JL,KI],[AM,FG,GG,HP,JL,KI],[FG,GG,HP,JL,JR,KI],[CU,FG,GG,JL,KC,KI],[BL,CU,FG,GG,JL,KI],[GG,HP,IW,JL,JV,KI],[CB,GG,HP,JL,JV,KI],[CH,GG,HP,JL,JV,KI],[CJ,GG,HP,JL,JV,KI],[GG,HM,HP,JL,JV,KI],[BJ,GG,HP,JL,JV,KI],[GG,HN,HP,JL,JV,KI],[BL,GG,HP,JL,JV,KI],[GG,HP,JL,JT,JV,KI],[AF,GG,HP,IW,JL,KI],[AF,CB,GG,HP,JL,KI],[AF,CJ,GG,HP,JL,KI],[AF,GG,HN,HP,JL,KI],[AF,BL,GG,HP,JL,KI],[FG,GG,HP,JL,JS,KI],[DD,FG,GG,JL,KC,KI],[AJ,DD,FG,GG,JL,KI],[AJ,FG,GG,IW,JL,KI],[AN,FG,GG,HP,JL,KI],[FG,GG,HP,IU,JL],[FG,GG,HP,JL,JP,KI],[CB,FG,GG,JL,KC,KI],[FG,GG,HP,JW,KC,KI],[FG,GG,JW,KC,KI],[FG,GG,HP,JL,JQ,KI],[CJ,FG,GG,JL,KC,KI],[AJ,CJ,FG,GG,JL,KI],[CI,FG,HP,JL,KI],[AJ,FG,GG,KC,KI],[FG,GG,HN,JL,KC,KI],[FG,GG,HP,JL,JZ],[DC,FG,GG,JL,KC,KI],[FG,GD,JL,KC,KI],[CI,FG,GG,JL,KC,KI],[CI,FG,JL,KC,KI],[FG,GG,JL,JZ,KC,KI],[FG,GG,JL,JZ,KC],[AA,FG,GG,JL,KC],[AJ,BL,FG,GG,JL,KI],[AJ,FG,FK,GG,JL,KI],[AJ,FG,GG,GN,JL,KI],[AJ,FG,GG,JL,JN,KI],[FG,GG,HP,JL,KB,KI],[FG,GS,HP,JL,KI],[FG,GG,HP,JL,JO,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5 : LevelN true n56_T 5 n56_d5 :=
  levelStep_fast (nl := 20) (nx := n56_x4) (hintWords 64 85 [0x5345aea34208d34234d0cd10d3420c5a469601a40cfa47a281440401e70664a59074234221e14607c20c510100600304f79c1ce74d79d14c2052c02c0700141,0x51215ef3ee357b46606198ad861538e398386546195aac19554e18619451408234d08d34d3461865d40820965820ac2085555557c62461861820cd354514505,0xc69ed1a6888083]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 55 = n56_d5.length := by decide +kernel
def n56_d6 := [[FG,GG,HI,HP,JL,KI],[FG,GG,HP,IQ,JL,KI],[CU,FG,GG,HP,JL,KI],[FG,GG,HP,JL,JV,KI],[GG,HP,JL,JV,KI],[AF,GG,HP,JL,KI],[DD,FG,GG,HP,JL,KI],[FG,GG,HP,IW,JL,KI],[CB,FG,GG,HP,JL,KI],[FG,GG,HP,JL,JW,KI],[CJ,FG,GG,HP,JL,KI],[FG,GG,HP,JL,KC,KI],[FG,GG,JL,KC,KI],[AJ,FG,GG,HP,JL,KI],[AJ,FG,GG,JL,KI],[FG,GG,HN,HP,JL,KI],[BL,FG,GG,HP,JL,KI],[AO,FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6 : LevelN true n56_T 6 n56_d6 :=
  levelStep_fast (nl := 55) (nx := n56_x5) (hintZip n56_h 603 (hintWords 32 102 [0x100426098260bb831f0c1184212852100781184e1104210a4250f020273840904109c2630421084613079c0a5210f0a10f0200902338847088c13042108441,0x27c000000038b9ac0b02f8be2cd399806018c63196631961907800000600392973810f00000000e3a4ee042e0380ee3b8e0a4250808108c00104270c82608426,0xe21084238822098001f0e211c6210b9c2892200b82188423042212522170a217040e10471084218b9c08826e70a1084c1304a10078118481384410840000393,0x2bc212a000000022bc415292278520c6463380003801807c208e2390e0e7104404813001c212bce1442108fce144017043110421182110922288e4108600701c,0x1a0681bc842c000000036dc6f0701838068f83b0f83e0e0300f8018c6de0c001db8328d2300c6338843304232718ce7000003800710c4738827100023804718c,0x5014a006ca0014a028ca419c4229821294651f09ce7083180bc2a4a73945c114a6084af28c6518f851807c18c7a288e21f383e04c118000071b0]) (hintWords 128 73 [0x406c7e7c29d366426e825ca9309fc88f19eb58a7a2438505e3b4901fb152f9ebc76c13ba72e1baf4cd9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c,0x1319ad4b4a8c3a0c9621])) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 18 = n56_d6.length := by decide +kernel
def n56_d7 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7 : LevelN true n56_T 7 n56_d7 :=
  levelStep_fast (nl := 18) (nx := n56_x6) (hintWords 64 85 [0xb47247b0926b1eaa689c79842441c49449048c488924a1e12a07c778a74a10a704]) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_x7 := toC16 n56_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len7 : 1 = n56_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 8 :=
  lowSearch n56_B n56_l7 (by decide +kernel)
def n57_T : Nat := 0x1ad01ad01ad01ad0
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n57_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0x3333,4,[3,2,0],false) :=
  mkSlice (w := 0) n57_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s2 : SliceProp true n57_R n57_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n57_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s3 : SliceProp true n57_R n57_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n57_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s4 : SliceProp true n57_R n57_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n57_B n1_B n1_L (by decide +kernel)
def n57_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0x3333,4,[3,2,0],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,0,1],true),(0xff00,4,[0,1,2],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n57_s0
  · exact n57_s1
  · exact n57_s2
  · exact n57_s3
  · exact n57_s4
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(4,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(4,[(3,0,1)]),(4,[(1,0,1)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(4,[(0,1,2)]),(0,[(3,0,2)]),(4,[(3,1,2)]),(1,[(2,0,1)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [16,64,0x80,0x200,0x800,0x1000]
def n57_QM : List Nat := [1,2,4,8,32,0x100,0x400,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 15 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n57_PM n57_QM n57_C16 [] := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_h : List Nat := [0,3,4,2,1,11,13,10,12,6,7,5,8,9,14]
def n57_d3 := [[FG,GZ,HP,JL],[FG,FR,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3 : LevelN true n57_T 3 n57_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 2 = n57_d3.length := by decide +kernel
def n57_d4 := [[DV,FG,GG,HP,JL],[DJ,FG,GG,HP,JL],[DW,EK,GG,HP,JL],[DW,FG,FW,HP,JL],[CB,DW,FG,HP,JL],[FG,GG,HP,IC,JL],[EK,FG,HD,HP,JL],[CS,EK,FG,HP,JL],[CW,FG,GG,HP,JL],[EK,FG,FW,HP,JL],[CB,EK,FG,HP,JL],[EK,FG,GG,HJ,HP],[FG,FW,HJ,HP,JL],[CB,FG,HJ,HP,JL],[BD,FG,GG,HP,JL],[EF,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4 : LevelN true n57_T 4 n57_d4 :=
  levelStep_fast (nl := 2) (nx := n57_x3) (hintWords 32 102 [0x12037906730064]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 16 = n57_d4.length := by decide +kernel
def n57_d5 := [[DW,FG,GG,HP,JL],[BA,FG,GG,HP,JL],[EK,FG,GG,HP,JL],[FG,FW,HP,JL],[CB,FG,HP,JL],[FG,GG,HJ,HP,JL],[BI,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l5 : LevelN true n57_T 5 n57_d5 :=
  levelStep_fast (nl := 16) (nx := n57_x4) (hintWords 32 102 [0x18c20160d8d6b1906352d785001250c6350c5a12738088420c501106e003c63b1084a8c4200001000a1a00400006300084000209c831080018084f0846420c00,0x400004e000400006300084003c0080021000010b9b20c831683d0bc0d0718d6e58004c84691a418c64]) n57_cfg n57_l4 n57_len4 rfl (by decide +kernel)
def n57_x5 := toC16 n57_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len5 : 7 = n57_d5.length := by decide +kernel
def n57_d6 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l6 : LevelN true n57_T 6 n57_d6 :=
  levelStep_fast (nl := 7) (nx := n57_x5) (hintWords 32 102 [0x2a21508210e6419243088510c02f09023]) n57_cfg n57_l5 n57_len5 rfl (by decide +kernel)
def n57_x6 := toC16 n57_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len6 : 1 = n57_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 7 :=
  lowSearch n57_B n57_l6 (by decide +kernel)
def n58_T : Nat := 0x256fc540256fc54
def n58_R : List Nat := [0,1,2,3,4]
def n58_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xaaaaaaaa,5,[3,1,2,4],false) :=
  mkSlice (w := 1) n58_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0x33333333,7,[0,3,2,4],false) :=
  mkSlice (w := 0) n58_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0xff00ff,5,[4,1,2,0],false) :=
  mkSlice (w := 0) n58_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s3 : SliceProp true n58_R n58_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n58_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s4 : SliceProp true n58_R n58_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n58_B n6_B n6_L (by decide +kernel)
def n58_Z : List SliceD := [(0xaaaaaaaa,5,[3,1,2,4],false),(0x33333333,7,[0,3,2,4],false),(0xff00ff,5,[4,1,2,0],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
  · exact n58_s3
  · exact n58_s4
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(3,[]),(1,[(0,0,3)]),(4,[]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[2,4,6,10,11,12,13,14,15,17,18,20,22,25],[0,1,3,5,7,8,9,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n58_QM : List Nat := [1,2,8,32,0x80,0x100,0x200,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n58_C16 := toC16 n58_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 10 10 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n58_PM n58_QM n58_C16 [] := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_h : List Nat := [1,0,2,5,7,3,4,6,8,9]
def n58_d7 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l7 : LevelN true n58_T 7 n58_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x525297782552177125521111111110706050204030101]) n58_cfg (LevelN_nil true n58_T 6) rfl rfl (by decide +kernel)
def n58_x7 := toC16 n58_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len7 : 1 = n58_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 8 :=
  lowSearch n58_B n58_l7 (by decide +kernel)
def n59_T : Nat := 0x8e8e8e8e8e8e8e8e
def n59_R : List Nat := [0,1,2]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,4,8,0x80]
def n59_QM : List Nat := [1,16,32,64]
def n59_C16 := toC16 n59_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 15 4 4 16 0x1111 0xffff n59_PM n59_QM n59_C16 [] := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_h : List Nat := []
def n59_d3 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3 : LevelN true n59_T 3 n59_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 4 :=
  lowSearch n59_B n59_l3 (by decide +kernel)
def n60_T : Nat := 0x6868686868686868
def n60_R : List Nat := [0,1,2]
def n60_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
def n60_Z : List SliceD := []
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by simp [n60_Z]
def n60_C : List (Nat × List (Nat × Nat × Nat)) := []
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [8,32,64]
def n60_QM : List Nat := [1,2,4,16,0x80]
def n60_C16 := toC16 n60_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 0 0 31 3 5 32 0x421 0x7fff n60_PM n60_QM n60_C16 [] := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_h : List Nat := []
def n60_d1 := [[DP,GY],[BH,DK],[DU,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l1 : LevelN true n60_T 1 n60_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n60_cfg (LevelN_nil true n60_T 0) rfl rfl (by decide +kernel)
def n60_x1 := toC16 n60_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len1 : 3 = n60_d1.length := by decide +kernel
def n60_d2 := [[FG,GG,HP],[DP,HI,HP],[EJ,GG,HP],[BH,FG,GG],[DP,HA,HP],[CQ,FG,GG],[DP,FG,GY],[CQ,FG,FW],[CQ,FG,IW],[DP,GY,HI],[DP,GY,HP],[DP,GY],[BH,DP,HI],[AS,FG,FW],[DP,DW,FW],[BA,FG,GA],[BA,FN,GG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l2 : LevelN true n60_T 2 n60_d2 :=
  levelStep_fast (nl := 3) (nx := n60_x1) (hintWords 16 128 [0x53039b910a090]) n60_cfg n60_l1 n60_len1 rfl (by decide +kernel)
def n60_x2 := toC16 n60_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len2 : 17 = n60_d2.length := by decide +kernel
def n60_d3 := [[DP,FG,GG,HP],[FG,GG,HI,HP],[BA,FG,GG,HP],[BA,DW,GG,HP],[DN,FG,GG,HP],[FG,GG,HA,HP],[AX,FG,GG,HP],[CA,FG,GG,HP],[DP,FG,HI,HP],[DP,HI,HP],[DP,DW,GG,HP],[BA,FG,FW,GG],[BA,FG,GG,IQ],[EJ,GG,HP,IW],[EJ,FG,GG,HP],[EJ,GG,HP],[FG,GG,HP,JB],[BH,FG,GG,HI],[BH,FG,GG,HP],[BH,FG,GG],[AS,FG,GG,HP],[FG,FN,GG,HP],[DT,FG,GG,HP],[BA,CU,FG,GG],[BA,BF,FG,GG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3 : LevelN true n60_T 3 n60_d3 :=
  levelStep_fast (nl := 17) (nx := n60_x2) (hintWords 128 73 [0x832069c1901a086460651b6462fa5397ac723c6c3c0121a39359054460b142664b0d6a3242a109000718081]) n60_cfg n60_l2 n60_len2 rfl (by decide +kernel)
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 25 = n60_d3.length := by decide +kernel
def n60_d4 := [[DP,FG,GG,HP],[FG,GG,HI,HP],[BA,FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4 : LevelN true n60_T 4 n60_d4 :=
  levelStep_fast (nl := 25) (nx := n60_x3) (hintWords 256 64 [0x180b7b170c031a0c6114470619037813121110737271251b574d5725093a08883c6f0a4e1c093a086b0669044d4e1b1c]) n60_cfg n60_l3 n60_len3 rfl (by decide +kernel)
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 3 = n60_d4.length := by decide +kernel
def n60_d5 := [[FG,GG,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5 : LevelN true n60_T 5 n60_d5 :=
  levelStep_fast (nl := 3) (nx := n60_x4) (hintWords 32 102 [0x8a1497088359420]) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 1 = n60_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 6 :=
  lowSearch n60_B n60_l5 (by decide +kernel)
def n61_T : Nat := 0x6a806a806a806a8
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n61_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n61_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n61_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xf0f,6,[0,1,3],false) :=
  mkSlice (w := 0) n61_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n61_B n7_B n7_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,6,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(1,1,2)]),(4,[(2,1,2)]),(2,[]),(0,[]),(4,[]),(1,[]),(3,[]),(3,[(0,0,2)]),(3,[(0,0,1)]),(2,[(1,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(3,[(0,0,2),(0,1,3)]),(3,[(0,0,1),(2,2,3)]),(3,[(2,0,2)]),(3,[(0,0,1),(3,1,2)]),(3,[(3,1,2),(0,0,1)]),(3,[(1,0,1)]),(2,[(3,1,2)]),(1,[(2,0,1)]),(2,[(0,1,2)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1),(3,2,3)]),(3,[(2,0,1)]),(3,[(2,0,1),(2,2,3)]),(3,[(0,1,2),(2,0,1)]),(3,[(2,0,1),(0,1,2)]),(3,[(3,0,1)]),(3,[(3,0,1),(2,2,3)]),(3,[(0,0,2),(0,1,2)]),(3,[(0,0,2),(2,1,2)]),(1,[(0,0,1),(0,0,2)]),(4,[(1,0,2)]),(3,[(2,1,2),(0,0,2)]),(3,[(1,0,2)]),(3,[(1,0,2),(0,1,3)]),(3,[(1,0,2),(3,1,3)]),(0,[(2,0,1)]),(3,[(2,0,2),(0,1,2)]),(3,[(3,0,2)]),(3,[(0,1,2),(2,0,3)]),(3,[(0,1,2)]),(3,[(1,1,2)]),(3,[(1,1,2),(0,0,3)]),(3,[(2,1,2),(2,0,3)]),(3,[(2,1,2)]),(1,[(0,0,1)]),(4,[(2,0,2)]),(3,[(3,1,2),(2,0,3)]),(3,[(3,1,2)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[3,5,7,9,10],[0,1,2,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [8,32,0x80,0x200,0x400]
def n61_QM : List Nat := [1,2,4,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 51 51 2047 5 11 2048 0x100200400801 0x7fffffffffffff n61_PM n61_QM n61_C16 [] := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_h : List Nat := [4,2,3,5,6,10,7,9,11,15,22,8,40,18,46,24,35,42,50,19,12,28,43,0,29,41,44,49,14,39,20]
def n61_d3 := [[FG,IK,IS,JL],[AU,GG,IK,JL],[AL,AW,FG,GG],[FG,HD,IJ,JL],[DL,FG,HP,JL],[EE,EK,GG,HW],[CV,EK,GG,HW],[AV,BE,FG,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3 : LevelN true n61_T 3 n61_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 85 [0x2a180a]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 8 = n61_d3.length := by decide +kernel
def n61_d4 := [[EK,FG,GG,IK,JL],[AF,FG,GG,IK,JL],[CF,FG,IK,JL],[FG,GG,II,IK,JL],[FG,GG,IK,JL,KD],[AL,FG,GG,IK,JL],[AW,FG,GG,IK,JL],[DM,EK,FG,GG,HP],[AF,DM,FG,GG,HP],[BG,BH,FG,GG,JL],[BH,FG,GG,JL,JM],[AD,BH,FG,GG,JL],[BH,FG,GG,HY,JL],[EK,FG,GG,GU,HP],[AF,FG,GG,GU,HP],[BV,EK,FG,GB,HP],[AF,BV,FG,GB,HP],[BX,EK,GG,HP,JL],[EK,FG,GG,IJ,JL],[DO,FG,HD,HP,JL],[EK,FG,GB,HD,HP],[DS,EK,GG,HP,JL],[BU,CS,FG,HP,JL],[EK,FG,FJ,GG,HP],[EK,FG,GG,HW],[BE,BJ,FG,GG,JL],[BE,BJ,FG,JL],[BJ,FG,GG,GR,JL],[AV,BJ,FG,GG,JL],[AV,BJ,FG,JL],[BJ,FG,FY,GG,JL],[BX,CX,GG,HP,JL],[CX,DS,GG,HP,JL],[EE,FG,GG,HW,JL],[FG,GG,HW,IR,JL],[AZ,FG,GG,HW,JL],[CV,FG,GG,HW,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4 : LevelN true n61_T 4 n61_d4 :=
  levelStep_fast (nl := 8) (nx := n61_x3) (hintWords 64 85 [0x14c0488a86fe054c100a00028a07ae800669a603ae8b7f9e04104dc2136dc5d851030845024835425131353892b514924a289345274285249cc928c28524b149,0x2b9b84153]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 37 = n61_d4.length := by decide +kernel
def n61_d5 := [[FG,GG,IK,JL],[DM,FG,GG,HP,JL],[DP,EK,FG,GG,HP,JL],[AF,DP,FG,GG,HP,JL],[CF,DP,FG,HP,JL],[BH,FG,GG,JL],[FG,GG,HC,HP,JL],[FG,GG,HC,HP],[AI,FG,GG,HP],[FG,GG,GU,HP,JL],[BV,EK,FG,GG,HP,JL],[AF,BV,FG,GG,HP,JL],[BV,FG,GB,HP,JL],[FG,FS,GG,HP,JL],[DO,EK,FG,GG,HP,JL],[EK,FG,GG,HD,HP,JL],[BU,EK,FG,GG,HP,JL],[CS,EK,FG,GG,HP,JL],[EK,FG,GB,GG,HP,JL],[EK,FG,GB,GG,HP],[AH,EK,FG,GG,HP],[CF,EK,FG,GG,HP,JL],[FG,GC,HP,JL],[CH,FG,HP,JL],[BJ,FG,GG,JL],[AF,FG,GB,GG,HP],[CX,FG,GB,GG,HP,JL],[CF,CX,FG,GG,HP,JL],[BX,FG,GG,HP,JL],[EN,FG,GG,HP,JL],[EM,FG,GG,HP,JL],[FG,GG,HW,JL],[DS,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5 : LevelN true n61_T 5 n61_d5 :=
  levelStep_fast (nl := 37) (nx := n61_x4) (hintZip n61_h 612 (hintWords 32 102 [0x3ff08421684421080018fff18423087e110c3417c09f8c2300408187e037c2000c631f3ff18c9ce104000820007fffffe719c63394ab38cbf2fca72aca5394e3,0x30fc2108442108210840000000000000014a5282a08421084211084210842084211054a52821229440842150420080421084010022084211084208421107ff,0x60107e1ffc6017c61f8fff37fe1c60631e042263041800310842080200847fffc42004010fc61187e217c030840307c61f80600042127fe4087e108020ffc03,0x843f084210840000000000631fc630000010042108421086147c4308828f84200001ff810000be047d1f003e8121024043f1042110000003e21844108d1f,0x79fff3918c2000499c90010806300c3f108230fc481846108a9da7400ef7f410800082804000000000000401084200000fffffffc4210800000000004210800,0x21d87ffdec211800326f640800108400000000000098c6e98c00003e0fffff1ce630007f000630000027fe41842300000007410035a084000009ad102108400]) (hintWords 128 73 [0x56ab516ad5b4a253a50e8d09f3a6cc4a92422967e51e3d0a3c493260488f1a33a8b10dc3846a1c18500c9933060177ef9ebc6a4483b68e99bb74e5c376cd5a33,0xa7225d7])) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 33 = n61_d5.length := by decide +kernel
def n61_d6 := [[DP,FG,GG,HP,JL],[FG,GG,HI,HP,JL],[BV,FG,GG,HP,JL],[CR,FG,GG,HP,JL],[EK,FG,GG,HP,JL],[FG,GG,HP,JL,JV],[AF,FG,GG,HP,JL],[CX,FG,GG,HP,JL],[FG,GB,GG,HP,JL],[FG,GG,HP,JL,JW],[AH,FG,GG,HP,JL],[CF,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6 : LevelN true n61_T 6 n61_d6 :=
  levelStep_fast (nl := 33) (nx := n61_x5) (hintZip n61_h 660 (hintWords 32 102 [0x21087ed0842121021084210b42108421088421084210441084210882b5ad7f08c231846358462f8be25896210421107e300c0318c8418c63fac6318c4210421,0x4210842088210885f10040108441085510843108210bdef784210fc217842108be2f89e27844108421f840100421204217842108423085ad6b421f8021007ff,0x10842108004000000008028084210842118c0300dff801ff98c6318c210000100461185f17c42110c6318c430fe1f87e3f8000ad6b508c2308c7508c42,0x18210862088221080002400000000001f025294a52010000000494a44917c5f00004000090000300001000060000007c1000000010040000007c010000007c03,0x5ad6b04210c400884200002008c7108c21090631c46318000ffc00ffe318c47f0846310fe310c636000cf801f6318c630020000210842108421184220842,0x22084200000008000000231b82300000f81ce7386108c00010800001f7000000c00f800010000000160000001000000000800000001006c1084220000007c00,0x900120040000421904210fc00fca52904210fc2308481086410840007c21]) (hintWords 128 73 [0x27486f4e3d2a3426cc8d15fcf9d3663e6d2e549911e3457ad6243850603f7cf5e3b74e5c376cd5a33])) n61_cfg n61_l5 n61_len5 rfl (by decide +kernel)
def n61_x6 := toC16 n61_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len6 : 12 = n61_d6.length := by decide +kernel
def n61_d7 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7 : LevelN true n61_T 7 n61_d7 :=
  levelStep_fast (nl := 12) (nx := n61_x6) (hintWords 64 85 [0x186186fbdf3b186186186eb9e37186186db5d33]) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_x7 := toC16 n61_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len7 : 1 = n61_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 8 :=
  lowSearch n61_B n61_l7 (by decide +kernel)
def n62_T : Nat := 0x3cd43cd43cd43cd4
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n62_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xaaaa,6,[1,2,3],false) :=
  mkSlice (w := 1) n62_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n62_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n62_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n62_B n59_B n59_L (by decide +kernel)
def n62_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0xcccc,4,[2,3,0],true),(0xf0f0,4,[1,3,0],true),(0xff,4,[1,2,0],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(2,[]),(1,[]),(3,[]),(1,[(0,0,1)]),(1,[(2,0,2)]),(1,[(2,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[2,4,6,7,10,11,12,13],[0,1,3,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [4,16,64,0x80,0x400,0x800,0x1000,0x2000]
def n62_QM : List Nat := [1,2,8,32,0x100,0x200,0x4000,0x8000]
def n62_C16 := toC16 n62_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n62_PM n62_QM n62_C16 [] := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_h : List Nat := [0,1,3,2,4,5,6,7]
def n62_d6 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6 : LevelN true n62_T 6 n62_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x78064145432d8661651]) n62_cfg (LevelN_nil true n62_T 5) rfl rfl (by decide +kernel)
def n62_x6 := toC16 n62_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len6 : 1 = n62_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 7 :=
  lowSearch n62_B n62_l6 (by decide +kernel)
def n63_T : Nat := 0x35af3b2035af3b2
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xcccccccc,8,[2,0,3,4],false) :=
  mkSlice (w := 2) n63_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xff00ff,7,[1,0,2,4],false) :=
  mkSlice (w := 0) n63_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n63_B n9_B n9_L (by decide +kernel)
def n63_Z : List SliceD := [(0xcccccccc,8,[2,0,3,4],false),(0xff00ff,7,[1,0,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(2,0,1)]),(0,[(0,1,3)]),(2,[]),(0,[(3,1,3)]),(0,[(0,0,3)]),(0,[(3,0,3)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,4,5,7,8,9,12,13,14,15,17,19,20,22,24,25],[0,2,3,6,10,11,16,18,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,16,32,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def n63_QM : List Nat := [1,4,8,64,0x400,0x800,0x10000,0x40000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 11 11 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 [] := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_h : List Nat := [0,1,7,2,3,4,5,6,8,9,10]
def n63_d8 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l8 : LevelN true n63_T 8 n63_d8 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xa7790000177100001111877600000054321111]) n63_cfg (LevelN_nil true n63_T 7) rfl rfl (by decide +kernel)
def n63_x8 := toC16 n63_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len8 : 1 = n63_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 9 :=
  lowSearch n63_B n63_l8 (by decide +kernel)
def n64_T : Nat := 0x1af21af21af21af2
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n64_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n64_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s2 : SliceProp true n64_R n64_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n64_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s3 : SliceProp true n64_R n64_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n64_B n1_B n1_L (by decide +kernel)
def n64_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n64_s0
  · exact n64_s1
  · exact n64_s2
  · exact n64_s3
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[]),(2,[(2,0,1)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(3,[(3,1,2)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[[]],[1,4,5,6,7,9,11,12],[0,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [2,16,32,64,0x80,0x200,0x800,0x1000]
def n64_QM : List Nat := [1,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n64_C16 := toC16 n64_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 11 11 255 8 8 256 0x101010101010101 0xffffffffffffffff n64_PM n64_QM n64_C16 [] := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_h : List Nat := [1,0,2,3,9,4,8,5,6,10,7]
def n64_d3 := [[BA,CW,GG,JL],[FG,GG,HJ,IM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3 : LevelN true n64_T 3 n64_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n64_cfg (LevelN_nil true n64_T 2) rfl rfl (by decide +kernel)
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 2 = n64_d3.length := by decide +kernel
def n64_d4 := [[BA,DW,GG,HP,JL],[DW,FG,HB,HP,JL],[CT,DW,FG,HP,JL],[DV,FG,GG,HP,JL],[DJ,FG,GG,HP,JL],[AY,FG,GG,HP,JL],[FG,GG,HP,IC,JL],[BA,EK,GG,HP,JL],[EK,FG,HD,HP,JL],[CS,EK,FG,HP,JL],[FG,GG,HP,IM,JL],[CW,FG,GG,HP,JL],[EK,FG,GG,HJ,HP],[BD,FG,GG,HP,JL],[BI,FG,GG,HJ,HP],[EF,FG,GG,HP,JL],[BI,FG,GQ,HP,JL],[BI,FG,FZ,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4 : LevelN true n64_T 4 n64_d4 :=
  levelStep_fast (nl := 2) (nx := n64_x3) (hintWords 16 128 [0x9a009c19b21c60b42030350440]) n64_cfg n64_l3 n64_len3 rfl (by decide +kernel)
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 18 = n64_d4.length := by decide +kernel
def n64_d5 := [[DW,FG,GG,HP,JL],[BA,FG,GG,HP,JL],[EK,FG,GG,HP,JL],[FG,GG,HJ,HP,JL],[BI,FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l5 : LevelN true n64_T 5 n64_d5 :=
  levelStep_fast (nl := 18) (nx := n64_x4) (hintWords 32 102 [0x420038318f60d0430c8842164424a460180570e02e15d0808821904e1086d0ab800a0c63980220c8210ac8188850084031802b0ac217884e0840068c636002b,0x4216459]) n64_cfg n64_l4 n64_len4 rfl (by decide +kernel)
def n64_x5 := toC16 n64_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len5 : 5 = n64_d5.length := by decide +kernel
def n64_d6 := [[FG,GG,HP,JL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6 : LevelN true n64_T 6 n64_d6 :=
  levelStep_fast (nl := 5) (nx := n64_x5) (hintWords 16 128 [0xf22e30203030121d1c1b0310]) n64_cfg n64_l5 n64_len5 rfl (by decide +kernel)
def n64_x6 := toC16 n64_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len6 : 1 = n64_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 7 :=
  lowSearch n64_B n64_l6 (by decide +kernel)
def n65_T : Nat := 0x256fcfe0256fcfe
def n65_R : List Nat := [0,1,2,3,4]
def n65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0xaaaaaaaa,5,[4,1,2,3],true) :=
  mkSlice (w := 1) n65_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0x33333333,7,[0,3,2,4],false) :=
  mkSlice (w := 0) n65_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s2 : SliceProp true n65_R n65_T (0xff00ff,5,[1,2,0,4],false) :=
  mkSlice (w := 0) n65_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s3 : SliceProp true n65_R n65_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n65_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s4 : SliceProp true n65_R n65_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n65_B n6_B n6_L (by decide +kernel)
def n65_Z : List SliceD := [(0xaaaaaaaa,5,[4,1,2,3],true),(0x33333333,7,[0,3,2,4],false),(0xff00ff,5,[1,2,0,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n65_s0
  · exact n65_s1
  · exact n65_s2
  · exact n65_s3
  · exact n65_s4
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(4,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(3,[]),(1,[(0,0,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[],[1,2,3,4,5,6,7,10,11,12,13,14,15,17,18,20,22,25],[0,8,9,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [2,4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n65_QM : List Nat := [1,0x100,0x200,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n65_C16 := toC16 n65_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 10 10 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n65_PM n65_QM n65_C16 [] := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_h : List Nat := [1,0,2,6,3,4,5,7,8,9]
def n65_d7 := [[FG,GG,HP,JL,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l7 : LevelN true n65_T 7 n65_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x626293382662133126621111111110307060205040101]) n65_cfg (LevelN_nil true n65_T 6) rfl rfl (by decide +kernel)
def n65_x7 := toC16 n65_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len7 : 1 = n65_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 8 :=
  lowSearch n65_B n65_l7 (by decide +kernel)
def n66_T : Nat := 0x55556474025f207c
def n66_R : List Nat := [0,1,2,3,4,5]
def n66_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,0,16),(5,3,35)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0xf0f0f0f0f0f0f0f,7,[4,1,3,5,0],false) :=
  mkSlice (w := 0) n66_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s1 : SliceProp true n66_R n66_T (0xff00ff00ff00ff,6,[2,1,4,5,0],false) :=
  mkSlice (w := 0) n66_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s2 : SliceProp true n66_R n66_T (0xffffffff,8,[0,4,2,1,3],false) :=
  mkSlice (w := 0) n66_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s3 : SliceProp true n66_R n66_T (0xffffffff00000000,6,[2,3,1,4,0],false) :=
  mkSlice (w := 32) n66_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s4 : SliceProp true n66_R n66_T (0x9999999999999999,8,[4,5,2,3,0],false) :=
  mkEqSlice (src := 0) (dst := 1) n66_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s5 : SliceProp true n66_R n66_T (0x1111111111111111,4,[4,5,2,3],false) :=
  mkSlice (w := 0) n66_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s6 : SliceProp true n66_R n66_T (0x22002200220022,4,[2,5,4],false) :=
  mkSlice (w := 1) n66_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s7 : SliceProp true n66_R n66_T (0xa5a5a5a5a5a5a5a5,6,[5,3,1,4,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n66_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s8 : SliceProp true n66_R n66_T (0xa0a0a0a0a0a0a0a,4,[4,1,3,5],false) :=
  mkSlice (w := 1) n66_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s9 : SliceProp true n66_R n66_T (0xaa55aa55aa55aa55,7,[2,5,4,1,0],false) :=
  mkEqSlice (src := 0) (dst := 3) n66_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s10 : SliceProp true n66_R n66_T (0xaa00aa00aa00aa,5,[2,1,4,5],false) :=
  mkSlice (w := 1) n66_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s11 : SliceProp true n66_R n66_T (0xaa00aa00aa00aa00,5,[2,5,4,1],false) :=
  mkSlice (w := 9) n66_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s12 : SliceProp true n66_R n66_T (0x555500005555,4,[1,5,2,3],false) :=
  mkSlice (w := 0) n66_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s13 : SliceProp true n66_R n66_T (0xaaaa0000aaaa,5,[2,3,5,1],false) :=
  mkSlice (w := 1) n66_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s14 : SliceProp true n66_R n66_T (0xaaaaaaaa55555555,6,[2,0,1,4,3],false) :=
  mkEqSlice (src := 0) (dst := 5) n66_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s15 : SliceProp true n66_R n66_T (0xaaaaaaaa,6,[4,3,2,1],false) :=
  mkSlice (w := 1) n66_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s16 : SliceProp true n66_R n66_T (0x303030303030303,5,[4,3,0,5],false) :=
  mkSlice (w := 0) n66_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s17 : SliceProp true n66_R n66_T (0xc0c00000c0c,3,[0,3,5],true) :=
  mkSlice (w := 2) n66_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s18 : SliceProp true n66_R n66_T (0x3030303030303030,5,[4,0,3,5],true) :=
  mkSlice (w := 4) n66_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s19 : SliceProp true n66_R n66_T (0xcc33cc33cc33cc33,8,[2,5,4,1,0],false) :=
  mkEqSlice (src := 1) (dst := 3) n66_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s20 : SliceProp true n66_R n66_T (0x33003300330033,5,[2,5,4,0],false) :=
  mkSlice (w := 0) n66_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s21 : SliceProp true n66_R n66_T (0x3300330033003300,7,[2,5,4,0],false) :=
  mkSlice (w := 8) n66_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s22 : SliceProp true n66_R n66_T (0x3333000033330000,5,[0,2,3,5],true) :=
  mkSlice (w := 16) n66_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s23 : SliceProp true n66_R n66_T (0xcccc0000cccc0000,4,[0,3,2,5],true) :=
  mkSlice (w := 18) n66_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s24 : SliceProp true n66_R n66_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n66_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s25 : SliceProp true n66_R n66_T (0x3333333300000000,5,[2,3,4,0],false) :=
  mkSlice (w := 32) n66_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s26 : SliceProp true n66_R n66_T (0xf00ff00ff00ff00f,8,[2,1,4,5,0],false) :=
  mkEqSlice (src := 2) (dst := 3) n66_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s27 : SliceProp true n66_R n66_T (0xf000f000f000f00,6,[4,5,1,0],false) :=
  mkSlice (w := 8) n66_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s28 : SliceProp true n66_R n66_T (0xf000f000f000f000,5,[5,1,4,0],false) :=
  mkSlice (w := 12) n66_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s29 : SliceProp true n66_R n66_T (0xf0f00000f0f,4,[1,5,3,0],false) :=
  mkSlice (w := 0) n66_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s30 : SliceProp true n66_R n66_T (0xf0f00000f0f0,5,[1,0,3,5],true) :=
  mkSlice (w := 4) n66_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s31 : SliceProp true n66_R n66_T (0xf0f00000f0f0000,5,[0,3,1,5],true) :=
  mkSlice (w := 16) n66_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s32 : SliceProp true n66_R n66_T (0xf0f0f0f00f0f0f0f,9,[4,3,2,1,0],false) :=
  mkEqSlice (src := 2) (dst := 5) n66_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s33 : SliceProp true n66_R n66_T (0xf0f0f0f,4,[4,0,1,3],false) :=
  mkSlice (w := 0) n66_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s34 : SliceProp true n66_R n66_T (0xf0f0f0f0,4,[3,0,1,4],true) :=
  mkSlice (w := 4) n66_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s35 : SliceProp true n66_R n66_T (0xf0f0f0f000000000,5,[0,1,4,3],true) :=
  mkSlice (w := 36) n66_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s36 : SliceProp true n66_R n66_T (0xff000000ff,5,[2,5,1,0],false) :=
  mkSlice (w := 0) n66_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s37 : SliceProp true n66_R n66_T (0xff000000ff00,5,[2,5,1,0],false) :=
  mkSlice (w := 8) n66_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s38 : SliceProp true n66_R n66_T (0xff000000ff000000,5,[5,1,2,0],false) :=
  mkSlice (w := 24) n66_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s39 : SliceProp true n66_R n66_T (0xff00ff0000ff00ff,8,[2,1,4,3,0],false) :=
  mkEqSlice (src := 3) (dst := 5) n66_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s40 : SliceProp true n66_R n66_T (0xff00ff,5,[1,4,2,0],false) :=
  mkSlice (w := 0) n66_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s41 : SliceProp true n66_R n66_T (0xff00ff00000000,4,[2,1,4,0],false) :=
  mkSlice (w := 32) n66_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s42 : SliceProp true n66_R n66_T (0xff00ff0000000000,5,[2,1,4,0],false) :=
  mkSlice (w := 40) n66_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s43 : SliceProp true n66_R n66_T (0xffff,6,[2,0,3,1],false) :=
  mkSlice (w := 0) n66_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s44 : SliceProp true n66_R n66_T (0xffff0000,4,[3,2,0,1],true) :=
  mkSlice (w := 16) n66_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s45 : SliceProp true n66_R n66_T (0xffff00000000,5,[2,3,1,0],false) :=
  mkSlice (w := 32) n66_B n20_B n20_L (by decide +kernel)
def n66_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[4,1,3,5,0],false),(0xff00ff00ff00ff,6,[2,1,4,5,0],false),(0xffffffff,8,[0,4,2,1,3],false),(0xffffffff00000000,6,[2,3,1,4,0],false),(0x9999999999999999,8,[4,5,2,3,0],false),(0x1111111111111111,4,[4,5,2,3],false),(0x22002200220022,4,[2,5,4],false),(0xa5a5a5a5a5a5a5a5,6,[5,3,1,4,0],false),(0xa0a0a0a0a0a0a0a,4,[4,1,3,5],false),(0xaa55aa55aa55aa55,7,[2,5,4,1,0],false),(0xaa00aa00aa00aa,5,[2,1,4,5],false),(0xaa00aa00aa00aa00,5,[2,5,4,1],false),(0x555500005555,4,[1,5,2,3],false),(0xaaaa0000aaaa,5,[2,3,5,1],false),(0xaaaaaaaa55555555,6,[2,0,1,4,3],false),(0xaaaaaaaa,6,[4,3,2,1],false),(0x303030303030303,5,[4,3,0,5],false),(0xc0c00000c0c,3,[0,3,5],true),(0x3030303030303030,5,[4,0,3,5],true),(0xcc33cc33cc33cc33,8,[2,5,4,1,0],false),(0x33003300330033,5,[2,5,4,0],false),(0x3300330033003300,7,[2,5,4,0],false),(0x3333000033330000,5,[0,2,3,5],true),(0xcccc0000cccc0000,4,[0,3,2,5],true),(0x33333333,6,[0,3,2,4],false),(0x3333333300000000,5,[2,3,4,0],false),(0xf00ff00ff00ff00f,8,[2,1,4,5,0],false),(0xf000f000f000f00,6,[4,5,1,0],false),(0xf000f000f000f000,5,[5,1,4,0],false),(0xf0f00000f0f,4,[1,5,3,0],false),(0xf0f00000f0f0,5,[1,0,3,5],true),(0xf0f00000f0f0000,5,[0,3,1,5],true),(0xf0f0f0f00f0f0f0f,9,[4,3,2,1,0],false),(0xf0f0f0f,4,[4,0,1,3],false),(0xf0f0f0f0,4,[3,0,1,4],true),(0xf0f0f0f000000000,5,[0,1,4,3],true),(0xff000000ff,5,[2,5,1,0],false),(0xff000000ff00,5,[2,5,1,0],false),(0xff000000ff000000,5,[5,1,2,0],false),(0xff00ff0000ff00ff,8,[2,1,4,3,0],false),(0xff00ff,5,[1,4,2,0],false),(0xff00ff00000000,4,[2,1,4,0],false),(0xff00ff0000000000,5,[2,1,4,0],false),(0xffff,6,[2,0,3,1],false),(0xffff0000,4,[3,2,0,1],true),(0xffff00000000,5,[2,3,1,0],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n66_s0
  · exact n66_s1
  · exact n66_s2
  · exact n66_s3
  · exact n66_s4
  · exact n66_s5
  · exact n66_s6
  · exact n66_s7
  · exact n66_s8
  · exact n66_s9
  · exact n66_s10
  · exact n66_s11
  · exact n66_s12
  · exact n66_s13
  · exact n66_s14
  · exact n66_s15
  · exact n66_s16
  · exact n66_s17
  · exact n66_s18
  · exact n66_s19
  · exact n66_s20
  · exact n66_s21
  · exact n66_s22
  · exact n66_s23
  · exact n66_s24
  · exact n66_s25
  · exact n66_s26
  · exact n66_s27
  · exact n66_s28
  · exact n66_s29
  · exact n66_s30
  · exact n66_s31
  · exact n66_s32
  · exact n66_s33
  · exact n66_s34
  · exact n66_s35
  · exact n66_s36
  · exact n66_s37
  · exact n66_s38
  · exact n66_s39
  · exact n66_s40
  · exact n66_s41
  · exact n66_s42
  · exact n66_s43
  · exact n66_s44
  · exact n66_s45
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(8,[]),(34,[]),(17,[]),(41,[]),(16,[]),(12,[]),(29,[]),(1,[]),(10,[]),(6,[]),(28,[]),(36,[]),(31,[]),(40,[]),(3,[]),(11,[]),(24,[]),(43,[]),(15,[]),(4,[]),(0,[]),(18,[]),(35,[]),(7,[]),(30,[]),(21,[]),(27,[]),(13,[]),(22,[]),(44,[]),(19,[]),(2,[]),(39,[]),(25,[]),(43,[(1,1,3)]),(33,[]),(15,[(3,0,2)]),(34,[(1,2,3)]),(28,[(1,1,2)]),(35,[(1,1,2)]),(1,[(1,1,2)]),(41,[(1,1,2)]),(3,[(1,2,3)]),(20,[]),(32,[(3,3,4),(2,1,5)]),(10,[(1,1,2)]),(40,[(1,0,1)]),(18,[(3,1,2)]),(15,[(0,1,3),(1,0,3)]),(13,[(0,1,3)]),(31,[(2,0,2),(2,1,4)]),(15,[(0,1,3)]),(4,[(1,0,4)]),(1,[(1,1,2),(3,4,5)]),(10,[(1,1,2),(0,3,4)]),(36,[(0,1,2)]),(1,[(1,1,2),(0,3,5)]),(20,[(0,1,2)]),(10,[(1,1,2),(3,3,4)]),(36,[(3,1,2)]),(40,[(1,0,1),(3,3,4)]),(4,[(1,2,3),(1,0,4)]),(4,[(2,2,3),(1,0,4)]),(19,[(1,2,3)]),(4,[(1,0,4),(3,3,5)]),(4,[(1,1,2),(1,0,4)]),(10,[(1,1,2),(1,0,3)]),(40,[(0,2,3),(1,0,1)]),(4,[(1,0,4),(0,1,5)]),(4,[(1,0,4),(3,1,5)]),(15,[(1,0,3),(0,1,3)]),(3,[(1,2,3),(1,1,4)]),(24,[(3,0,1)]),(16,[(2,1,2)]),(10,[(1,0,3)]),(22,[(3,0,2)]),(38,[]),(42,[]),(45,[]),(42,[(1,1,2)]),(32,[(3,3,4)]),(43,[(2,1,3)]),(11,[(1,2,3)]),(32,[(3,3,4),(1,0,3)]),(31,[(0,0,2)]),(15,[(1,0,3)]),(16,[(2,0,3)]),(28,[(1,1,2),(3,0,4)]),(37,[]),(31,[(2,0,2)]),(38,[(3,1,3)]),(3,[(2,0,3),(1,2,3)]),(23,[]),(13,[(0,2,3)]),(13,[(3,2,3)]),(6,[(3,1,2)]),(24,[(3,0,3)]),(27,[(1,0,2),(3,2,3)]),(3,[(1,2,3),(2,0,5)]),(21,[(3,0,2)]),(4,[(1,0,4),(1,1,2)]),(6,[(1,0,1)]),(24,[(0,0,2)]),(6,[(0,1,2)]),(21,[(3,1,2)]),(3,[(2,0,3)]),(4,[(1,1,2)]),(27,[(1,0,2)]),(15,[(2,1,2)]),(1,[(3,1,2)]),(10,[(3,1,2)]),(32,[]),(32,[(1,2,3)]),(32,[(1,2,3),(1,0,3)]),(32,[(1,0,3)]),(35,[(3,1,2)]),(11,[(2,2,3)]),(27,[(2,0,2)]),(43,[(0,0,1)]),(32,[(2,0,3)]),(32,[(1,0,2)]),(32,[(1,0,2),(3,3,5)]),(24,[(1,0,2)]),(18,[(2,0,3)]),(20,[(3,1,2)]),(28,[(3,1,2)]),(26,[]),(21,[(3,0,3)]),(14,[]),(16,[(2,0,2)]),(22,[(2,0,1)]),(11,[(1,0,3),(1,2,3)]),(3,[(1,0,2),(1,2,3)]),(28,[(1,1,2),(0,0,4)]),(7,[(1,2,3)]),(25,[(2,0,2)]),(38,[(3,2,3)]),(21,[(3,0,3),(2,2,4)]),(24,[(2,0,2)]),(16,[(0,0,3)]),(18,[(0,0,3)]),(21,[(3,0,3),(0,1,2)]),(21,[(3,1,2),(3,0,3)]),(43,[(3,0,1)]),(21,[(1,0,2)]),(21,[(1,0,1)]),(43,[(0,1,2)]),(0,[(0,2,4)]),(21,[(0,0,3)]),(9,[]),(35,[(3,0,3)]),(21,[(0,2,3)]),(11,[(1,0,3)]),(3,[(3,2,3)]),(21,[(3,2,3)]),(31,[(1,2,3)]),(13,[(1,0,2)]),(0,[(2,2,3)]),(13,[(2,1,2)]),(31,[(2,1,3)]),(11,[(2,0,3)]),(18,[(1,1,3)]),(3,[(2,0,2)]),(30,[(1,1,3)]),(43,[(0,1,3)]),(24,[(0,0,3)]),(28,[(1,0,3)]),(11,[(1,0,1)]),(0,[(3,3,4)]),(42,[(2,0,1)]),(21,[(3,1,3)]),(42,[(3,1,2)]),(20,[(3,1,3)]),(36,[(3,1,3)]),(38,[(1,1,2),(0,3,4)]),(43,[(1,0,3)]),(16,[(0,0,2)]),(38,[(1,1,2)]),(15,[(1,2,3),(1,0,3)]),(15,[(1,0,3),(1,2,3)]),(24,[(0,2,3)]),(22,[(1,1,3)]),(26,[(1,1,2)]),(31,[(2,2,3)]),(21,[(0,1,2)]),(3,[(1,0,2)]),(27,[(0,1,3)]),(36,[(0,2,3)]),(37,[(0,1,2)]),(43,[(3,1,3)]),(37,[(3,1,2)]),(24,[(2,2,3)]),(38,[(1,0,1)]),(38,[(1,0,2)]),(4,[(1,2,4),(1,0,4)]),(4,[(1,0,4),(1,1,4)]),(24,[(3,0,3),(1,2,4)]),(39,[(1,1,2)]),(16,[(0,0,1)]),(24,[(3,2,3)]),(21,[(1,0,1),(0,3,4)]),(21,[(1,0,1),(0,2,4)]),(21,[(3,1,2),(2,3,4)]),(35,[(3,0,3),(1,1,2)]),(3,[(2,0,2),(1,2,3)]),(21,[(3,1,2),(1,0,4)]),(40,[(3,0,1)]),(15,[(2,0,3)]),(16,[(2,1,3)]),(43,[(2,0,3)]),(3,[(1,0,3)]),(42,[(2,0,2)]),(3,[(1,1,4)]),(32,[(0,2,4),(2,1,5)]),(32,[(0,2,4)]),(10,[(3,0,3)]),(36,[(1,0,1),(0,3,4)]),(15,[(2,2,3)]),(20,[(1,0,1)]),(36,[(1,0,1)]),(35,[(3,2,3)]),(15,[(1,1,2)]),(21,[(1,1,2)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[[]],[2,3,4,5,6,13,16,17,18,19,20,22,25,34,36,37,38,42,45,46,48,50,52,54,56,58,60,62],[0,1,7,8,9,10,11,12,14,15,21,23,24,26,27,28,29,30,31,32,33,35,39,40,41,43,44,47,49,51,53,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [4,8,16,32,64,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x2000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x40000000000,0x200000000000,0x400000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n66_QM : List Nat := [1,2,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x800000000,0x8000000000,0x10000000000,0x20000000000,0x80000000000,0x100000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n66_C16 := toC16 n66_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 224 224 68719476735 28 36 68719476736 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n66_PM n66_QM n66_C16 [] := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_h : List Nat := [3,0,13,5,6,9,4,11,1,8,2,7,15,12,16,46,28,22,18,44,42,39,43,23,10,34,25,40,29,17,38]
def n66_d3 := [[O,DF,GU,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l3 : LevelN true n66_T 3 n66_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n66_cfg (LevelN_nil true n66_T 2) rfl rfl (by decide +kernel)
def n66_x3 := toC16 n66_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len3 : 1 = n66_d3.length := by decide +kernel
def n66_d4 := [[I,FG,GU,HP,IF],[I,ET,GU,IZ,KW],[O,FD,GU,KW,LF],[DF,GU,HP,KW,LF],[I,BT,FG,HP,KW],[O,BV,DF,JL,LF],[DI,GU,HP,KW,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4 : LevelN true n66_T 4 n66_d4 :=
  levelStep_fast (nl := 1) (nx := n66_x3) (hintWords 256 64 [0xe0e0e0]) n66_cfg n66_l3 n66_len3 rfl (by decide +kernel)
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 7 = n66_d4.length := by decide +kernel
def n66_d5 := [[FG,GU,HP,KW,LN],[FG,GU,HP,IF,KW,LF],[O,BA,FG,GU,KW,LF],[I,BA,FG,GU,HP,KW],[T,FG,GU,KW,LF,LS],[I,DE,GU,HP,KW],[BS,FG,IZ,KW,LF],[FG,GU,HO,IZ,KW,LF],[O,FG,GU,IZ,KW,LF],[FG,GU,HP,IX,KW,LF],[I,FG,GU,HP,IZ,KW],[FG,GU,IX,IZ,KW,LF],[P,FG,GU,IZ,KW,LF],[I,FG,GU,IZ,KW],[FG,GU,HP,KW,LL],[BS,FG,GU,KW,LL],[BS,BY,FG,KW,LF],[I,BS,FG,GU,KW],[I,BY,FG,GU,HP,KW],[FG,GU,HP,IY,KW,LF],[BZ,FG,GU,HP,KW,LF],[BZ,FG,HP,KW,LF],[L,FG,GU,HP,KW],[FG,GU,GV,HP,KW,LF],[FG,GU,HP,KW,LH],[O,FG,GU,KW,LF,LS],[FD,GU,HP,KW,LF],[FG,GU,HP,KU,KW,LF],[I,EY,FG,GU,HP,KW],[I,FG,GU,HP,HS,KW],[I,BV,FG,HP,IF,JL],[O,BV,FD,JL,KW,LF],[BV,DF,HP,JL,KW,LF],[I,CF,FG,HP,IF,JL],[DF,FG,IW,JL,KW,LF],[T,DF,FG,GG,JL,LF],[BV,DI,HP,JL,KW,LF],[O,DF,FG,GG,JL,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5 : LevelN true n66_T 5 n66_d5 :=
  levelStep_fast (nl := 7) (nx := n66_x4) (hintZip n66_h 193 (hintWords 32 102 [0x294a500000000a0294052940028000280a029400294a5000053ffa7ff4fd3ef00280fd3ef00294000000029403c00f801f07c1f07c9f03fef0828000294a0401,0x7fe0fffffffff4a7e80ffde1a7fffa5294087e1087ffa029400280a50000500007c00003e0f801fa5000ffc140028005294a0000ffc0f03c00]) (hintWords 256 64 [0xe5e6e5e3e563e2e0e448302f44e230e3e22f303030303b392f2f3be13b392f3e2f3e3b3b3b3b3de0e0])) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_x5 := toC16 n66_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len5 : 38 = n66_d5.length := by decide +kernel
def n66_d6_0 := [[FG,HP,HZ,JL,KW,LF],[FG,HP,IA,JL,KS,KW],[DW,FG,GU,HP,KW,LF],[BA,FG,GU,HP,KW,LF],[R,FG,GU,HP,KW,LF],[DE,GU,HP,KI,KW,LF],[FG,GU,HP,KW,LA,LF],[T,FG,GU,HP,KW,LF],[FG,GU,HP,KI,KW,LF,LS],[FG,GU,HP,KW,LF,LU],[FG,GU,HP,KI,KS,KW],[I,FG,GU,HP,KI,KW,LF],[I,FG,GU,HP,KI,KW],[DE,GU,HP,KW,LF],[FG,GU,HP,IZ,KW,LF],[FG,GU,IZ,KW,LF],[BS,FG,GU,HP,KW,LF],[BS,FG,GU,KW,LF],[BY,FG,GU,HP,KW,LF],[FG,GU,HO,HP,KW,LF],[FG,GU,HP,KW,LB,LF],[O,FG,GU,HP,KW,LF],[BN,FG,GU,HP,KW,LF],[FG,GU,HP,KW,LF,LS],[E,FG,GU,HP,KW,LF],[FG,GU,HP,KS,KW],[FG,GU,HP,KW,LF,LV],[I,FG,GU,HP,KW,LF],[I,FG,GU,HP,KW],[BS,FG,GG,IZ,KI,LF],[BS,FG,GG,GU,KI,LL],[T,FG,GG,GU,KI,LF,LS],[FD,GG,GU,HP,KI,LF],[BV,FG,HP,IF,JL,KW,LF],[O,BA,BV,FG,JL,KW,LF],[I,BA,BV,FG,HP,JL,KW],[T,BV,FG,JL,KW,LF,LS],[I,FG,GX,HP,JL,KW],[I,BV,DE,HP,JL,KW],[L,BV,FG,HP,JL,KW],[O,BV,FG,JL,KW,LF,LS],[BV,FD,HP,JL,KW,LF],[BV,FG,HP,JL,KU,KW,LF],[I,BV,EY,FG,HP,JL,KW],[I,BV,FG,HP,HS,JL,KW],[DJ,FG,HP,KW,LF,LR],[I,CE,FG,HP,JL,KW],[FG,IF,IW,JL,KW,LF],[BA,FG,IW,JL,KS,KW],[FG,HP,IF,JA,JL,KW,LF],[I,FG,GG,HP,IF,JL],[I,FG,GG,IG,JL,KW],[FG,GJ,HP,JL,KW,LF,LQ],[BQ,FG,GG,HP,JL,KW,LF],[FG,GG,HP,JL,KW,KX,LF],[D,FG,GJ,HP,JL,KW,LF],[DE,EJ,HP,JL,KW,LF],[EJ,FG,HP,JL,KS,KW],[I,EJ,FG,HP,JL,KW],[ET,FG,IW,JL,KW,LF,LS],[ET,FG,HP,JL,KW,LF,LT],[F,ET,FG,HP,JL,KW,LF],[BB,FG,IW,JL,KW,LF],[FD,FG,IW,JL,KW,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_0 : LevelN true n66_T 6 n66_d6_0 :=
  levelStep_fast (nl := 38) (nx := n66_x5) (hintZip n66_h 1332 (hintWords 32 102 [0x1e1087ffffdef78401087e1a07e1005e1a05e1084000000f7840108401ffc21fd02100401007f4086af0842107bdef03def03def7bc0f00005d3cba2d6b0ac21,0xd00084fd28000001212806d020787f4a00000040007c8400014fd00d005e100084003e0f8000000007801f7800f2100f7800fffdef787e1a05e100401f8681,0x3e0000000029fa03e0003ff003e0a7e9ffd2802066407c00f83e007c00003e0ffc1ff801f0001ff808400693a7ff4a0294a529478681fffe4a13ff7900007c00,0x1ef7bfef7bdeffd3effd3fffd29ff801ffd29ffffffa5000f83f4051ff785e17bdeffbc1ff83fff83e0000007fdff7bc0f07de0fbde07bdeffbdef03def07def,0x1ef003efa7ff4ffe9fa0000003fffbc0f0001fa50000001ff8000a7c1fa00007bc1ff829fa000000014a7c0103c3ffd29fffe94ffffffd294a7e9fa7fff7d28f,0x3e0a03ef03c20f802007c000000007e9400000003e0a7e800002f0ffffffc14053e0ffc0f7bdfffbff4a7e9407fe00002f7841fa53ffa7e9fa53ffa03f47d28f,0x28fa3c34fd03fa7fe000000003e000294f8000053e0a05e008000f8000003e007c1ff829fa00000001407e9f0800f78020fd014ffc0000000f80000001f07e80,0xfffe00001ff83ff07fe0f83fffffffffc1fffc1ff801fffffff83ff07ffffd014052800528005280a0280a5294a068f0d280a53f4fd3f4a501ffd294a5294,0x14f829ffd3ff003ff07fe0a7ff4fffe0a7e94a529fa7e94053f4ffe9405294a529fa53fffd29fa029fa5294a068f0fe94a0294a0014a0294a52947d1e1a7e81,0x3e0fffe0003e007c00002940001f07c1fa509ffffff07c1f7bfef083e1f9086318c10fc8108421087e431800f80063180001800018c007c00000c601400003f4,0x28007c00dd281090140028108014a529ffffe0b7fffa5ad90462f0d838fe7f9ffe210fc2108436a0741fd021087c10d821fffff00000fd000a7bdf00014a0000,0x30004401083e00ec01883e018000003e0003e0d8362dffe0fef6017ffb003ffdec5bdef610d6bff7bdef7bc2f7bdeffbc0f085ff843ff8ff51843ff843b00014,0x3e1f86a10f8211fc3f08435f846108442104610fea10fc610842108421087dffeffffffffa53ff003fba53fbfffffffffff7bffffffff7bdefffffffc21ffabe,0x37fad421]) (hintWords 512 56 [0x1b0d86c361a8d86c331e0cc762f198bc662f1d0cc5e381c0bc72331c0cc6e33198cc6633720c1c82f198c06633198d86633178cdc631710c05ee1178bdc029,0x178bdde29730a45e2917b98522f17bb8522f768bc5e2f178c1d830758a452e6148a47c29148a5d42f178bc60e9178bc60e81839dcc291f0a5ca31188f47a31,0x17be460fa218c48430178c1f2e8710bc5ef87b8d5ec2f178c1eaf4148c06a3017b9de62f790bc5e2f780a45241148bc5e30183c45e2f148bde029148fc5229,0x1d8ec5e2f17bf5f83b178bc5e3b1791c8c2f181186a46178bc5e2f178bc5e2f178e45e2f1c8bc5e39178e45e2f188dc8a311b8bc6e2f188dc72371b8e5f62f,0x41a0904572d981fa603016df8fb33999ff007d3fcc6f9293d8ae6030394765530980ae4f2e391c6587f15dc4fe70955f4e477b99e4f176ba9ca3b23119c63b,0x59a16048442a110a572a954ae572a95cae574615cce674619d18af2a954aa8c4619c72392a95508841b0d90488520ecf9013e160b0587f1f0b08642a150884,0xce85])) n66_cfg n66_l5 n66_len5 rfl (by decide +kernel)
def n66_d6_1 := [[FG,IW,JL,KU,KW,LF],[FB,FG,HP,JL,KW,LF],[EH,FG,HP,JL,KW,LF],[ER,FG,HP,JL,KW,LF,LR],[T,FD,FG,GG,JL,KW,LF],[DF,FG,GG,HP,JL,KI,LF],[I,CZ,FG,GG,HP,KI],[CD,ET,FG,HP,JL,KW,LF],[I,ET,FG,HP,JL,KW,LR],[DI,FG,GG,HP,JL,KW,LF],[C,I,ET,FG,HP,JL,KW],[FG,HP,JF,KW,LF,LR],[I,FG,GG,IH,JL,KW],[BB,FG,HP,JL,KW,LF,LR],[EU,FG,HP,JL,KW,LF,LR],[O,FD,FG,GG,JL,KW,LF],[DF,FG,GG,HP,JL,KW,LF],[FG,HP,JL,KU,KV,KW,LF],[I,BW,FG,HP,JL,KW],[I,FG,HH,HP,JL,KW],[I,CZ,FG,GG,HP,KW],[I,FC,FG,HP,JL,KW],[I,DZ,FG,GG,HP,JL,KW],[I,CC,FG,HP,JL,KW],[I,FG,GG,HK,HP,KW],[CY,FD,FG,GG,IE,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_1 : LevelN true n66_T 6 n66_d6_1 :=
  levelStep_fast (nl := 38) (nx := n66_x5) (hintZip n66_h 240 (hintWords 32 102 [0x280a042007ffda7c20fd3a1084210ffe637cc14101fd04200782008561a003fa04210ac21b783ef043e907f408421f043bf8be2003e2f7ab5ffffff8ea3fec21,0x3fda53ffa53f6a5294ffffffffffa53ffa5000a50000029607e9400000a5000f801fa52d607835ad7fff80040fc1fd042108b62ffffff881ff8b7bd842405014,0x37ffffd29ffff74a001b00014a501f0037f05280f83ff]) (hintWords 512 56 [0x301f4747c6695cbe462f960b05e1e1f4facc0f078c07d1d0bc3c570f41605007fc14e83b1d960b0603e2988d04531f4fb03818a4528542a150884462316cb5,0x501f4fa58])) n66_cfg n66_l5 n66_len5 rfl (by decide +kernel)
def n66_d6 : List (List Nat) := (n66_d6_0 ++ n66_d6_1)
theorem n66_l6 : LevelN true n66_T 6 n66_d6 := (LevelN_append n66_l6_0 n66_l6_1)
def n66_x6 := toC16 n66_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len6 : 90 = n66_d6.length := by decide +kernel
def n66_d7_0 := [[EV,FG,GG,HP,JL,KI,LF],[FG,GG,HG,HP,JL,KI,LF],[FG,HP,IA,JL,KW,LF],[DW,FG,GG,GU,HP,KI,LF],[BA,FG,GG,GU,HP,KI,LF],[R,FG,GG,GU,HP,KI,LF],[FG,GU,HP,KI,KW,LF],[FG,GU,HP,KW,LF],[FG,GG,GU,HP,IZ,KI,LF],[FG,GG,GU,IZ,KI,LF],[BS,FG,GG,GU,HP,KI,LF],[BS,FG,GG,GU,KI,LF],[FG,GG,GU,HP,KI,LA,LF],[T,FG,GG,GU,HP,KI,LF],[FG,GG,GU,HP,KI,LF,LS],[FG,GG,GU,HP,KI,LF,LU],[FG,HP,JL,KW,LF,LM],[BV,DW,FG,HP,JL,KW,LF],[BA,BV,FG,HP,JL,KW,LF],[BV,EP,FG,HP,JL,KW,LF],[R,BV,FG,HP,JL,KW,LF],[BV,DE,HP,JL,KI,KW,LF],[BV,FG,HN,HP,JL,KW,LF],[BV,FG,HP,JL,KW,LA,LF],[T,BV,FG,HP,JL,KW,LF],[BL,BV,FG,HP,JL,KW,LF],[BV,FG,HP,JL,KI,KW,LF,LS],[BV,FG,HP,JL,KW,LF,LU],[H,BV,FG,HP,JL,KW,LF],[BV,FG,HP,JL,KI,KS,KW],[I,BV,FG,HP,JL,KI,KW,LF],[I,BV,FG,HP,JL,KI,KW],[FG,GX,HP,JL,KW,LF],[BV,DE,HP,JL,KW,LF],[BV,FG,HO,HP,JL,KW,LF],[BV,FG,HP,JL,KW,LB,LF],[O,BV,FG,HP,JL,KW,LF],[BN,BV,FG,HP,JL,KW,LF],[BV,FG,HP,JL,KW,LF,LS],[BV,FG,HP,JL,KS,KW],[BV,FG,HP,JL,KW,LF,LV],[I,BV,FG,HP,JL,KW,LF],[I,BV,FG,HP,JL,KW],[BV,FG,HP,IV,JL,KI,LF],[T,BV,FG,GG,JL,KI,LF,LS],[BV,FG,GS,HP,JL,KI,LF],[BV,FD,GG,HP,JL,KI,LF],[BV,FG,GH,HP,JL,KI,LF],[FG,HB,HP,JL,KW,LF],[DJ,FG,GG,HP,KW,LF],[CJ,DJ,FG,GG,HP,LF],[DJ,FG,GG,HP,KI,LF,LR],[EP,FG,GG,HP,JL,KP,LF],[DW,FG,GG,IO,JL,KI,LF],[DW,FG,IW,JL,KW,LF],[DW,FG,HP,JL,KW,LF,LR],[DW,FG,GG,IB,JL,KI,LF],[CJ,DW,FG,GG,JL,LA,LF],[CJ,DW,FG,GG,IB,JL,LF],[CL,DW,FG,GG,JL,KI,LF],[EA,FG,GG,HP,JL,KI,LF],[DW,FG,GG,HR,JL,KI,LF],[CE,FG,HP,JL,KI,KW,LF],[CE,FG,HP,JL,KW,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l7_0 : LevelN true n66_T 7 n66_d7_0 :=
  levelStep_fast (nl := 90) (nx := n66_x6) (hintZip n66_h 2959 (hintWords 32 102 [0x3df07bdef781e0781e056bef6f7ec0018ad6b500fdec0015f7b00504c140561305c140561084210842108421085410902b0854130501204c1705015842108421,0x8108401087e130481204a1304a1084210848401421f9021094210803ff843f30424090200a4c109ca1084210843edec1ff7ab5f5400afadeb7bd5f03df07fc0,0x3e0f8000001a4f83e0691bf6fda007da4ffdbff91a0fb5a0791e4fbc80f91e4f91e469004793e4790a5087e4090210fc26090200fc260942108421090852843f,0xdf6b5ad31800f812601a73fb660080339ce6509425294a92fffffffffffffffffffffffffffffffffffbfefffdff7ffeffbfff7bfe0ffc1ffffed27fed24e60,0xa0ffc06f9800200043192008001080a1698cdf98df6b5ad318c649926fa53331a739ce7f6ce739ce7332526298c5294a5294a549925498a5297e637c8d693e6,0x9424234c601926f98c0324c031bf304c1f6cc0032406298c5014a03252628005ffcdf300000013f480000140507cc600000027e037c093001f0000000005,0xc437cc6303ff318c6318c6004c1ffffffffe531426f983f303e4000806801f00084f98c000084301a608001080a1f98c00001f21080200066980d00401003e0,0x292b5ad4a76d4fd29fa5294a7e9fa56d4b52dbb52d4b6f7bdd37ba5ad4a62d6b5298b6318c53ffa6f7bd90866988627cc6018c6318c00982dfffff284c131be4,0x2108435f0421f8721f8401787e17842108c210d4210000007f0100421007bf087f9084010070f087ff084010843b007ef084210e0010843508701086d6a5ad4,0x21fbc21087e10c030097e108021787e1007e1085a108421080000843f0e4200bc3f0802008421f9401085af08421004210842d087fffc7ffc04010843bd07ef,0xbfb40007bc30001f2648023c9f200802102409360235a42108027c81c108121000f83e0001c003fe0000002100ff801002000003ef0001f07fff08421f97e1,0x9f2008121021210950900007c000008406c0bfb4000000307c19000000bc1f0108103c3a0801a0003f07c0000020001ff00224200000bc2001080dac0107d61,0x8023c9f200802048408484258242100107ffffbfeff83e0785e1fffff0fe5f0d29fffe9ffd3ffff3e4f93f181096b6b5f0000426c046b484213c427c9f2008f,0x3e007c1ff82c0ffc1f002dfffc81f92c407c00f83e0f83ff07fe00001f0000007c0007fe090000003e000012003ff0000007c000008425a84011b4210840109f,0x3effbfe003f40d0000001e0f8016fd8126b41f07c1f782a0a800ffbe4fc0018c3def7834f03f0000f80003ff00000003e0003ff07c0000000003e007fe000000,0x17841b02fff00000003e00e00008c00ffc1fffdff7fc007fc1f0000003c1f061f87ff187bdefc01f8c0300c0000003efc3c18fbc000001ce701ff8252,0x3c1f0001f080187803a0801800020fe400efc000001f07c00c01e0880000001803c20f802004400de000083e00801ff8000f786000000003e0c8000783e0,0x3f8b7836f443fa5a99d6bf4ffe9ef0c600000000000d801ff8000f7860044110001f03c000bc010d41e0543e0001f00000003e006c0bffc0000003077e007f20,0x3ffeffbff800007fa0ef41f07c1ff801ffffbfffffff83ff048000481fe83bf07ffff83fff801f07c00e738000220fe7bf7fdf9fc6310641f8e22f0bff10ff3f,0x339effffb5016a641fffe9ffd37be7000fe5fffbc118802f78436cd3160d3e0c80000641f001e00001803c20f802004800082400d28007e8005000f83fdefc00,0x2a4214042210841008213e007c00003e0f83ff003fffffff07fe0f8000f83ffffc1fffc00d83600739cef7bffff20cfc1fcff20b67f606400ee7bfcfffd0641f,0x84267e42043f204210842108421085860903f304210a82108581080840e0800210425c846b4842114501104213e4fffe720704010004209f26c842108d6909f,0x42fe3f810002180600000018c1f180160d80110020187e0083e100c2300701c044208041c0701004610d4211872400081c10004208421884234c42108060088,0x10ffe1691a459164188012103f24c801080210c030000000061f80221800308c01785e113c201040178438084619fe7f9801f183f31803f003e10fde100840,0x1045b82108421086f7090210ac21084210a02808421084202188041906018260801f00101404c6318c61ac6b0040158401f87e1587e1084219fe7f1aff31ac20,0x2d40025b052d400000003f4003ff05000d800210042aeeb8a800200c030000000c03c07611082010701a846100463187fb18c220040308c630fea31846305461,0x3eb0108427fe42116420084590402108bfac042109ff9164210845900442c845b8841100b0210425ee42108459080210212000003c000001b084000001be8014,0x41080001a407c040108822dc402c084108c310842116421084000801a88431024090862388822d01200214202b589605aff75ad6b59d685ad6b7016842d6b,0x3fb07fff7fdff001f5054000000f07c0fdbf0f0030f7bde08d5f8046c0b6c110000d07de0ffc00a82a000c607e00007c1f000007fc0a5000002100fbc10002c5,0]) (hintWords 512 56 [0x1490052f1780a5deee148c45eed1a8d46ae3710a452ec75ba85e2f19ba4662f7439dcc29148a45229198a452e51ab9052e4070c9c60e710381c2d70b805229,0x7bba060301840096ff738381c307303894f107039fcfd07039faf0070385a0e073f5de0e070381cfd770bdf8fb7d3e45e2f7c3dc5ef67abd1e62f148bc52f2,0x1ab98a4531a968b4532d394aa5a2d1689e5a72168b4532d148a64f8195a045329b8ca5012994ca4540d14dc42914940a050280c066e919930980e7f8c06030,0x27bacb4522d168b6522d968b4522f168b452750e0aa5a29968b45a2994cb45a2d168b45d2d168b45a74974b65a2d154b45a823a0b45a29c11ce5229968b453,0x298d60e520d14c6a357a16ca453799886b062b158c2532994cc256298d5da538293ca6532994c9e29298a49e5a2d17cb45a2793dd83c2a948b45a29168b44f,0x2316cb65b3416ca4523416cac6822958a468291a0b65b34158d052343e45e4534114b62f22b8614532999a11093315884667b994caf63214e11027a96ca454,0x82090d4ff12164b65b3016e0c6023118c05b2d98206608293df869231808c5b23180b65b8642cc0602d96cc0602b118c04f27bec8c462914ca646298d5f455,0x10e2b1eca6532994c525314968b4532d0a4f475279d0ea4f3a434a0503906a1a6f379bcdc6e371b8de6e868a45229148a45229339b0d8291499a1300])) n66_cfg n66_l6 n66_len6 rfl (by decide +kernel)
def n66_d7_1 := [[FG,GG,HP,IN,JL,KI,LF],[FG,GG,HP,IN,JL,KW,LF],[I,FG,GG,HP,IQ,JL,KW],[BA,FG,IW,JL,KW,LF],[FG,GG,HP,IF,JL,KI,LF],[T,BA,FG,GG,JL,KW,LF],[FG,GG,HP,IF,JL,KW,LF],[O,BA,FG,GG,JL,KW,LF],[BA,FG,GG,HP,JL,KS,KW],[I,BA,FG,GG,HP,JL,KW],[FG,GT,HP,JL,KW,LF],[EK,FD,GG,HP,JL,KI,LF],[FG,FL,GG,HP,JL,KI,LF],[I,EP,FG,GG,HP,JL,KW],[CK,FG,HP,JL,KW,LF],[FG,GI,HP,JL,KW,LF],[FG,GG,GI,HP,JL,KI,LF,LS],[R,FG,HP,JL,KW,LF,LR],[CB,FG,GX,HP,JL,KI,LF],[BR,FG,GX,HP,JL,KI,LF],[FG,GG,IG,JL,KW,LF],[ED,FG,GG,JL,KW,LF],[I,DD,FG,GG,HP,JL,KW],[FG,GG,HP,JL,KI,KM,LF,LQ],[CO,FG,HP,JL,KI,KW,LF],[T,FG,GG,HP,JL,KW,LF,LQ],[FG,GG,HP,JL,KI,KT,KW,LF],[FG,GG,HP,JL,KI,KT,LF],[CO,FG,HP,JL,KW,LF],[FG,GG,HO,HP,JL,KW,LF,LQ],[O,FG,GG,HP,JL,KW,LF,LQ],[FG,GG,HP,JL,KT,KW,LF],[FG,GG,GJ,HP,JL,KI,LF,LQ],[D,FG,GG,HP,JL,KI,KM,LF],[D,T,FG,GG,HP,JL,KW,LF],[D,FG,GG,HO,HP,JL,KW,LF],[D,O,FG,GG,HP,JL,KW,LF],[D,FG,GG,HP,JL,KI,KZ,LF],[D,FG,GG,GJ,HP,JL,KI,LF],[EJ,FG,HP,JL,KI,KW,LF],[EJ,FG,HP,JL,KW,LF],[ET,FG,HP,IW,JL,KW,LF],[DE,FG,HP,IW,JL,KW,LF],[FG,HO,IW,JL,KW,LF],[BN,FG,IW,JL,KW,LF],[FG,IW,JL,KW,LF,LS],[FG,HP,IV,JL,KW,LF],[FG,HP,JL,KW,LF,LT],[F,FG,HP,JL,KW,LF],[FG,HP,IW,JL,KS,KW],[I,FG,HP,IW,JL,KW],[FD,FG,GG,IW,JL,KI,LF],[L,FG,GG,HP,JL,KI],[FB,FG,GG,HP,JL,KI,LF],[ES,FG,GG,HP,JL,KI,LF],[CB,FD,FG,GG,JL,KI,LF],[CB,EZ,FG,GG,HP,JL,KI,LF],[CJ,ET,FG,HP,JL,KW,LF],[ET,FG,HP,JL,KI,KW,LF,LR],[H,ET,FG,GG,HP,JL,KW,LF],[ET,FG,GG,HP,JL,KI,KS],[I,ET,FG,GG,HP,JL,KI,LF],[I,ET,FG,GG,HP,JL,KI],[ET,FG,GG,HP,IP,JL,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l7_1 : LevelN true n66_T 7 n66_d7_1 :=
  levelStep_fast (nl := 90) (nx := n66_x6) (hintZip n66_h 2645 (hintWords 32 102 [0x39bfffe00036017fe2deedbb6f6217ed6fbdffffff5a841506f6283ded800201c435abde00bc200622a3194878463110ce71ab50a14880881006b57bd0140400,0x1110850140508423dbd8bfef56bead6b5f7bdef0fc3f0fc3f0761c0441a86a118c3e187d50efc1fd435a86b50d6a11f83e184630880017ffbfec42fffffd83e0,0x3628fe201d432f8022afeb1085e100400fc4421ec84f8c848fc422100018eaaffc63d0c7f7c07b129064042118d08321c842048421054211bdc448405a800508,0x3e2f8bfbfffe2f7fdf00be0ffc4000bfffffffffc5fffc1e073fe000421ec43f8fe38fc42a8c0018ea3fff431fdf11ff6210bf6b7c21fffffa8855788118d41b,0x183e0f83ef00c03001f87e04f000427bdef0606f181f8000631085b17fff17f7fd805b07fff16c020085fdffe2dff60f837ff8002d8b7bdeedbb0b7ff8842,0x16b5ad600014b32d08590cb505045ad285856009d680a0263108108421084260842609026085410842c0840210042fbfeff800f1806000000783e00587600c40,0x1e2008000000f07c0f23c827900223c8f2008f27ec4b70830100227de4ffc80a92a020c8426080003e007c00e001f07c0000000f80000004007c1c05be0f9d67,0x3ffa03ff000000a83f100420085ffffe200042008000000200800b06c00880100c3f0041f082a1a803f0c022104020c03008022085a10c0201080217dff7fc00,0x802108421129211ffa10442d05439084010842108d23eb02008421084491f4110b4150e4210502100421084202127fff7bfff087ffffe96a7fffa53ff00074,0x1f8000631806000000783e018003000607801fd8252fbfeff800fa82a000000783e006f7b045ad03c1f03de0a82a003f6f93c00c3def782af03f0004628d23eb,0x80f80002104842c4b8afe000000f8000f838007c1f0080007c000700007c0000800f8380b7c001080217dff7fc0078063f8062181e0f81ef7fdf2780027bdef,0x103c8c8e338dffff2a4291bddac408030cef70820280bdf9f810100c041c220f807a05812b5f3f300c0c82c0001c003fe00000000108041e025980020840000d,0x7f05812b7fe0b025600f7bd83360773fb59ff001fb058000000f07c0fb5b2f0030f7bde0dbc19b02d6064000341f783ff002a0a8003c81f8028393095fb5836,0x1803f0ec3b007e100c21fc4001803a0ac220c57107c0840fe01ff36cdbe00e6c217ed6fffffffff9deea0a82d6841b000403c85efdef387bde178719883e0,0x3e1c06a118c23184760d86180c23187e308fe118c23186a30ffff27c81093f52106320f5f210812688120c96f91a4204840fc8419081fc40308025584e195bf1,0x2bec000010bff209ef17c4217c21c0002fffe1ffc2008801f6f7e16275acc75f07c318415f07c300400fff7fffebbae2bfae06318c6318c631fc63c0761fe03f,0x300c6306c60a8c03182a300c60fef7f10002fd6bf1800307c6318042ffc427bc5f10bffe080206318fe3ffc030200bdbdf8589d6b318f1eafb031805e,0x3df10bf5ad6a3f787e10802f7ab5f5400afbdef7860f0c1e1f87edefc200055ad6a3f787eaf85ef0c60057d50787ef787e103c0af80210042aeebfa800200c03,0x6018003000601806000c0086f72100026d6ad1fc0018c0318063f56bef7ebedfffdf56beafabeafff5f56b5af87ef0fde1fbc3f787e1f87e1d6bef7ebdf7f7f,0x3d4f5a96b7816f7a40f5a94efa9ff7bf4f529ead014b57def7bde0781e07a96b7bdfb7a94f7c00fd2b5a03de0004200855dd5b500040b0ec01d460f8060f8c60,0x3bef7840ff81c1784000bddefbffffffff7bff07fde103d6a53bef529ead2b41fbd6f7bc3f0fc3f53d4a7bffffe95ad07ef0ed6f4bd4f5a9ff53dfa7ade1fbdf,0x3e0ffc4000040f881bf83620080017ffffff6007fe0dffe200b62dfffbfd800b7c1bffc40def7b16c5f0005eef7bff0bc0f081eefbbef7fdff7fe2f03c20785e,0xd10004001be03014a00042018e73014a07c00fa8ca328ca3294a528ca328ca31cfa3843fd04e1087e1d04e10a8210847f08427f846108421f80021000010360,0x3e1084211fc210ffe108421087f109c3f0fc2109021504c140481305c1405610842108421f9021528280a824090293042e704280a82108421080c73280a0280a,0x3e21081ffffe05281f003e007f8421081f841f0909ff90801fc021108027c8027c992089327c8b20884213810bc8417024204612108d090288073f08421f8741,0x2112021e0be210bff0000007fe210806ffcc01081f003e007c5fffcdf37fe637c410fc28f87e2fffe217c42e7f8210bfff8842ffc0000159fa81f]) (hintWords 512 56 [0x468bd1a8b178e91a4d1d23518454622604882994d0f12178bc5253298a5151187c0512882994d0f10879f4a07d3a0ec770e2b95cb058301f05e2f1494ca629,0x269343c2914878a6532994c3c29298a4785f3e9409e4f0f25ca6532994c5253149d11e7c2c162067c891f4a07d2b960ae5845a2d1a8d46a2d1c8d882351a56,0x5294ca6a552a22285314a8876603e942270527878a6532993ca64f29c4ca6532994ca6a12793d424f4e271389c4e271384f4e271382f4e27138504e271341e,0x8ec7236b24c26162355895634558c99caa958c1546a2914954aa552a954aa5514c5e2e562b45d489a8a2994c532994c525314a9911168a454a653298a4a629,0x2c2190c2f460bd18b259a190cb946116328c882cd70b88e8a45321148a46ab38e0a45235902150a8542c7d0a8559c6d6ab55a9b0d91e5a2d166844220a3082,0x26a954a8c1d2f57a3a462314a1e0f271389c5e078b22451aed461b5089048249095cae578fae974992c15cd2572c160d2582c1a4af1a2b960b0582c15cae58,0x6026934c05727138ae57530783c1e0f2983c1e0f0794aa5269354aa552a954a4d])) n66_cfg n66_l6 n66_len6 rfl (by decide +kernel)
def n66_d7_2 := [[ET,FG,GG,HP,JL,KI,LF,LP],[ET,FG,GG,HP,JL,KI,LF,LS],[FG,GG,IH,JL,KI,KW,LF],[I,DE,FG,GG,HP,JL,KI],[DR,FG,HP,JL,KW,LF],[FG,HP,IB,JL,KW,LF],[I,CJ,FG,HP,JL,KW],[T,FG,HP,JL,KW,LF,LR],[BC,FG,GG,HP,JL,KW,LF],[EV,FG,GG,HP,JL,KW,LF],[CL,FG,HP,JL,KW,LF],[ER,FG,GG,HP,JL,KW,LF],[FG,GJ,HP,JL,KW,LF],[T,FG,GG,JL,KW,LF,LS],[FD,FG,GG,HP,JL,KI,KW,LF],[FG,GG,HP,JL,KI,KU,LF],[EZ,FG,GG,HP,JL,KW,LF],[EY,FG,GG,HP,JL,KI,LF],[I,FG,FH,GG,HP,JL,KI],[I,EY,FG,GG,HP,JL,KI],[ET,FG,GG,HP,IP,JL,KW,LF],[ET,FG,GG,HP,JL,KW,LF,LP],[ET,FG,HP,JL,KW,LF,LR],[ET,FG,GG,HP,JL,KW,LF,LS],[ET,FG,GG,HP,JL,KS,KW],[I,ET,FG,GG,HP,JL,KW,LF],[I,ET,FG,GG,HP,JL,KW],[J,FG,GG,HP,JL,KW],[FG,GG,HP,JF,KW,LF],[FG,GG,HP,JL,KW,LG],[N,FG,HP,JL,KW,LF,LR],[FG,GG,IH,JL,KW,LF],[EC,FG,GG,JL,KW,LF],[I,DE,FG,GG,HP,JL,KW],[FG,HO,HP,JL,KW,LF,LR],[O,FG,HP,JL,KW,LF,LR],[I,FG,HP,JL,KW,LR],[BB,FG,GG,HP,JL,KW,LF],[EW,FG,GG,HP,JL,KW,LF],[EW,GG,HP,JL,KW,LF],[DH,GG,HP,JL,KW,LF],[FG,GG,HP,JH,KW,LF],[L,FG,GG,HP,JL,KW],[EU,FG,GG,HP,JL,KW,LF],[O,FG,GG,JL,KW,LF,LS],[FD,FG,GG,HP,JL,KW,LF],[FG,GG,HP,JL,KU,KW,LF],[FE,FG,GG,HP,JL,KW,LF],[EY,FG,GG,HP,JL,KW,LF],[I,FG,FH,GG,HP,JL,KW],[I,EY,FG,GG,HP,JL,KW],[C,I,FG,HP,JL,KW],[I,FG,GG,HP,HS,JL,KW],[EH,FG,GG,HP,JL,KI,LF],[CJ,EV,FG,GG,HP,JL,LF],[CJ,EH,FG,GG,HP,JL,LF],[CJ,FD,FG,GG,HP,JL,LF],[ER,FG,GG,HP,JL,KI,LF,LR],[AT,FG,HP,IV,JL,KI,LF],[DA,EV,FG,GG,HP,JL,KI,LF],[FD,FG,GG,JL,KI,LA,LF],[FF,FG,GG,HP,JL,KI,LF],[FF,GG,HP,JL,KI,LF],[EX,FG,GG,HP,JL,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l7_2 : LevelN true n66_T 7 n66_d7_2 :=
  levelStep_fast (nl := 90) (nx := n66_x6) (hintZip n66_h 3015 (hintWords 32 102 [0x4037fe610042b8be0ffc1f07fe007c5fffcdf32af710bea10b628084e2b8bf7fdea429151561bd8a101404283df5aa04883c4f808108403f0a82a30c6a50439,0x3defad75f784bff39fe73edfb7fffb75fd7fffffdbfd7e01806100ff8168601f860185836806100fc61fb430f87f50d6016b42217c4210bfff8000f83e0ffc42,0x1ff800200800e7c1ff805f17ffff804207fffc82dcfd81e10802f7ab5f5400afacbb7963f2fc25ffcbf7d7e12ebe5d7cbf097e5f975aafdbdf84000ab5ad575,0x210fc36088200fc3f0802f087e108461084201ac00001a0003e0003fb06800a5a8006e94000000501fa001f060020004000002008020005ffffe010802e03ff,0x17eb5fae35a897fb2edb58c0b0097f8aebf5aeabaad718ae3f58001010200841f0802100431087e1b0401007e1f84010043f0842108422107e40b42118820,0x6007ffff880017ffff834318c03d000318841f903f084600843f0d8220803f0fc200bc21d0421184210804200855dd7f50005512e355880b009755d57fdefe2,0x341203e1004011067f1800010842fffffffc43f8e3ffffe388fe318eaa18f43180420085ffffe200043183430080000c0300c00b0ec01880000c1f00c1f18060,0x1a10ec36f8421786c1f8401f87e1006a108430084210a90030942b583620c43267ee338c0028483fd48a8a22adac4b05bf00622156b1fe5014059ff9ff126be1,0x1f37fffffcc0bdc1f003e63319f630df37d9ff804201bff302f707c00f98cc632ff67ccc333e1084260a021618212048149821738214054108421087ff0d881,0x3ffffc02103f207c1cff0000fff80ffe1b06561d7430849fffdefffc21c0018ffc00eda81a77a1fd29fc629ffd01bd8000f87ff087f9f84010fc010ea39f8042,0x42f8002ffc00f83e0e0bfffffe01081ff83e0e7f8000bffe7fffb7edfe7fffb5bffe1021f86df08bff17fe210be2e73fff885f0005ffffe007c1f0705ffe7ff,0x2611002f0bc22784020fc2f0802f087010cc3f001e00000f07c02801e0f81ef00802001e0009ef7bc02781f80039c10800159f6fd816103f6002d6fd9f6173ff,0x3e200042058000000200800b06c008b80f8020f840208801f86c110401f87e1004410fc21e0402100429fe7f9801f1004000000f826004c3f0045307c0107c20,0x23bdef718420f7ffef7c6b5ad62fdbf0f13f0f7bdf17d5e213f117c62109000001e000420c001200296a0012f8296a000007e8007fe0a000007c001580217ed6,0x3ffb7ec01080217dff7fc0078063f8062181e0f81ef7e1f8780027bdef7e00018c6300c6000000783e018003000607805fd8bfffbfeffbfefaeebba8ab17ffef,0xa03f4003e0c00035800007c0000000e8014b5000dd28000280fd00007c1fc004217fff1080207fff003e0f8382ffffff880217c5f073fc07c1ff8002fff9f,0x14b529fa7e80a6c14b50000001406e96b529db7c00fd3ffa037b05a96a52d6a4ad6a5294052d4b52d400d600001f0001f0000007f6090014b500096c14b5000,0x220803f0d4200d421f84218843f0d82f0803f0fc200d421f84211842108843107e40fc210fc6110401087e1b0441007e1f84017843f0842308421b02d4a76dd,0x4003def7bc407c6a08fc1803c0210042aeebfa8002a82a000000a82a006c3b0045107c0104420a86a00fc3b088200fc3508035087e10c422107640fc21afc3b,0x3e098013fec1f14c1f07c1ff8260a800fdbfef0005f7bfe0abc0fc0013f80420085f7fdff001f5054000000f07c00dff60f8a00783e07bc1505400fbf6f,0x200bc21d0421184210d400100000541500a20f83e08fc150540010002fd6bf056a0ffc008fc4200056fdab605aa0fd800b5bf6fd802100429fe7f9801fa82a0,0x210bc211d821f84019fc21ffc21006a118421f84210840010842fffffffc43f8e3ffffe388e5f18c751e8631083f207e108c20f8401f84210fc360bc200fc3f,0x2a10c82108c210873615840002c210ad6cffffffc00a8a22ad4408c6a0b585105ac197c01fc455fd63fcbc2f0fe39fe7ff886c40fc210fea1086c1f87e10d7e1,0x3ffcfed6ffff6cdbffcfc36207e10ec21b07e1085e108ac10fc200cfe10ffe10803508c210c02108422106c40fc21106c107c200fc21085e1b05e1007e1f8401,0x1fa5296a02d4d829fb52d6a5ad4fe7f9deffffe7e007ffffffffffc1bd839ff83e0ffed6ffff9b5b36fdbfffffffdefe007fffffc1bd83ff07c1cffffffe6d6,0x161084210844000bfffef7ffec42b585fffffb07c1cdfffffef7fd8bff16ffb0001605ad6dfff40500000280dd3e007e9ffd01bd8256b5294a0296a5a96a77b6,0x218042b087e1f867f087ff085615842108421f8481204840c0215843f0fc3f0fc2b0ac210842108481204840843f204215042b085413048120526085ce08501,0x8421084085677103f2008002104f9364210846b484fd4844210402084fa02808c19f84210fc3f087e10fc211fc219fc21ffc21587e108421084840908109081,0x420982709c2a0a82609024098270fc2a084210842a098240902609c3f0a8210842809828090260b8280a8210842109c873c4e48909f21c8421c8489082f9164,0x1085480a8240a0260b8280a821084210a886228c6510c72294a510ea228ea328260c481]) (hintWords 512 56 [0x5f878781e2f8783c2914c88aa552c964b2552a954aa552a954aa552a954aa55148a4aa5f2f97c9a5f2f97cae4e2717cae5f2797cae5f0f0783c1e0994ca624,0x178789a4d0f0a4521e8bc503c4d269349b23268bc52530f0783c4d2687852291a8785e29298d49e2f1494c6a5c60142463c5f97c784d1e0f09a5f2f93c9e3c,0x281414ac41793e4ec30f4983c4e271389c572b9383c1e2f8789c4e2b95c3c1e270783c1e0f0a4a6241209048241249027252cb083c5c2e170b8c2920791104,0x27918aea6950783c1e0f29a50460f0789e1e0f2989aa626a994c4d269a14ca6269348a56340bd4c2f1d1349a3a46295191c8d99652a6942994d1c2b2605e2f,0x2994cac5329cb0acc52994ca6532994ca65317caca05053140a04d268789a501a8a4522914cac52291494ca653298783c4d269809a4d23118c07d28140fa57,0x268789a35178a4a635969b23c2f1494c6a502815a505028304c6c0284b96a505acb4be3b1d9809a4d83180c07d28140fb2c3015e0a602b984be1e0f0783c53,0x3198cc6c297879110817cb89a4d1a8bc52532695cae4d2695e0e572815c3c1e148a4522963b1c52c7148a45e2914b1ca6532994d048229879041e268789a35,0x281f4af320f15c3c1e0f1803c1e0f0783c1e0f0783ccb0f078524d299349a351494d6a531494c5331654816b0a3399a5ec98f958ad09980a49a531ab083c63,0x3e9d19c7c9b95cae582c1826d0c3e0783c502fca8a050284d43ccb0f07a161e0f4d0fa1e28134a01e3e95c3d330f15c3c1e0f0783c1e0f17c763b0f078fa50,0x180c34da6351216646774d340fc6f4d1b8b2753f33d346e2c9d644cf4d1b8eb223e934a138])) n66_cfg n66_l6 n66_len6 rfl (by decide +kernel)
def n66_d7_3 := [[T,FD,FG,GG,JL,KI,LF],[CY,FG,GG,HP,KI,LF,LS],[FD,FG,GG,HP,JU,KI,LF],[CY,FD,FG,GG,HP,JL,KI,LF],[CY,FD,FG,GG,HP,KI,LF],[CY,FG,GG,HP,KI,LF],[X,FD,FG,GG,HP,JL,KI,LF],[G,FD,FG,GG,HP,JL,KI],[EQ,FG,GG,HP,JL,KI,LF,LS],[EO,FG,GG,HP,JL,KI,LF],[DX,FG,GG,HP,JL,KI,LF],[DY,FG,GG,HP,JL,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l7_3 : LevelN true n66_T 7 n66_d7_3 :=
  levelStep_fast (nl := 90) (nx := n66_x6) (hintZip n66_h 404 (hintWords 32 102 [0x27084e10b821ffc212048149c2e09c2108421098df21886398c63fcff0983fffce50983f318c6318c637fe4fa09f4109f213e840fe4210842108421ffa27c9f,0xa108421318c6219244a4c949826484264848408421084c120427084a10fcc10902409427084210843ffffe60b827ffcc1304e1623e7305c739081084210fc24,0x21084a12854151be7f9cffce7e7c9ffff9bff31ff9fffeef9fff31bec631064198cfb3e63383f09be1690c4398df234e4984c19903398661984a130481204a1,0x215042b1a82130424090260b8280ac2108421084210a821085435042608481204c10b8a10a02a08421084210842a0856a0982409026085c50850158421]) (hintWords 512 56 [0x964f2592c96d90992c964b2592c964b6c12c96a82584cb2976b12c96249c92c96246a939aa241209060301212c9e24921a97625350904824])) n66_cfg n66_l6 n66_len6 rfl (by decide +kernel)
def n66_d7 : List (List Nat) := ((n66_d7_0 ++ n66_d7_1) ++ (n66_d7_2 ++ n66_d7_3))
theorem n66_l7 : LevelN true n66_T 7 n66_d7 := (LevelN_append (LevelN_append n66_l7_0 n66_l7_1) (LevelN_append n66_l7_2 n66_l7_3))
def n66_x7 := toC16 n66_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len7 : 204 = n66_d7.length := by decide +kernel
def n66_d8_0 := [[BA,FG,GG,HP,JL,KI,LF],[R,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,LA,LF],[BH,FG,GG,HP,JL,KI,LF],[S,FG,GG,HP,JL,KI,LF],[FG,GG,HI,HP,JL,KI,LA,LF],[T,FG,GG,HI,HP,JL,KI,LF],[FG,GG,HP,IA,JL,KI,LF],[FG,GG,GU,HP,KI,LF],[FG,GG,HP,JL,KI,KL,LF],[FG,GG,HP,JL,KI,LF,LM],[BV,DW,FG,GG,HP,JL,KI,LF],[BA,BV,FG,GG,HP,JL,KI,LF],[BV,EP,FG,GG,HP,JL,KI,LF],[R,BV,FG,GG,HP,JL,KI,LF],[BV,FG,HP,JL,KI,KW,LF],[BV,FG,HP,JL,KW,LF],[BV,FG,GG,HN,HP,JL,KI,LF],[BV,FG,GG,HP,JL,KI,LA,LF],[T,BV,FG,GG,HP,JL,KI,LF],[BL,BV,FG,GG,HP,JL,KI,LF],[BV,FG,GG,HP,JL,KI,LF,LS],[BV,FG,GG,HP,JL,KI,LF,LU],[H,BV,FG,GG,HP,JL,KI,LF],[FG,GG,HB,HP,JL,KI,LF],[DJ,FG,GG,HP,KI,LF],[FG,GG,HP,JL,KI,KP,LF],[DW,EP,FG,GG,HP,JL,KI,LF],[DW,FG,GG,IW,JL,KI,LF],[DW,FG,GG,HP,JL,KW,LF],[CJ,DW,FG,GG,HP,JL,KI,LF],[CJ,DW,FG,GG,HP,JL,LF],[DW,FG,GG,HP,JL,KI,LF,LR],[DW,FG,GG,JL,KI,LA,LF],[H,DW,FG,GG,HP,JL,KI,LF],[CE,FG,GG,HP,JL,KI,LF],[FG,GG,HP,IQ,JL,KI,KW,LF],[FG,GG,HP,IQ,JL,KW,LF],[CJ,FG,GG,HP,IQ,JL,LF],[FG,GG,HP,IL,JL,KI,LF],[U,FG,GG,HP,JL,KI,LF],[FG,GG,GP,HP,JL,KI,LF],[FG,GG,HP,IC,JL,KI,LF],[FG,GG,HP,JL,KI,KK,LF],[M,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LK],[B,FG,GG,HP,JL,KI,LF],[BA,EK,FG,GG,HP,JL,KI,LF],[R,BA,FG,GG,HP,JL,KI,LF],[BA,FG,GG,IW,JL,KI,LF],[BA,CB,FG,GG,JL,KI,LF],[BA,FG,GG,HP,JL,KI,KW,LF],[BA,FG,GG,HP,JL,KW,LF],[BA,CJ,FG,GG,HP,JL,LF],[BA,FG,GG,JL,KI,LA,LF],[T,BA,FG,GG,JL,KI,LF],[X,BA,FG,GG,HP,JL,KI,LF],[FG,GG,GT,HP,JL,KI,LF],[FG,GG,HP,JL,KI,KN,LF],[CU,FG,GG,HP,JL,KW,LF],[CJ,CU,FG,GG,HP,JL,LF],[FG,GG,HP,IM,JL,KI,LF],[FG,GG,HP,JL,KI,KQ,LF],[Q,FG,GG,HP,JL,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l8_0 : LevelN true n66_T 8 n66_d8_0 :=
  levelStep_fast (nl := 204) (nx := n66_x7) (hintZip n66_h 6268 (hintWords 32 102 [0x1442b88a42904d20ea429c87290a0dc31206220942e0c5013a8280a0280a0280a03ffa0a818421086e860588385a83844838528705c8484a540c270c42308c61,0x857104210882110ae717e1e060408841285c110441284a1114852082509425094210843f1302c1082529125705ce48462384e21846110601185a20a882228ae,0x6b51cea72d2a7292b59ceb5096752ce759d635886b52d4b50c0a8ac6a3a86b8ac0202c0300d6a52d57ba8ab3a8aafad6212ce739d675284b1800311044715c5,0x10e52141006200c401004018a027505014050140501404a80950108421ba181620e16a0e1120e14a1c1721212950309c3108c230942509c275316c55d6a58963,0x4008020080200942509401294250942009421804300fc0c0b002094a0481c170121180e1380611844180461684a128441502ea515ca015c052148569075214e,0x3104408400ae002200010042ae0515683a825523eb0ac00580e06acea0284b0002008000020280c0001800080802038ae280ae00802000000140e000200c001,0xea02af75035a01ce73940351558000ea5600300068f8108422e8fa0085a0e86a3484206840008021084210047d194010543908468282a105420614050008508,0x273497e5f97e5697e5fa4a5497059a817528e7500e701d4c5315751d4201d4d0254e039490294a5280a0280a01cea50c0a88220fea20000601c403515430440a,0x400701fe106028064e10020101f07c00003e4810a4190a4c108221304812040104481004fb7edfffff6ffedfa7e96a5a9ffd3ffa7f3fcfedfcfffffe7f9fe69,0x32c330ccce739fff39c9bff35ef7b958c330d8631863619ffffe6ffcd7bdef9ce7221308c17c8220882113ffffdc4489c24908211040100e4180e01908001040,0x37090240fca10fdc108d010e0010842108c2138438084610b18613186619ac630c6fb1c649986498c631be6f98ec619861b2ec330ccbdef735ee6cb1866186c,0x3e8084ea08421087e1c8481204a1704a1c0421f84210846108c21f84270848403821f90210e021080210843df843fc8424090382843f704200e0210fc210843f,0x210fc39090250b820080380843f084210c83f0b4810e0810b4a10fdc10ac200842108c2110438085a10908e7043f204210042108421506e120481f94213b821,0x304ffda40689a0139c2043f2048108421087e1f860408444087e5087ee08441d04210860180481285c1006018042180421085a108c218042208421f902109021,0x3e4fffa4c601fc7fff003ff263fffe09f07c000001f27c1f07c9807c102409f2c08507c9827c9827c90240802409ff93f824a58010a0691b827c98249bf27dbf,0x1040206827c81c108340508213bfffffdee3f8fe3f8efffdfffffc7ff8c7f1dfe3f8fff18c631fc7f1ffff1dfe3f897ffffe31fc7f18ffff8ff7b807fe0fffbf,0x3e000025090808000a05d58580ea09d40fac2b0017f680073800b5296000c042101f264842148e2008427c8026081f90012048102104f92e4210846b484f9c84,0x8438480f90002001f0008402100f82e05800bfb400f9c004000842060f8320000a07008408001080a1d04030234000c28882200000570011210802000100400,0x18a8ffe192be661b2ad085af9be739fe61a9438fc6320084213e4000842289721084235a421ce422c8a2008427c9921085238802602427c04084840882439082,0x1e7fffe14250f210e4b9f6182c3725c0fcc6fb4426fcdffffff30af71421ce001c2448e2b8b9fc6310641f880200c63ffc631c44a12fe21fe471f8f1fc3141,0x3e108c39210800109f200042125f2118621084211a6213ff211640100421384210a47100401301213e020424207e123084c108c09084e7384c91c57162088001,0x3001080300c0000003183e307c0c0b0030b403088030a40e0b8090940308c030802008c030fc4300401004600806118c380e020088380e02008c2509c2508c21,0x17f2408521c8527c841109f2409022c8220c80209a26fc7f188621fc7f1fda3f886318c65f97e5115a5f9465c147f4fd2d4893f1a7ff48d33495254880207f1f,0x3ee0856108421084e108c21f84230844261182f90441106327ffffb88913849210422096259c8559d632106b58c82589601807c20c0200c9c20040200601ac00,0x2108463187f718c200802318c3f38c6118c030842309c612116e08421804212042158421f86e1404a170468087eb084210842194821ffc2169021f902169421,0x6110061fcc63187ff18c6118c1d18c230fc6308c3118440100f73e0023800300c03008000386e00c0100460187e2180200802318301b840110701384a309401,0x9c21061200420085fc7f020004300c001804000c60f8c00187e008860f802018460187e3180380e022104020e03808c0308f030fc21187b218c61fe46318440,0x830888221042210645fc8b22f44088800ac040902422c929109fc908d210640f0841902d9909ff908b200802109f25c810948e20d0427d644008142023091a4,0x6bf8d600802008023584600c0300c03008d6308e030842194863187f918c61fcc63187ff18c6118d6308c2308c31187e4f9304f906b27d6418801210230b49c,0x82110472008021ce408404011c0014080200005c0000461003e0000080a020002fd001860b0c018032b80cc300000001f3001ff80c00000005c1fc7fe358d63,0x10a1011848c213e4230243aceb1104418d67b9fee59dc759047200601fd601017f20040200601c0972156429c842109021c83200821089fb88441096221082,0x2ff034020080d024ae039c900c0701c03014a018ca02970011084211770008058084592572118621084211a6213ff211640100421044210a471068213eb22024,0x3f000c1c80eb540910789f00001000a10f82e0715c5015c0380e000000281c000c0388220ffe20001c0280e038005b970081405294a089cb8014a02807f8b00c,0x1f8789f87bdef18de37c6a3c0df88be2355ee217d4216c5018dc5717effbff987ca2408022811f1422078842109f20427f84d48522a3a8e02dec5080a0310def,0x3ed80fff1c61087ff017f62fffeffbfeffbe2fcee2f96e2f1084ffc66ffbe2f9bea3a8ea3a8dfffbe31ac763dec70841efffdeffc6311be2fec4631d47518dfb,0x1262a4a9498a5294a5297ffffe1fcfe1f97e7fffe1f9ffe3f8fffffe11fc47f1fffffc603fc3e318c631ffff87ffff8c7f1fe1f1c07f87c70ffe1fffff0837f0,0x45294a2134c669926718c9324ce324cc324ce4a4ce4a4c9498e631ce739d264b926499c972526998d39ce739ccc949926725c949a739cca6314a52952649526,0x42715c5715c5388e239c47388ae717f7bfe02108422b9c511ce22dcbf29445288a5294b0394422c0b0f898260842294a92b9ce724a311ce738c431085010c4d,0x1074010041fe889d1f4302c47c2d40822434294382e4242341c2540c20b86e00c4018802008028384e009ce14050140501405014050128461286210fc2188442,0x109498e8320e83a1264a1274a1284b91f49d0944cc69ce739ce669a529325034cd2942273420c82a0a82a0a9424c94150542508421082a0bf05c07b9f00f9c07,0x1034150341c8839d0741d1fbdffa20d0240c9a2084227ce78a0e742088215034151a420444688822088421082208d319a6498e6324c931cc9430c941d2941d29,0x4209c2709c2a0a8370902409c270fc2a084210dd4c0b147088e449dc171d2139d4309c3108c3f3844861188f90572084439c87b9fee2250e4248411c8741d07,0x18a42be8ba90a429195310c40d4a31959d4739898e73650aba9054310c47d086191f523e8d20e832108423288a882228e7510e72294a510ea228ea3a8370c481,0xe13a83f5058609024098270fc2a084210b18a691811118149981719213b1430b0310b03f6058c5094c4310d528c65394943109528c651cc731d0c4310341d48,0x2e090240a02e4042e50421084210fc26090240a4c10b8a109421084210a4217042e085210a8862298631d4431c8a52944d1cea228ea328260c4818c42609c31,0x213846118c24239c108424084220843f0fc3020422204250b825084210842a0dc280942e0c10109d410842108427084610c02138424214a108421094250842a,0x23142af7528e751ce73a94a52b433a86a70dca1a8370c6310ff51884e1384f11a8370e83a09c2708ca309543084210a8e1ba82709c27384e70f467504aa18467,0x7a0101a1900015c5a3dcf8388fa886e18c431106213850140501405014042108628ba05f444488b90e3a0e7187e82a028887280a0280a221fa0230842308c61,0x42fa842d8b410b8ae2d455d2be241c4a457e21c45518a3bd909a244240fe22aeab140501d044100a00213f1cffe241c011010710640888411085100671fcc50,0x2a3afc71a8e3b0ef61d463f886b10c4750feb118701d870110701a84781c6a3087e10c432dc439dc43f8882214433ac43facc318d461fc6a1887a3a84630aaf7,0x61807e1807e11c070f8c210843a27c9a27c9a1923f247510908197e21cfe219fe21ffe61843e30c43108c23185a4887446845fd8bffaeeb8a8ab8a8ea3afc71,0x2ea89d4751e241444439ce7512e4394e42a8e421084390e48120451c97512473a88551c8d3908721c8721c8721c82393fffffe3f8fff1c7e3887e1887e188c31,0x7f113e338d044110441104411044111a27d046a0886910441104410634691741ce7d390e3a07f4686847d05422104294a5288221f4751cea71d4e51c8739157,0xa018ca50140329c85290472974211ca529fe631c4711cc5298a599ff329d45ba9c5213e82a8ea2a025c0428404e12a506fa0a909844110f73fc82393e3b8f44,0x1c5015c01806000000281c0f8183600636806010060481ce701251806018060f806018c60183e2180050380528c0000c05280b82e002280a5294181946029700,0x1c572d257392b594ae2ac4b12ceb1aceb1ad635ac6b2adcb00c0382c601006b82c0202c0e0156002cb02fcab108a56acab114ab294a55c04512ca000c40101c5,0x60783e07bc0300c007e1f813c00109ef7bc7818de303f0000c7218c1918c0200c0200c1378c1f78c03183a318060f8c60182237884c5b05f5884b141652adc5,0x3e380c7f1afe000e431af231ae7f1afff1ac6358c0358c035c07f82e0bfafeb5ad6b188105fd635b57058d601080217dff7fc0078c030000003c1f00063f8062,0x1474a9ca4a52952a77545b38c669739317394e50dd13a8ea9a9c5515c573925715252b945539c57294e715c577ffff8d635fd7f58060183e0fac005fe1f87fff,0x12e727f3e4da4739ce191a4988444b9c914c53290a4291c4291c42388471124290a4290a429157ba949729c9725ca6298aba9ca139ca6b92a739ca4a54a52947,0x81204c1484a1284210865f49921fb126485c9225261a5213a52118521985212a42e7308c7348220889491c9725c44a5ce490894b92410842391ce7386420844,0x44310c6318864904630882110c949a61306640ce613052198661284c1]) (hintWords 512 56 [0x2713c9e4f279389c0e0f1349a1e0f1349a1e073bc1c2d77039daec07039d6ea74ba01c490d069cee60d068341a1a039cae471b884a2411b841ce00f0383018,0x2d96c345a0d168a4fa7cbe1eef62dbd46af4799489e4f1a8d5cc351a96de81e27b949af3290509e59793902a520a055e2522886828247186c9e4e273c09e4e,0xa3b0a4f685890b2148542611070d0683454834160903810683456808d46a35793c46a35784006a35738686a351a8d46ae21abfdfcfd29169f8fb2d16cb652,0x70541c0e0a86c2a670d86c1d100a3f01c4e2743c285a7d968ba0e073bcba4e27138ba6686419f50e3304c481412199dc6b3584df25286c31f02476934a4f7,0x271dcec773b1e2241a2c9dcee768d4649e592c8923067361b22e6c8b3c4e7110d13621163886849152793e2859700383c4d268783ce08a0382a0e89c4a226d,0x379bcde7e379bce874379d4ea6f379bcfc7e379be44563d94ca65329c849a532994ca71f0994ca61e0f480b31e2ec7e3c0e071389d1d8e1de37193cc5e264e,0x993c2a1327861c00e0f0783c4d3f974ba8007038281e0f0781c75379d4de6f3a1bce86f2c9bcde6f3f1f8de753a9bcfc74379d4ea6f379bcde74379bcde6f,0x9286c9e150c1f8e87e481f8fc7e401f8e87e3a1f8fc743f1f8e8743f164fc7e94ca117274020246f2931346a130ac95001e0f490b2150c06e461e278390218,0xe10838ea6f3a9bcde753a9bcde6f379bcde6f379bcde59379bcde753794ca65329958a64d950383c0e09ca81c5d0a9652090])) n66_cfg n66_l7 n66_len7 rfl (by decide +kernel)
def n66_d8_1 := [[FG,GG,HP,JL,KI,LF,LO],[R,EK,FG,GG,HP,JL,KI,LF],[EK,FG,GG,HP,JL,KI,LA,LF],[EK,FG,GG,HP,JL,KI,LF,LS],[EK,FG,GG,HP,JL,KI,LF,LU],[FG,GG,HP,ID,JL,KI,LF],[FG,GG,ID,JL,KI,LF],[EG,FG,GG,JL,KI,LF],[FG,GG,HP,JL,KI,KO,LF],[BI,CX,FG,GG,HP,KI,LF],[CX,FG,GG,HP,JL,KI,LA,LF],[FG,GG,HF,HP,JL,KI,LF],[FG,GG,HP,IO,JL,KI,LF],[DB,FG,GG,HP,JL,KI,LF],[CB,EP,FG,GG,HP,JL,KI,LF],[EP,FG,GG,HP,JL,KW,LF],[FG,GG,HP,IW,JL,KI,KR,LF],[FG,GG,HP,JL,KR,KW,LF],[CJ,FG,GG,HP,JL,KR,LF],[CK,FG,GG,HP,JL,KI,LF],[BM,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JE,JL,KI,LF],[FG,GG,GI,HP,JL,KI,LF],[FG,GG,HP,HT,JL,KI,LF],[FG,GG,HP,JD,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LI],[A,FG,GG,HP,JL,KI,LF],[R,FG,GG,HP,IW,JL,KI,LF],[R,FG,GG,HP,JL,KW,LF],[R,CJ,FG,GG,HP,JL,LF],[R,FG,GG,HP,JL,KI,LF,LR],[R,BI,FG,GG,HP,JL,KI,LF],[R,FG,GG,HP,JL,KI,LF,LS],[G,R,FG,GG,HP,JL,KI,LF],[FG,GG,GX,HP,JL,KI,LF],[FG,GX,HP,JL,KI,LF],[FG,GG,HP,IG,JL,KI,LF],[FG,GG,IG,JL,KI,LF],[ED,FG,GG,JL,KI,LF],[EL,FG,GG,HP,JL,KI,LF],[CB,DD,FG,GG,HP,JL,KI,LF],[DD,FG,GG,HP,JL,KW,LF],[CB,FG,GG,HP,JL,KI,LF,LQ],[FG,GG,HP,JL,KI,KW,LF,LQ],[FG,GG,HP,JL,KW,LF,LQ],[CJ,FG,GG,HP,JL,LF,LQ],[CO,FG,GG,HP,JL,KI,LF],[T,FG,GG,HP,JL,KI,LF,LQ],[FG,GG,HP,JL,KI,LQ,LS],[BP,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JJ,JL,KI,LF],[AB,FG,GG,HP,JL,KI,LF],[D,CB,FG,GG,HP,JL,KI,LF],[D,FG,GG,HP,JL,KI,KW,LF],[D,FG,GG,HP,JL,KW,LF],[D,CJ,FG,GG,HP,JL,LF],[D,FG,GG,HJ,HP,JL,KI,LF],[D,T,FG,GG,HP,JL,KI,LF],[D,X,FG,GG,HP,JL,KI,LF],[D,G,FG,GG,HP,JL,KI],[EJ,FG,GG,HP,JL,KI,LF],[FG,HP,IW,JL,KI,KW,LF],[FG,HP,IW,JL,KW,LF],[FG,GG,IW,JL,KI,LF,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l8_1 : LevelN true n66_T 8 n66_d8_1 :=
  levelStep_fast (nl := 204) (nx := n66_x7) (hintZip n66_h 6156 (hintWords 32 102 [0x1ac7192661926324c6499c6718ec619861b2ec330ccbdef7339c6fb1866186cfb0cc3332d9e733339c6bcef32b186619cc630c6730ae2b9c62b8a62b8ae2b8ae,0x2b109676ad4a58c0019ce109021084250b82e0b8810b8810942e0b821084210fc26090293042e2843009c21084210a4217042e085210a52613186619ac630c6,0x3ff394c509be60fcc6318ee3192a0b14649832518cc3195a308c630d4a30cdf31cc731be76b8ce37ce4210e43fc270b7e50942d39ce422af75396e4a82e5392b,0x103415074151f422289908669886218c631cc6ffc260b7e50982631bee319260b0c649826318cd308c6308d7370df37cc637c86218c6318c6398c63fcff0983f,0x1c9724ea6218aba0ea120ea6a12a721ca4a0eaba0eaba0ead20ea6a12a721ca4a12942a77545b38c6697393140d4750d1144d4754d08ba148821a82a12541d05,0x1252a4b828fff1ffe310c43fa5df7246318fe528ff7bb5c9725c9724f73dcfa3b52e727f3bcfed9fff34b9c98ccf32dcbf2c0ad494a929cbf2e0b355eea525ca,0x62108424b9c9fcf93688731087368a6214d2e7245314cb02fca5108a5688a5114a2494a9288a22c0b31344d77d3f725c9727e3f8fed1fc434b9c92fcbf288ad,0x1284a069421284a1284a0a941926f98c9324ce4a669325262a5284a1264a126fa5264084c1304d10842134494a5cd4fdc973929739297252e4a442108e2188e2,0xe7fccf36fced41d1039ced3c157babeb6a5483a8e95a16212ced12daa3a8eb1800339da6334e8320e83a26634e739ce7344e6841905415054210841505320c8,0x3e068520705c048460384e01841f0fc01936400fc0d0b40103420d07400b5a18060190038805a180401804a1104a1f843f087e1398df423e7719c6f9ce73a1a8,0x14b52ce75aae05456088160380f158d4750d6b5296abdd4b1096739ce559d4557d6b3a95f5c0008f01c07dbf681ad0681a000000341a07c0c0b01f09640187a2,0x129314a5294a52fcc9330c93352933929325261a5263a5261a5269a5262a5262a52652c4b51cea59ceb3a98b62aeb2ac6b3adab4a9cb7292b55d6752ceb5adab,0x16b40160589725fd645ac855b961081615942d0ac6b4456b1850d319a649be6335264a4df31bed6b5a93274934cc69ce739ce669a52934e73994c6294a5298a9,0x206841a0e801806012c025005a1804018043f087e197f21cfe41c48136fc3f6cc230443100c230ca4d0fc23684420af4bd2c0b0ac285ad010fd775a11359d68,0x3ffd7ce4515032a14320c82110ae7145a3894050c40fff4200c03d084212108d204000040d208826840ffc1297dbf6fc006e81a000000341a003e1f802d681a0,0x3effbe6f13e6f10842108421086f13c627ffefff39fe7c5017c5c10de27f44313dfffbde21084213f0ff89e213c5810a4f7bdef789e27e38fe7157128423ccf3,0x21f193fffff9ce73841fe1f193ffffc5ad0be4f91ad27c9f27c9f27c9f2409024204f93e411204108502109020842108427e4427c8437884213fa210beffbfef,0xa42909c21304290a4010a429485013fc6119cf906417082249bc224ae239c920c0721c03214a0190a42930487f2487e44ffffff927f87e64d0b428907f,0x10441104410a8415084110412184620e41a0e4120e44a1c4721242950341c8240c834150541d022088e2b8a42b89f07c040008503800e039c2081f1700403805,0x273990c949924725c9492739cca4310842112621524490a429124290a4290a451044515ca215c452148209075214e4394855eea89042110ae7144851d4841104,0x100401004420c0300c001808300c0200c0250b4250c0218043008886218c6311267248e3248c3248e2248e2248949be630882110c949924725c94926634e64,0x157ba842108e739ca73a8aa11ce7528478421010040fe3ff00840f83e000000c03e0f8181603e193600104b000c290382e0242301c2700c20080300083f17001,0xa62a529324c549529314a5294a52a842528e751ce739d4c5314251d42395433a54e3b9493a94a528473a8ea3a8e73a957baa021084239ce711c6a3a8673a947,0x3e615ee284210118cd324df3192930926f99266192672526125264a4df3184210849327e9324c349d2934cc69ce739ce669a529324c34cd2934e73994c6294a5,0x4c619866b04c330cc7192661926f98cc31be6118ec619861b2ec330cc1084230ae6cb1866186c630c6e32101645037fe615ee22b18661a0c630c683202140df,0x300184310c6318861118633082110c2119813078408841307e110441604c120481307e11044108421630c261126605c64846c604ec60461607816064c0b186,0x4510c331083f14c231082210c2310441ff041186420fffaf9042215ce28b42d043a10842108411041a100a12842150aea10a673cc6311d413a8431840a50060,0x230f03008c2d68610208421085ffffe21084210842108421085fe07fc08a02ffc3ff844208841f8601114412884180601104410fc21e064210722107a210841,0xdfe70dff9817b806000c00fb7edd0b4268b42e0781687e1107418060168601106010842181204691a41120410841290a40c21c0c21c0cdbf0c21308c510c043,0xbf290a2214ae284bf084a50a8c6514a9314a7288c3528631606512545114302892a084222088e2b8ba1685fffc3f0f3ffff0a12841fe021f830c161a02e07e6,0xa508825494d081521308422088e2b8bf97c5f1084217c3a0e842d14250ffe2d0850f898a0b14210832508cc30942118e730d4a18c5f1e845114ad114a5114bf,0x5f9640c40b2014a528345014b801403e14b801418e7ca5297f2ffcadf97e5294a5694bf31be52a4c52fcbf37ce7fcff8995ae2c08528845214a22e8a12fc21,0x3e5c171c0700e2b8a02b81a06800000050381f033ec07e4d90060e8b0068120739c049460380e018240ff3e09724d90240fcb00680a0739c0297e0d0340c00a5,0x1434450751d51422e8520485a0a82950741503415074151f420088fdbf6b8ae2b8ae2ebfa9375a695ce2cbff949b2fc9a5738bfd6b05f9645fc0b2694a529745,0xb72c8b02b4a5294a72fcb82c54b12d457296572cea6218aba0eb1a0eb6a12a721ca4a0eaba0eaba0ebd20eb6a0aa721ca2a0a542ae05456088160700b140d47,0x4d715c5715c590fe39347f10cae714bf2c8a22b4a5294b828f43d0c4310cae7146318f4528ff7bb5c5715c5714f73dcfa3b4ae71657bc64d8fe4d2b9c589cf1,0x1264a4df31bed6b5a64a4d331a739ce739992934e73994c6294a52a4c92a4c5294a5294ae324cc324ce4a4ce4a4c9499c9499c9499c9499c9498a9498a94984d,0x3a390240fe240180427a348fac080210b4210847d1742d1341d0342111421030211f021084491f4110b4150e4210042108415081a111420a8434c669926718ce,0x1ff8252fbfeff800fd034000000783e007f9f071ad03c1f03de0d034003fef93f000630f7bde0d3c0fc0018e4bf9067f207e409bfe0fbe60f8e40883f190060,0x33083dfbdffff87e088220f83e10822e24216742271421081a108467e847c0840f3945d0842108ba1088a10c4218840d0895d0861908823e8321c8422e842108,0x338cbf0fc3def7bf6fc3f197e730c8a006220c403f0ffd86c9a5f90a02cd802b0a50066d68661f9c26e338df7fdf104012cdd1746ffb87e00183901dad084210,0x330843ff867361673615bf9ce6d6ee7ef9dbf69bff6b3feffbe3b1da361efbbb66dbdff7f7ffeffe7391db36ee479cdad6b661083dfffbdf9def7bce64fcbf36,0x325014b80433fffe7f87e7ffffff8fc7f87c7f97ff9ffffffff301fe1f1c33ffe7fffff3ffe610fc3f0fe610fffffffff0fc3f0841bf87db087ff0fffff87ff0,0xa02b81703000000050380063180ce41907ff90000e7380505c17000ac66410280a529417280a5014191e580633e068040101a0495c073920180e03806063003,0x24847d1f47d06421084651f45c4842ce8437484210342108ffd174210042070fa10845d08469086210c4206844ae8430c845d06439084651f421084640c0398c,0x10341d5140d434150541d0c430c8fb186618cc6210c318c633108f9be6f99976310c4218347fe8bfd0647d0c3198c42199fff39f9bff3651fbfd0c430c867d8c,0xa52954c6294c629c57154c43148569075214e439485318a8c2318c0ae7162851d484310a44110415052a1054211144468629883a9a83a8483a928729c84a98c,0x186324c9338c9330c9339293392932526fdcdf35eedbb4c949926725c949a6634e739ce7332526499c9725269ce73294c6294a52952649526498a92a526294a5,0x18210842108ae717ec67e02108422b9c5108422b19f29445288a5294a2288b02c1a26318c1098c624ae739c928c4711c4310c421404313445294a2134c669926,0x7f0101c193ffbe3fffdf39b86e1ba117086e635c9ff90ce71821bdc25285085884b99cf3444e138d0118003fdc68bb2e18c6ec4044c6318273185738ae7144c,0x3d1d832c87ec364d2fcb36b6421cc9c671bf8ffeffbff7fdfed6213e4c8481fe77bfc21f284a1f870121210fff2c00440cb3219032210442ce4019fff304620,0x3f9b5b1ffe3f8ddadbdff7fdff78cd836b07f9cff21fe439d877b0e719cdb21c0701c07e1c07610fc21c8739b7f2208b390cfff0fff308f710c76308c3fcd839,0x3ffffffffe321f8721f8721f8730843f90c03f0c03f084210e49f27c9f27c9f267f909081843f3ffc3ffcc23fc431f8c230e43908c32c85a4e078468739b5bb9,0xe7ba34721c6820c001fee345d970eb5762025318c6318d7318c621be4319c6c60c1c04c8418c1285085984b318c6418e84a0cc304e6325011980629bf9ffe5f,0x9fc18a6318c6338c427cd7304d8084c5098cd308c6318c231cd337cc5324c66183f319260de5ff92f727ff7422e425cc6bdee6738c4207ff084a50a10b1096d,0xa5367ffce7e5317e535ff7f94a5294c5294c5294a5294ac330c561986619866198c618ac6198661986618ac3198c31d86619862b18c330df630c6298c6310c6,0x2308c830ffe3184611846118701b874409341c04e118c231842308c21f8d8160c61690611106148dc170d2128c6118c61284611846138c2529be535ef7b9ae5,0x15008606806068ea206aa01006000860a8060a8060a881aa834207f7bf8800168021085a07eb5f8f4007c60d56a207c9721ee7c130720c631906320c63f8c63,0x75f8ebf1fea3fd475f8ebf1fea3ef47ddefbf10bffad7e3fd6bf18ff5afc60108021085b0085a00c60aeebfa8002a8042ad74007c7a00c401801f10c1215403,0xea1a9571a95a19d4350d4339c6a51c6357fea8c623fea3119c6719e2339d4af9faafdfead6b5a39ce71a9431c62317f62ff6bbaf6a2afebf1fea395475f8ff5,0x18d47528eaffd473a8ea3a8fff9d4739ce750d4a91c6a]) (hintWords 512 56 [0x725c369126cb01c15268381c130d83826954a84c1c15070542a150a8541c0e40201000e0d86d289326938ba4e2686d24924906e564b490383691268381c0e,0x379bcde752994ca6532694ca61e2b07a5c53298783c4f0f265332d27964b2592793de6982793c9a4d4c0909e0e070381ce08a964b20e072609e4f4c0502814,0x278789c4e271389c4e271381c0e071349a4d1188e604d0703a5e0e2904e5c0e071bcde75379d4de59379bcde6f379d4ea6f379bcde753a9bcde6f379bcde6f,0x5013d404d268381c4e4fa789a4d2e93c3c1e2ea753a24980789e5d0f0783c1e4e4c5384f278381c4e27164b2592c8789a4d0f07a624d269349a1e7a1365e1e,0xf0783ca350cde6c4f2994ca6532793ca64f2793d304d26cd6690050892644f070389f352793e68130993c9e4f2793e01332784c260e278389e4f804c89e1e,0x4d269346f3a9d4de743a1bcde9a379bcde6f379d0de6f37a69349a4d1bcea75379d0e86f37cfc9a4d2994ca73e9e94ca73c2994e773a07038b25329ce6701e,0x120783c1e071382a4e542a14e4f53aa13aa24eaa150a75384d3a9d25a889e6a9cd02793807268b26f4d268de754d268de744d268e8744d268e86f3a9d4de9a,0x27ab09e7427a6958592cab0e87428140a050a250ca04f55940a0562b1409a4d280d41c0e281409ea954d089e4f558783c4f09958b259278783ca351aa95341,0xd0d691238b2c09e15582c0341aa399d2b48a38389cae56ab49cad5686c9ea92e964d46a27d09534612515589a4d2b0e89a4d1d0e8ac3a26958744d2b0e89a,0x2e974ba5d2e9754da9ae97552a886aa14fa72dc3472a6d32961a0d52a921a])) n66_cfg n66_l7 n66_len7 rfl (by decide +kernel)
def n66_d8_2 := [[FG,GG,HP,JL,KI,LB,LF],[V,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LT],[F,FG,GG,HP,JL,KI,LF],[DT,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,KM,LF],[CB,FG,GG,JL,KI,LF,LS],[H,CB,FG,GG,HP,JL,KI,LF],[ET,FG,GG,HP,JL,KI,KW,LF],[ET,FG,GG,HP,JL,KI,LF],[DE,FG,GG,HP,JL,KI,KW,LF],[CJ,FG,HP,JL,KW,LF],[FG,HP,JL,KI,KW,LF,LR],[FG,GG,HN,HP,JL,KW,LF],[FG,GG,HP,JL,KW,LA,LF],[T,FG,GG,HP,JL,KW,LF],[BL,FG,GG,HP,JL,KW,LF],[BN,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,KW,LF,LS],[FG,GG,HP,JL,KW,LF,LU],[H,FG,GG,HP,JL,KW,LF],[FG,GG,HP,JL,KI,KS,KW],[FG,GG,HP,JL,KI,LF,LV],[I,FG,GG,HP,JL,KI,KW,LF],[I,FG,GG,HP,JL,KI,KW],[I,FG,GG,HP,JL,KI,LF],[I,FG,GG,HP,JL,KI],[ET,FG,GG,HP,JL,KW,LF],[FG,GG,HP,JL,KW,KY,LF],[N,FG,GG,HP,JL,KW,LF],[DE,FG,GG,HP,JL,KW,LF],[FG,HP,JL,KW,LF,LR],[FG,GG,HO,HP,JL,KW,LF],[FG,GG,HP,JL,KW,LB,LF],[O,FG,GG,HP,JL,KW,LF],[BN,FG,GG,HP,JL,KW,LF],[FG,GG,HP,JL,KW,LF,LS],[FG,GG,HP,JL,KS,KW],[FG,GG,HP,JL,KW,LF,LV],[I,FG,GG,HP,JL,KW,LF],[I,FG,GG,HP,JL,KW],[DR,FG,GG,HP,JL,KI,LF],[FG,GG,HP,IB,JL,KI,LF],[CJ,FG,GG,HP,JL,LA,LF],[T,CJ,FG,GG,HP,JL,LF],[CJ,FG,FU,GG,HP,JL,LF],[CJ,DR,FG,GG,HP,JL,LF],[CJ,FG,GG,HP,IB,JL,LF],[CJ,FG,FX,GG,HP,JL,LF],[CJ,FG,GG,HP,JL,LF,LS],[T,FG,GG,HP,JL,KI,LF,LR],[BD,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,KZ,LF],[G,FG,GG,HJ,HP,KI,LF],[BC,FG,GG,HP,JL,KI,LF],[FG,GG,HP,IV,JL,KI,LF],[FG,HP,IV,JL,KI,LF],[EV,FG,GG,HP,JL,KI,LA,LF],[EV,FG,GG,HP,JL,KI,LF],[DG,FG,GG,HP,JL,KI,LA,LF],[CL,FG,GG,HP,JL,KI,LF],[FG,GG,JL,KI,LA,LF,LS],[FG,GG,HP,JG,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l8_2 : LevelN true n66_T 8 n66_d8_2 :=
  levelStep_fast (nl := 204) (nx := n66_x7) (hintZip n66_h 6829 (hintWords 32 102 [0x14a00943181473abe771d2a72be749c073814251d4a39d4a181430280a0286051e20880020000300c0a50157babe729cea2abe7f9c02100e739c075284018003,0x3000601800300c6000c0000c0300000fdeff00840f9cff068631806000fe060d8018ce30240e1b80918c0300c0300c0300c03068051940319d5f61d4c54ae7,0xc953149328c6500c7330ea5294a50140501466440a319510441fd440030c06029402b18a62bec518ca06b4031ce60294018003100403dcff008e018c1a18060,0x6a330ca18c63ffc631986330d4a1a8c656bffd18e730d4a18c631b18a6a986129864a986729261a98a1a98a1a9861a986fa9862a986631420314c5340a3194e,0x310a0230a0280a0280a02808d0140c21886210fd0c0b11f0b5020890d0a50e0b90908d0709503094270c42308c61530c6d2946328e63986a5314a50d4350d46,0x16358962580601c56301c035c560101601806b100405fffff95621145f5ac425fffffae2210963000622089fc7f04108914450440911fa231444310c48188831,0x22338ff1fffffefff9fff4216be73fc7188e31fffffffc62f8e221c46719ce388e231098b60beb12c4b18d7ffffee5a44e1256b1096212e2259d6359d635ac6b,0x1775caeb5b0cb5916b2197f5ad60591702096b5cd675a16b401605fd0858d0b62c915ad8820c7f17fff17ffff9ff1f9cf9fffbf388faf8fff18ffff8e311c443,0x3e217c421084210b9f213e4e0481ffc428080110058108221083ff801f01004fe73f28a12060630884290033ffe601080368080e0c800096b5afebb800b02c0b,0x301f8441f86018070410458207f00c3e1108301043f0fc21ffd8167fe12e0830f45f23429c382efa42311c27f8c250b43208c221045ff885ff885f17c21f885f,0x1e2108022811078842109f087c00f820087e19ffc50902031bc421480f9c3f310042f8a00e0e009020300044113f8ffc82113e2f888211302f8be1f87e40fc41,0x3edf884dd0b421084268b4287e128085f6fe0d16a02e49b2e37b2e7dad6c9a2937fa17e0d849a2ffc42ffc4280a02138ae2fdff7890240842173e28405010a0f,0x2c0fb41ffd816b7c19c83ed001bffdadff801ff83fffffe0d001a00360b000000360f8360f8360d83ff003bffdadff801ff83fffffe0fffff06f6017fe294bed,0x6098c60f8c6018c0018fe0188606806018c0300c00183a3183e31806087e12100026fe0d00c60183e3c0c601fc0018f9cb7c0d0025f903e0fd81f97fe0959a0,0xd8f601fc5100c02008601441f00c11182a0a801fdeff800aa2afc020005fad7e08d6a200fe0044601080217dbf6880010c0300c001800300c1218c1918c02,0x4300c021806098c60f8c6018c1d18c0307c6300c1f18c1818c02ae402ac8001080210c6018040f8840aeebff827515660a8002a8811a8042008030004305415,0x23500803a8042880428800210042fffff1000218c1f180430006018060180031fc0310c1f00c03180601801ffffe20005ffffe0f8c6300fe000c7218c1918c1d,0xaa280ea0084010abbab6a000aa0a800300060a82a006c7b00c4d0340303460a82a00437b90800136b5682b500fe004462144021440318275880559804200c12,0xea01ce05294a508603a8605014050c0a880020000300c4051d4055eea0084039ce702940180031298a628ea18c035744701d490394e025473a8603a8401a840,0x4210a3600ac294402b5b431fe719e64731cd51575f17c0202be219c4a1d7e21c455183561eac01dac28e8511887f88abaac61187e59f885fd085afc54012947,0x43b0ac310ad610842108421485c10ec2b0862fdad6b7c5c17ffffffe21084214842b0ad217ed6f884217ffff8842173fce7380008406284c503ff1298611a4a,0x3f6b7e0007dbffb41bd821f0033c10addc826df83ed980608822018060966c0c807607ff9063f900b3610843b0ad21084210ad6f885f14ec2b4c5fb5be210842,0x5c07c1f07fe01004007c420081f17e52fc8021085207ffff8042073e00739f066c097e5ffdacdf800dd82c000000d836007edcb581cfb5a0683e06b41b06c00,0x186fb18633002100dff980210380073e290842008520085207c420081f17e5ffffff0084217c0200802008021024200802008020080200b800739207e42e0040,0x761085905a7ffcc021006d0581c1dbf0fe7ec61982031863300e324cc324c6318c0308c7030cc30c0c3180000006008cce0006333800080037c06000002b186,0x40ffc00e73f9fe442030c097c4210b3600ac2efc0217fffffcc237c42f8802008421084210396e7ec0f8b9f17042e7fe217f39ffc42ffc42fff8007c5f903e3,0x3e2f804210be010040100401004010040100401701f1700200b80f83e0ffc0200800f8840103e2f804210be0fffff00840e7c00e724290ba010842c83ffffc02,0xd9630cc37199e0b22e1bff30af71498c330d267c42f9bff30af717339e31866b18c3744c630c9330ce324c3630c7630c3630d9630df630c5630c2103e210040,0x3e217c4210ae2b8bfc17c5cffffc15ee2f885ffffff15ee2e7ffcefd9f133ecfb04cbb38ccb3ecfb182630cc3759f67ccc330df37cc235d8c330c26084211857,0x421605f17fe1ffc3fff3f80ffe117c3ff8701c07181045817f01ffc2210702087fff87e1f865fc873f90718c4f1f0fff308c510c7e308c3297c3f0f47f08841,0x2601026ff800f10040100601006000000783e00739f07fe2e005003c1f03de01004003f0ff8b0f13c401604f7bde013c0fc001ce0bff17fffc7f1f10bff17c42,0x3e100822007e1c0458108020fc3f08022087e10f03d908420ff2210822103f310841ffc429846010440187fc107e20881fc8842076421004200842103effbfef,0x30f13f0f109ffc63187e392c65f9c49ffc626ffbfef9bfe3c0a2ffc7181bfa3c724ffe3181bc42780420085ffffe200042008000000200800e07e008b80f8020,0x3bbb7edbddadbdff7fdff7fefed6ef656b4bfffffffffffbdfc5ff8bfffbfeffbfeff8be2108427ffefc639fc721083dfffbde2c73f813f0fc0b0213f18c3def,0x3e31806300063f8062183e01806318060f8c6000c1d18c1f18c0307ffff880017ffff806300c1f1e06300fe000c7deda52b5bbd97ed6ecbffb5bbffdadffffff,0x3601fc5100a20f806088c1505400fef7ff8b0210040f8be210002fd6bf046b51007f002230084010bffffc4000860180601804300c0304863064630086098c60,0x3b218c60fe4631804304c6307c6300c60f8c60f8c60c0c60103f910840ec842008401086305775ffc5facc0207c53ad400154408d40210040180430541500363,0x13a884018251a8040e8ea010235102350084010bffffc400086307c6010c0300c0300c0018fe018860f806018c0300c00fffff10002fffff07c631807f00063,0x3e3ad463fc6311804200855dd7f5000550540218040182a0a801b1ec031441f00c111881507eb1003fbdfc4000bf5afc15a807f00223102351023518c13046a2,0x222cdaddcfeb3b46d3ad736b77f5157f18d6351db231d7e38d4751d4718f6c3b7ed1b0c71b5ad61ea31fc47588e23a8ff588c788c6d1b7e3dcdb36cfc42ffeb5,0x3f6b7c4000bffffc021039f0039cff7bf10bffef7bf9084214ba2ef45f17c529725de77bcff7ffef05de7fa2f885f977b2fffff17fe2e7fbdef063b0851b0adf,0x3f2cdad9ff476b7ff9b63f9b7c59b084010056c885f14c0204c5fb5be20004200c0200c0205800000020081217000b5ac0f8b80f83e0ffc0200800c0840103e2,0x336fdbbff885feec56cd84210842d8b62cfff6e5bf6cdb9ffe79fcfff9e0b7bdec5dfe6d9b77ff10bfffffe2dec5cfe739e0856967f3ffedffcec3146d1d8ec3,0x1c1741211c0e13c06128441804616b43f10be21085f17c5fff3ffffffc17f9ff8be217fffffc5ff8b9fffffcef7bffff22cfc5cfe73fe7f3fce44215bb9effff,0x16752beb1800381204fb7ed235a4d7f52242046ff4de078181201fc3900b43f0f03a0c0300b6040c08d0b4300c030087818043f8302c87c326c082096041852d,0xe759d4c5b15758d631aceb934eb4a9cb7292b55d6752ceb1ad6d1ad4b52ce75a8605456207c5102c0300e2b1a8ea1ae2b51d4b55eea5884b39ce72acea2abeb,0x3edfae7f8fe6bffd71fadad5fd7f580601c56304403580601ac005c3ff94171fc3ff5b7ff6ae3fffd630007a5fd631adabfac6b5ac6b108105c16a5896a39d4b,0x16358060180601ac005c3f0937f06af4318d630007a5e96d5b56b1ac6b58c4082e0bd0c6bd0c6b98c6bd0c6b18d6300d6300d7a18d7018d711ae3fcae3f92fff,0x3fce739fffffcd6b90fe490fc893ffc90fcc83fc490f8c83ff090f8c9f27c9f27c9f27c9fe121f235a481204f93e481204e4210812046920d27dbf68c6bd0d63,0x381e05a1f8781d0601805a1806018043c0c02184381843819b7e1842611c2218406118781804616b4302408d234902409fe4210692046861027ffffebfa97fff,0x3f35ffeb8fd7f5fd6d6ac0300c0300e2b182201ae2b0440b87ff26ffed82e3f87feb5c7fffac6000f4bfadabfac6358d6d58dabfc74082e0bfb7edd7f526ff4d,0x63580605e8635e8635cc635e86358c6b1806b1806b87e126fe0d5e8631ac6000c6bd0e031af4bd2dab6ac6d58d6358c401c5705c17fffdb1fe571fc973ffd71,0x3e3f8e311fe3f18e3ff8e23f8e231c4638463f87ff1967f9fe7ffffc7ff8c7188f516fe3f6c75ffeb5ffeb43fc7e38ea3ad6b5f6fda31af4358d635806018060,0x230a52100c0b02ce0034080201f000000000018000f8008023f7068006190c3006045cc60000607cc00000007c1800c7fffe7f8fe7ffe7ff97e31fc7e3fe463,0x85495244948741d0441d092a0a547c380e081c08290942808c280a0280a029405090950140c21084254302c41c2541c2541c29414254242541c254382509c25,0x12959da939d2e5a52e3a56b4a4e959d6759d6e59d635ac6b58d6959d601806d58c0700d6d58040580604ac00597e5f9567394ad5ac455a4a54ace55940018882,0xc9324c9499a935d29998df9cff39ffffffd264cd26294c6294a5294a52952649526294a53a4c9324c94a4c74a4c9324d24a4c6499264992639d8b61dab12c4b,0x241f86040fc41687e140461405016a02868501404680a06108421fa181623e16a0412a0e14a1c1721211a0e12a061187e18046118c3f31ae7398e6f9fe7fdd26,0x300c1200c7f00c7268c0307c4300c0d00c7f00c6318060180601821f84802101bf834a3f80a018c0318063f820018c44113edfb48211348d2090440486a348,0x7f10da3f8f43d0fe21fc4368f4318c6387e126884d6fe0d1fe031ea0310040fb7ed00840f81836006338c030744300c090386e0246300c030006000c0300c03,0x61187e1f846139c2759d6b5ace75ace4211645ac200ac0a52ceb09d675aceb22c80029775956b5ad6b3aceb59d645896402c0b52c4d137edfb5a213643f8e4d,0x14b110443dcff208e43aceb22d643aceb00401f903f0040100561007f00dfe120822206013856709ce188421887ff60597f84a4184446853f705c7484ab384eb,0x4b9362b4c5cb71d2b1aceb3ac6b39c11895658fd6759d6842cae5aceb5ad0b42c005ac0a51d672ad0b5aceb3ad60029775fd6b5ad6b3aceb12d6b3ad6b02c0b,0xea51f42168e739e318c44b12cf73fd623acff5c4eb58d6b1aceb3ac0300e2b103e2881601806b380e05fef7fac425fce7fae273fd630007f8b16cbfd6358c6b,0x1254a56b29565000a7128ea3a95239d4751d4ab9d4739d4a3b4eaffd47d1cea51d47ffcea3a94739ce73a94757fea89d4751e311445139ce739d4af9e4afdfea,0x23112ccb324c73196931d2b3992b6192b72d2b3ad2b4a4c75996b5ad6932ce95a56e59d69580c69cd60981669a4093256304c095ac00594c62aca55992932565,0xc62982628c6538c953149328c651cc7330ea5294a51d4751d468b18a6286c518ca88842108c7398ea51fec2b18a62becfb14632842108c7398ea51e31]) (hintWords 512 56 [0x1228d47571209146a31206c36240709146a3070541c1e269343c1ea0cdc3d56269349a4d4586c2a0e075409e4f27d569e140f0783c4d2683aa81b3f84c2814,0x26a6130980a0501ca5b0039304dafd7abb5c52d6d4c4d269349b5aac9349a4d268d43c1e2c965464eac28d46a31228d46240da8d46a351aa848a35189146a3,0x4e13ece4f2793c9e1e0f15ab44f98a70ac9c27958a0500d5989e592c9649f592c86acb64b195826be2994cac4d7a8783c142cd889a4d52a96c24d52a993098,0xb39343d429c8789a4d269364af826db2d6150f136d44d0f07ad24d26bdcb2592693e9c4f2cda1ec0e278389e0e0f13c9e4f4e13ca05028140a0c1280693850,0x70383c50281a43c500f07ab650283f09a4db80783c0e26940a01e0f1349a50281349a1e0f134a05026beede242c8783c15b6a4adc13b0be9f21e269343d6d,0xf0789a4d0f138a04d278789e4d268783c56ae93c9efe070783c590f0783c69270509c4e349341c1e269349a1e269343c4d269349a13ae0783c4d269349afd,0x349a49c4e2793cd24e271a4d269279a49c4eb9dc89e4e271389c4e2793c9c4eb89389a4d26d989a4d26936c75e9b4b49a4d26935fe1e268789a1e278783c1e,0x97a62f65329934a6532b07a5c530f5eaf378531349a4d26a9aee4d53262eca6aca61304d4c26292984c13530351a8d53098535d49a4d26dd06a984c1389a69,0x2806a9f83c114034352b5f8ad762b140a01a2b45f02562b184a6532994cc2562994cac5329d2a029826937017f800789a4d0f5f89a4d0f1349a35bedf0344d,0xf5127c1e269349a4d93c10e64db662f141e0d137136a268783d88c3e189a4d81934d84d5a937046ca5d396b439ead4d84d269b30b02c21418c5028140a01a,0xf0789a50281361069269349a4d5c935724d26d44ad782b1349ab99415a0f8e26941258ca7a4a9b8d2b5dcac9283320c94c64320c864828789a4d0f633064d,0x851a4d269349349b94c99a725910f134a04d281409a1e34e103c4f34940a01e0f15af25628140d3090f1409a4d280783d900f078d24d281403c4d281349b8f,0x3f1d0fc593f1f8fc4f3f1f8fc743a1f8fd963f1f8fc7e8c9d0fd65cac60b25927966c859070389a4d34936cc69349a49a4d349a6a469c0de8d24d269a65322,0x3f1f8fc7ecb9f8fd1a3a1faca592c93cb2592cd90ea6f3a9bc9e6f3a9d4de6f3a9d4de6f379bcb26f379bcde6f379bcde6f379bcde6f379d4b25927964fc7e,0x3f269347e3f26934ac3f1f9347e3f269349a4d1f9349acc26934d03f1f9247e3f269349a4d1f8fc7e3f164b24f2c9f8e87e3f1f8fc593f1f89e7e3f1f8e874,0x3b838ee0ecd85028592c93e9c590a8549e59cd164b20e27d38b24f2c85216592c93ed0590703828a068b45a2d168b45a2d168b468a0e071aacec0276653459,0x9e7b3ad369b4da6d369e71a6d3691ead4d269245231b0703828e03be5ad277])) n66_cfg n66_l7 n66_len7 rfl (by decide +kernel)
def n66_d8_3 := [[K,FG,GG,HP,JL,KI,LF],[ER,FG,GG,HP,JL,KI,LF],[FG,GG,GJ,HP,JL,KI,LF],[T,FG,GG,JL,KI,LF,LS],[EB,FG,GG,HP,JL,KI,LF],[FG,GG,GS,HP,JL,KI,LF],[FG,GG,HL,HP,JL,KI,LF],[FD,FG,GG,HP,JL,KI,LF,LS],[FD,FG,GG,HP,JL,KI,LF],[CP,FG,GG,HP,JL,KI,LF],[X,FG,GG,HP,JL,KI,LF,LS],[G,FG,GG,HP,JL,KI,LS],[FG,GG,HP,JK,JL,KI,LF],[AC,FG,GG,HP,JL,KI,LF],[AG,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KA,KI,LF],[EQ,FG,GG,HP,JL,KI,LF],[FG,GG,HP,HU,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LJ],[G,X,FG,GG,HP,KI,LF],[FA,FG,GG,HP,JL,KI,LF],[FG,GG,HP,HQ,JL,KI,LF],[FG,GG,HP,JL,KI,KJ,LF],[EZ,FG,GG,HP,JL,KI,LF],[FG,GG,GH,HP,JL,KI,LF],[FG,GG,HP,HR,JL,KI,LF],[FG,GG,HP,JI,JL,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l8_3 : LevelN true n66_T 8 n66_d8_3 :=
  levelStep_fast (nl := 204) (nx := n66_x7) (hintZip n66_h 2969 (hintWords 32 102 [0x14b31d6752d8a5ad6b5a96a5a9863455958320598e032d4a5a8c652c42598e732d4a5c4008b18a6ad8b12d8b4a98b7292b1ad8b3ad8b1a98bca98bfa98b2a98b,0x8812348d23e1f87440fc41f87e140461405014082240501404680a06108421fa181623e12a0e1121a14a1c1721211a0e12a06118741f846118c2252d865a8c6,0x31c9a300c0718060481c370123180601806000c0318060f88600006018c0000c03183ffffc02103ffffc1a18c6028f40280631800311044fffff20844d2348,0x35fffc7fffc7ad0fe21fc671ff5fffff2ffffffe842d7ce7f8fff1eb5fffffff8ce73e86718fe3d0c7a1e8620081ffffe0108031834300c001800300c1f0306c,0x2d09c2209c300dc22204820b427088e139c210843f1302c108222082520c291382e3a42511c2738c230883008c2738463f89bffb7e2fffe7ffce7ffff2f9c47,0x701c03002e3b807214400100406806068c0701c0039c10bde401080d39da039c051080504443f80111888221ee76904721c471104211c8739cf20dc3020442,0x2739ccc949a739cd261a669498a6314a5294c9498a5295262a4a9498a529440100f73b402380e03800300060380e010182603e218c030744200809038ee02443,0xc652a312b3f257ccc3315a10bff37ce739cc352863fc46a508c611926398c74992931cc639ce73a4c93a4c7324cc324c74a4ce4a4c9499c9498e949a6634e73,0x273843f0fc212ffec0fd9f67c2d208222343f4ffee0fddf3a425f9c2738c230fc3f08c2c6058cf91843b18761d8763187f9fe160631f9fec5058a67ccc3335a,0x2034098b80e3a40301c0700c0c60231280b1f83e4610ff633ff27ce43b19727fff390e739fe1607e40ffe1f84e1ffc3f387ff6059f6074409341ffc27f87e7,0x146498ca31947318c3528c337cdf37cdf03007633e0f9c07030000000701c00631801c4008800018060380e007d8cf83ff07ce7f80e700c0018c6c0319f03402,0x3ecffffff9be7f9be7f9ff9fffec618cc330cc330c76186c6198c619866198c37d8631846308c631be6318c7318c6398c6388ff31a7a108e531bff37cc64a8cc,0x129324c34cd2934e73994c6294a529929324c549529314a5294a52b0c6631c6330cc31fe639ccc3b0ff39ce731ce7399863333ffe73fc9be7f9b27f9cff630c6,0x4c6312271dc74886239ce71886210b4218b42288a2109a6334c9330c64992671926619263a5263a5264a4c7318e739ce9324e9324ce49d2934cc69ce739ce66,0x1c14a4a129521294e129461287e1284614a4226318c11d8cf9c4711d8c11ce239c4739cff633fa1084217ce7888e717d8cf884217ce7f88e71479c8b44c63182,0xab3a8aafad252a56752beb28013f92042a4a9224a4fff5f24204494a9f87e18103f8052128701d04a1284a4091a14a425484a128421084a560585f84a4104a4,0x3e1284614a42a589675316c55d6e58d675b56a49d4b49d6e5a54e5256abacea59d6b5b5694ad2a5a92b54c0a8ac1102e2b1a8ea1ac130262b51d4b55caa588ab,0xb3110442a4a9224a4f8be220844494a9f8701f90381052128441c04a128482094814a425484a128421084a560585f84a4704a468529284a5484a5384a5184a1,0x12749d4c5314251d423b9433a54e3b9494a94a528473a8e951d494a52a54eea88a6214d339a4471a8ea1cc4751d5355caa288a2494a9294ea2a84729d4a11cb1,0xcc324c6498c9334c231d8c330c3630c6608421185737d8c330c36318634d9f6cf2299a7330a779958c330df6158661985115a6294c5b9445c966a1094a49d47,0x273994a6314a5294a5294a5294bf498c9324cd4a7e9325264a4d34992931526fa4cd4a4c94a4c9324c9324c9324c9324d24a4c64a4c2630cc3358261986638c9,0x370958163024090292a4252a42509421c04a1094ac0b19f094820948d0c9254942529521294e12946128701284614a43f319bff9be6ffffffccc69ce739ce73,0x1295298c545b38c6699cd3138d4750e713a8ea9a98c517456fd253952529d4557ce53a95f396259fc8c2152c4912525d8cb93f7224a54fc2c0e081c602909438,0x26d14c429a67348a629958cf94a2114ad114422b4492952511445e166a6314a4b14749d275314c50d47508e7534e9538e772a493a54c5314a51d474a8e7524e9,0x2d20825234296b82efa42381c27b8c230fc3008c2c604426318c6884c631824a52d4b12e1252e125224a4494898c11c4311c4310842124424fd8c9b44398843,0x18cf83ff037ff682f70161f01419cc3e00679f2309f631a46b497632e4fdc97fddbf0b030207ff0b43f0fc370fd816302d2048d0b43f0c03708421097ec0b19f,0x17000239f819907d8c681ad05c0c0000005c1707c1f6658c00f9f6e403074590340903bee025a301c0700c006718c073f26e400c81a0683e06b41705c006301f,0x14c629673acea62d8a1aceb1aceb6ad2a72dca4ad4c5b14b3ad6b6ad4b52d8c5a9805456088160380f158d4750d6b5296a6314b1096739ce559d4557d6b3a95f,0x1264a4ce324cc324cd4a4ce4a4c949ae635eedbb4c9499261a4e949a6634e739ce7332526498699a5269ce73298c5294a532526498a92a526294a5294a552d8b,0x34c669926618cd]) (hintWords 512 56 [0x121a8d424351aada1b121a8d5a012090d44f35090361b86094480e121a8d40e0a934364d5803ad8b0a3501601b26934364d0d9352090ccdac364d07038299f,0xc6db993571254c26240984c272b12438261312055ae0ed2e93461bd10902814120904824120904824126844824074341c6a351a8486a35090d46a279a8d4d4,0x121349a4f27b71b6db6db6db6dbd392c9e4b6e04c964b2592c964b6d854264f2ee989659496a026242717448242e975b4920705049a70993b4da0126704998,0xb80789d580f1383c0e270501c0e6f6a8360e5d8381ca0073749ea05028140a0072781c0e2c8381da8071641c59d486c1c0e278381c4f268389a4e120909a24,0x6ae3a1e27038d21e270789c1e0f0783c4e270521e1e270789c1e])) n66_cfg n66_l7 n66_len7 rfl (by decide +kernel)
def n66_d8 : List (List Nat) := ((n66_d8_0 ++ n66_d8_1) ++ (n66_d8_2 ++ n66_d8_3))
theorem n66_l8 : LevelN true n66_T 8 n66_d8 := (LevelN_append (LevelN_append n66_l8_0 n66_l8_1) (LevelN_append n66_l8_2 n66_l8_3))
def n66_x8 := toC16 n66_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len8 : 219 = n66_d8.length := by decide +kernel
def n66_d9 := [[FG,GG,HI,HP,JL,KI,LF],[BV,FG,GG,HP,JL,KI,LF],[DW,FG,GG,HP,JL,KI,LF],[FG,GG,HP,IQ,JL,KI,LF],[BA,FG,GG,HP,JL,KI,LF],[CU,FG,GG,HP,JL,KI,LF],[EK,FG,GG,HP,JL,KI,LF],[CX,FG,GG,HP,JL,KI,LF],[EP,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,KR,LF],[R,FG,GG,HP,JL,KI,LF],[DD,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LQ],[D,FG,GG,HP,JL,KI,LF],[FG,GG,HP,IW,JL,KI,LF],[CB,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,KW,LF],[FG,GG,HP,JL,KW,LF],[CJ,FG,GG,HP,JL,KI,LF],[CJ,FG,GG,HP,JL,LF],[FG,GG,HP,JL,KI,LF,LR],[FG,GG,HJ,HP,JL,KI,LF],[BI,FG,GG,HP,JL,KI,LF],[FG,GG,HN,HP,JL,KI,LF],[FG,GG,HP,JL,KI,LA,LF],[T,FG,GG,HP,JL,KI,LF],[BL,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LS],[FG,GG,HP,JC,JL,KI,LF],[X,FG,GG,HP,JL,KI,LF],[G,FG,GG,HP,JL,KI,LF],[FG,GG,HP,JL,KI,LF,LU],[H,FG,GG,HP,JL,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l9 : LevelN true n66_T 9 n66_d9 :=
  levelStep_fast (nl := 219) (nx := n66_x8) (hintZip n66_h 3472 (hintWords 32 102 [0x21f838ae2b8ae2f7ffec3ff815ce2c8bfffcb2ec8bf87cb287cbf2fcbf2fcbfffcbfff71dc7e18ffe05738bfc7f1ffe0bf2f4b02c0a5294bf2ffbd2f4bfc77f8,0x31fc77ffefffffe3ffc771dc7fffc7ffffe318c63f8fe31fc771fc7f18c631fc7fbfc7f1dc4b1ffff12ecb1ffff12fffffc7f1ffff1fc7f1ffff1fffff8ef71d,0x7ff8fe3f8fff1fc43f8fe3f8c7f18ffffffe217ffffffe3ffffff8fff1fe5fffc7ffffff1c85f1fc5f1ffffffc7ffffff1ffe3e8fe3f8fe3ffffdfffbdc7f1f,0xb287cbf2fcbf29ee7b9f47815ce2ffe7fdef1fc23ffc0ae717f1e97e5ec6273c4b72fcb02c0a5297ff2fcbf3ffff2e0b117c5fffffff885ff8fe317c7f10fff,0x3fa8fff1f9cf1fc4ff3c7f7bff5ffebe73ffffffcfffc7ff8caff3fef23cb5f3ff523fcff3fcff3ffe7ec7e7fc7a7fffffbde0e2b8ae2b8b22feff2caf22fe1f,0x65738a318c65f97e511605294bffffe5f8cb828e5ff97fff9642f97e2f97e5f97e5f97ff1f47f2fc7f2ffe5fdefa3dcff3fcfa3dcf73ff5f3e8ff3fce7fdef1,0x12e727f3fccbf2fcbf2b7e9f97ff297e5f97059c9df4fdd24c9df4fdd24ffe9fbbe9fbbe9ebbe9fbba9ffca280a0e2b8ae2b8bf1fc6218865738bf1fc7f80fe2,0x27f997e5f96056ffe5f97e92fcbf2e0b397fe9ffe49937e9fb649ffd3ffffff4ffffffd3d9fd3f9f53ff97edfb5c9725c9727ffffdbffb52e727f3fcfed9fff3,0x24d9425f837f06c350fc3f0fcbf26cbf26ca4dfb64dfb64dfea4dfebedeca4dfca4dfca1f6fdaefa7ee4b92e4fffffb7ff6fd2efb93f9fe7f6cfff9a7ee77d3f,0xae7165cff3fce97e5ef3f017c502b9c5173e22fcb2948b22fc52fc0a5294bf288b82f3edfb7edfb5ad6b75fd49bad35bfd365ffca4d97e4d6ffedfeb5f87e12,0x21f14a10fc3e2fc050fc39287c5f8485ff8bf0f8bf0f8be2f8be2f8bb0f8bf0e8a52848bfffcb290a0287fe2715c5f97e5f97e5715c590be2f8be5f97e210842,0xba2fcb82e25f9165f916526fcb22fcb22fff2d48bffcb5f2ffb2948bffca522fe4514050ffff28085090be210842f8be2973fcfc05f143ffff05cf8a1f84a5f,0x3396333f867ff815ce2fef7cca45917ec97e4581605294a5b97e5c173f6fdae2b8ae2b8bafea4dd69a5738b2ffe526cbf2695ce2ff5ac17e594bf09164d294a5,0x33ffe7ff64bff67ff267fff67fff67eff67eff6773f67f3d64a52ffd9f8499f64a1f6321f2fd9f67cae630ae2b8bfbfd9f67effbb3ecbdff7815ce2ff3d67d9d,0x3e3f8fa3ff47dbdfbafff5f39fff1fcff3fc63f9cff18fff1fd8cfffec67fffffff7632f7fdff7fdff96333ffe7ffcffffcfef7ccbf2fb252fffffffffffdeff,0x5f1fc5f1fe3f1fe3f1ffe3ffc7f8fc7f8fc7dbdf47b9fa7f9f523fc7f3c8723fc7f3c87f3fc7f3fc67f8fe719c6719fe3f9c7de8fa3b8ffaf8fffffc7f19c7f,0x3f2f8be2fcbffffc5ff8b9fffffc17c5defffdf885f8fc7f88c4310e3f1fe23e8fa3ffc7f10fe3f8ffd1fc7f1f7ffefc42ffffff8ff18fc63ffc728fc7f8fc72,0x5f97e5d17e5f1765de8bfffcbfff8be2ffffff8be2ffe42f8be2f8be2f8be2f8be2f8be2f8a5fe7fbc94b9f97f9d14bbcfffffff05fe7fe297ff2fffe2f8bff,0x1b26fdb26ff526ff5f6fe5cfc24dfc24deffffff7bfff7fffffbfff7ffffffffffbfeffbdfffffff7ffefffdfffbdfffbfffffffffffffffdfffffec85ffffff,0x3f2fffff97e52e49b2e49bf6fdb26fdbf6c9bafea526ff5fd49adfe9b2e7f92ef3f2ff24d6ffedfeb5c87e12937f0fc24d6fe0d86a1f87e1c9724d9724d949bf,0x259eb25dcf7fdcfffdee7bffe7b7be7bdfb3ecef64c64bfffffffffff7bff3dee65ffca5ffcbffffe5decbfdff7fdff65ffcbffffffffffbfff65294bf2fcbf2,0x7f10d239a46318fe9e8fe3fa4bf2fca22b5252a4a728fe9f97e5fa4b828fbd677f267d92ffd8cff7ff67d9dffd8cfffffff6ff67d9fbdd8cbdff7fdff7fca59,0xe5f97059caff4fef24c9bf4fdb24ffe9ffcfd9fd3f9f53f2fd3f2fd22689a7fa7e749d2749c6719c671fd3f1ffe791fe9f9fe991fe9f9fe9ffd3ff8fe3f8fed,0x63f8fffe8ffff8fe387e126884d6fe0d1ea03f8ff0fc3e31fe03fdeed3a4e93a4e93dcf73e8edffcff3fd3f9de7f6cfff9a6734c667996e5f97e56fd25f9525,0xe7888e714af797fff3fcfffe842d7ce7f8be73fc51ffe22689bf6fdad109ba1e87f17c72f89a3d0e5ff8e5ff8e5f17dbf1fdbf1ffe390fe39347f10da3f8c63,0x3e3ffc5fd7c7fd7c7ff8fa3f8fe3f8ffaf8ffaf8e47fdfe795c5716bff11ee797cff3fcff39c47d1fe2f9c5291e47f8a5f11ce73caf78fe3d3fcfd8ff42f8a3f,0x3e791fe791ff23f4523fc523fc523fc5238b42d7fff96842d6be3fe872f8be2f8f43d0e43f8ffa1fc43f8fe318c6397ff2d085afffff1ff5af8c7ff8e5af8ffa,0x3ecffff267d92d7ffaf9cfff9cff8fff115c4d3dced388ed388e297c523fc4739cf2bde3268be26b4e7688e7142f7934426b4e7688e7143f08c8523c8523ffe2,0x1324fcbf2c925d17e5c167ffb3fa933ec96bec66be7fb3ecf9cff633ff3fcfa948f23fd92fdcffd7cfa39ce7fc7acfb3b1cb191fea3ffc7e73c7f13fcf1fffec,0x3b3fa7f3ea7e5fa7e5fa7edfb7e9fa64d9265f6cbf24cbf24ca4dfc93ffebedd69a9fe9324ff5fd7d3f9fe726cfff9a6734c93d9fe724fe7a997e5f96056a4a5,0x13f9f53f2fd3f2fd22689bffa7ff4cbedf8a49f8be21084248be9fcff3fb67f14d339a453fccbf2fca22b5252a4bf288b82ce5ffa7ff927ff14a49f8be9f8be9,0x3ec6365fffd924b7e9fb53fbb3ecbdff76a7ffbfd3f6327f6cfff9fd33fcd3f9de65fb19ff97e56fd25f9525b97e5c167ffb24dfa7ed926524feff4feff4f67f,0x24c948521499297e5ffb3ec97fec67fe217e42fb3ecf8aec6084210ae2b8a5ceb3ec9732c6725c17c5cffffc15ee294becfb25293192f885ffffff15ee2e7ffc,0x1926fd8c6b5ad6dd8cbdf576dff76e7ec64b326e7f26b7ff6fef7cc18c936106b7ff6c2f7fc3f0cca4c949bf6c99f6c99fbc99fbfd9dcc99fcc99f8499f84992,0x94bf2]) (hintWords 512 56 [0x985028ea0a051d21474068281b0d06c28140a85028e70a85026130984c26e67284c26137204c261b0d8682ae30984c2a130d068341a0d04c28130984c2613,0xa854e0700a8542a157d055f21b0a8542a1a0d8542a150a8542af80ab802a157bbd8341a0d145eaf479bc9e21a0d068341a783bc341a0d06826ee76bb1d613,0x8240c26130a8542a130a84c2b020986c361b0d86c36150a85602150a86c2a13803fdfcfd0d86c2afc0984c261309bec361b0d86c2a150a85426157584c4015,0x9c622f164020027158a44d01128884c27100984e1e150985426150abb0270e86c32170a0d86cfe130985212150a854261309c20267f0d86e0e137004e0d05,0x983a42130d86c270f0d886411f8f04c26153fc742a140d06c36150a84c271c8d84c2615098542a150a85426150a85634150d85436150a8542b190a84c2a13,0x948681c130d068341a0d06c3413072592c1b0984c360e1084c1c139406827270a84c367f9349426130a84c341b0d83a480e0dc8c1c1b91038341a0d068361a,0x986e6a139a054261509ccc273298cc026130984c9e4f2c9649e592793e5e592ccb9304f09965f6ed4c13c9f2d0d856581595b841c130984c1c1b09838372a,0x2784c264f27d1c37460ad1688150d50e841326d049b409f9367d3d9e26c9a4d9d84c261326c8620ee9d4e426139c06c371f0ac326e150a4d826130984dc21b,0x2704c26130984c261327ce8264f09938361b270842b0e0985428130984ea6132786c421ba95442a130a84ea14fa704e9b4ca5d2826130993c9e4f2793e9348,0xaf868341a0d57aba1a0d0682a150a85677300d068261409d7222fc0d0689e4f2756c264e275689c4fac93c9d58ab93ead55559389d540984c9e130993c264e,0xd86c361b0ad982a1b0d068341b0d8542a15aa52a912e0d86c361b89054341a0a9c02a15b285436150d8542a150d056c815098543563b1586c07f0d86c3471,0xf86c344d0d134341a0d136e5710ad802b70b7dbada1a2686ad96b0d068344d26868355d0d5569613b50502769b45267931978689a4d0d44e08ef0d0683567,0xd1cf0983c1607001a0d068341abfdac341a0d068341a0d06abc1aab532fd7dbe5ec341a0d06a371482bf5e01a0d06af579bc5deec20badd2e64d0d134364d,0xd068341a8e4560cff0d068341ac863c356b0d63b1a592c868344fc662cb24fb5868b2590d13e7b322cbf8341a0d85714150d6242788c3e1b0a1a0d068341a,0xc984c2a4fbb13c9e4f27084364e271389c1a2713c2b620ae489e4e0d13eff6c27138281327cf8264f099389c1a09c00341a3c644341a0d068341a0d06aaf4d,0xabc41c1b0a86c2a0e0d068340e9fca436153f86cfe1b0a854361b3f86c367f0d9ff2a1b0a85436150a9c02a15ca05436150a8541c1a0d0682a1a0ad601c15,0xd9fc379e3ce742a15ce583176e4884f370c09e6b332a9145a02f272964b2150a8549e15278542a1b0a86c2a150a93eda590a8682b980ae5c2a4f2c8572c13,0xadc1e8150ae9836e2d2e90264d0d9342ba30a8542b92c65bc364dacd3c364d2686e2e1579b982a700ab882a1b0a86c2a150a8574415d08542615d067c2a15,0xaebc2a0e278689a1a0d93c1dae0986c2a15d6e7c9e1b3f86f59ab1013b54150ae8f3ba9b164709724959abe1309c3827a8d3882a1400984e46150abd42615,0xdb054ffb50a88435b41084c420ed98681c1b0d83b545907068341a0d5681d1807087640e0d86c2a7fd88543e1ad804c271f071341c0e0d8381c1a0713c1c59,0x27938421b271389c4e268573e15bb5cdbe4e274e8264f2784c9c4e923d8260e0d83837b30d083561b0d13b2a0e0d068341a0d06eb6200750426130d86c3621,0x279389c69ba1389d672713a04f7dd06c2bb90aee36e13])) n66_cfg n66_l8 n66_len8 rfl (by decide +kernel)
def n66_x9 := toC16 n66_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len9 : 33 = n66_d9.length := by decide +kernel
def n66_d10 := [[FG,GG,HP,JL,KI,LF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l10 : LevelN true n66_T 10 n66_d10 :=
  levelStep_fast (nl := 33) (nx := n66_x9) (hintWords 512 56 [0xd08034fd0d3f040707d881f4f97c3ddec1a0d3d4401a7a081e6f20d3c5e01a0d068341a77869dc1a103b5d82075ba9d2e87386834e672b91c6e20d385c01a,0x41007f88040fe]) n66_cfg n66_l9 n66_len9 rfl (by decide +kernel)
def n66_x10 := toC16 n66_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len10 : 1 = n66_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 11 :=
  lowSearch n66_B n66_l10 (by decide +kernel)

def raw : Nat := 6148931315663052924
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [14, 10]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n66_T) (V := 13) (p0 := 2) (p1 := 10) (p2 := 42) (p3 := 43)
    (by decide +kernel) (by decide +kernel) n66_B n66_L h hlt
end PEqualNP.Outside.V_meta_127846__k13
theorem PEqualNP.Outside.V_meta_127846__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148931315663052924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148931315663052924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127846__k13.upper, PEqualNP.Outside.V_meta_127846__k13.lower⟩
