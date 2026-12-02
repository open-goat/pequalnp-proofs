import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127743__k13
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

def A : Nat := 0x44444444
def B : Nat := 0xaaaaaaaa
def C : Nat := 0xccc0ccc0
def D : Nat := 0xcccccccc
def E : Nat := 0xeeeeeeee
def F : Nat := 0xf0f0f0f0
def G : Nat := 0xfafafafa
def H : Nat := 0xfcfcfcfc
def I : Nat := 0xff00ff00
def J : Nat := 0xffaaffaa
def K : Nat := 0xffccffcc
def L : Nat := 0xfff0fff0
def M : Nat := 0xffff0000
def N : Nat := 0xffffcccc
def O : Nat := 0xfffff0f0
def P : Nat := 0xffffff00
def Q : Nat := 0xaaaa0000aaaa
def R : Nat := 0xaaaaaaaaaaaa
def S : Nat := 0xb0b0b0b0b0b0
def T : Nat := 0xb0b0f0f0f0f0
def U : Nat := 0xbb00bb00bb00
def V : Nat := 0xcccc0000cccc
def X : Nat := 0xf0f00000f0f0
def Y : Nat := 0xf0f0f0f0f0f0
def Z : Nat := 0xfafa0000aaaa
def AA : Nat := 0xfafa0000fafa
def AB : Nat := 0xfafafafafafa
def AC : Nat := 0xff000000ff00
def AD : Nat := 0xff00ff00ff00
def AE : Nat := 0xffff00000000
def AF : Nat := 0xffff0000aaaa
def AG : Nat := 0xffff0000cccc
def AH : Nat := 0xffff0000f0f0
def AI : Nat := 0xffff0000ff00
def AJ : Nat := 0xfffff0f0f0f0
def AK : Nat := 0xffffff00ff00
def AL : Nat := 0xffffffff0000
def AM : Nat := 0xc000ccccccccc
def AN : Nat := 0x440044cccccccc
def AO : Nat := 0x880088cccccccc
def AP : Nat := 0xaa00aa00aa00aa
def AQ : Nat := 0xaa00aacceeccee
def AR : Nat := 0xcc00cc00cc00cc
def AS : Nat := 0xcc00cccc00cc00
def AT : Nat := 0xcc00cccccccccc
def AU : Nat := 0xee00eeeeeeeeee
def AV : Nat := 0xf000f000f000f0
def AW : Nat := 0xf000f0f000f000
def AX : Nat := 0xfc00fcfcfcfcfc
def AY : Nat := 0xff000000ff0000
def AZ : Nat := 0xff00ff00000000
def BA : Nat := 0xff00ffcccccccc
def BB : Nat := 0xff00fff0f0f0f0
def BC : Nat := 0xff00ffff00ff00
def BD : Nat := 0x4040404cccccccc
def BE : Nat := 0x8080808cccccccc
def BF : Nat := 0xa0a0a0a0a0a0a0a
def BG : Nat := 0xa0a0a0aaaaaaaaa
def BH : Nat := 0xa0a0a0acececece
def BI : Nat := 0xa0a0a0aff0aff0a
def BJ : Nat := 0xaaa0aaa0aaa0aaa
def BK : Nat := 0xc000c00cccccccc
def BL : Nat := 0xc0c0c0c0c0c0c0c
def BM : Nat := 0xccc0ccc0ccc0ccc
def BN : Nat := 0xf000f000f000f00
def BO : Nat := 0xf000f00cfcccfcc
def BP : Nat := 0xf0a0f0affaaffaa
def BQ : Nat := 0xf0c0f0c0f0c0f0c
def BR : Nat := 0xf0f00000f0f0000
def BS : Nat := 0xf0f0f0f00000000
def BT : Nat := 0xf0f0f0fff00ff00
def BU : Nat := 0xfff0fff00000000
def BV : Nat := 0x2222222222222222
def BW : Nat := 0x22222222aaaaaaaa
def BX : Nat := 0x22222222ff22ff22
def BY : Nat := 0x3030303030303030
def BZ : Nat := 0x30303030ff30ff30
def CA : Nat := 0x30f030f030f030f0
def CB : Nat := 0x30ff30ff30303030
def CC : Nat := 0x3232323232323232
def CD : Nat := 0x32323232fafafafa
def CE : Nat := 0x3300330033003300
def CF : Nat := 0x33003300bb00bb00
def CG : Nat := 0x33003300bbaabbaa
def CH : Nat := 0x33003300ff00ff00
def CI : Nat := 0x33223322ffaaffaa
def CJ : Nat := 0x3330333033303330
def CK : Nat := 0x33303330fff0fff0
def CL : Nat := 0x3333000033330000
def CM : Nat := 0x3333333300000000
def CN : Nat := 0x3333333322222222
def CO : Nat := 0x3333333330303030
def CP : Nat := 0x33333333aaaaaaaa
def CQ : Nat := 0x33333333cccccccc
def CR : Nat := 0x33333333ff00ff00
def CS : Nat := 0x333f0000333f0000
def CT : Nat := 0x33bb33bb00000000
def CU : Nat := 0x33bb33bb00aa00aa
def CV : Nat := 0x33ff000033330000
def CW : Nat := 0x33ff000033ff0000
def CX : Nat := 0x33ff33ff00000000
def CY : Nat := 0x33ff33ff22aa22aa
def CZ : Nat := 0x33ff33ff30f030f0
def DA : Nat := 0x3a3a3a3a3a3a3a3a
def DB : Nat := 0x3f3f00003f3f0000
def DC : Nat := 0x3f3f3f3f00000000
def DD : Nat := 0x44004400cccccccc
def DE : Nat := 0x4444444400000000
def DF : Nat := 0x4444444444444444
def DG : Nat := 0x44444444cccccccc
def DH : Nat := 0x44444444ff44ff44
def DI : Nat := 0x4444f4f4f4f4f4f4
def DJ : Nat := 0x4444ffff00000000
def DK : Nat := 0x4444ffff44444444
def DL : Nat := 0x44cc44cc44cc44cc
def DM : Nat := 0x5050505050505050
def DN : Nat := 0x5500550055005500
def DO : Nat := 0x5544554455005500
def DP : Nat := 0x5544554455445544
def DQ : Nat := 0x5555000055550000
def DR : Nat := 0x5555555500000000
def DS : Nat := 0x5555555544444444
def DT : Nat := 0x5555555555005500
def DU : Nat := 0x55555555aaaaaaaa
def DV : Nat := 0x55555555cccccccc
def DW : Nat := 0x5555ffff00000000
def DX : Nat := 0x55ff55ff00000000
def DY : Nat := 0x5f005f005f005f00
def DZ : Nat := 0x5f5f5f5f00000000
def EA : Nat := 0x7575757530303030
def EB : Nat := 0x7755775533003300
def EC : Nat := 0x7777777700000000
def ED : Nat := 0x88008800cccccccc
def EE : Nat := 0x8888888888888888
def EF : Nat := 0x88888888cc88cc88
def EG : Nat := 0x88888888cccccccc
def EH : Nat := 0x88888888ff88ff88
def EI : Nat := 0x88cc88cc88cc88cc
def EJ : Nat := 0x8a8a8a8a8a8a8a8a
def EK : Nat := 0xa0a0a0a0a0a0a0a0
def EL : Nat := 0xa0f0a0f0a0f0a0f0
def EM : Nat := 0xa2a2a2a2a2a2a2a2
def EN : Nat := 0xaa00aa00aa00aa00
def EO : Nat := 0xaa88aa88aa88aa88
def EP : Nat := 0xaaaa0000aaaa0000
def EQ : Nat := 0xaaaaaaaa00000000
def ER : Nat := 0xaaaaaaaa22222222
def ES : Nat := 0xaaaaaaaaaaaaaaaa
def ET : Nat := 0xaaaaaaaacccccccc
def EU : Nat := 0xaaaaaaaaeeeeeeee
def EV : Nat := 0xaaaaaaaafafafafa
def EW : Nat := 0xaaaaaaaaffaaffaa
def EX : Nat := 0xaaeeaaeeaaeeaaee
def EY : Nat := 0xaafaaafaaafaaafa
def EZ : Nat := 0xaaffaaff00000000
def FA : Nat := 0xaaffaaffaaaaaaaa
def FB : Nat := 0xb0b0b0b0b0b0b0b0
def FC : Nat := 0xbabababababababa
def FD : Nat := 0xbbaabbaa33003300
def FE : Nat := 0xbbaabbaabbaabbaa
def FF : Nat := 0xbbbb0000bbbb0000
def FG : Nat := 0xbbbbbbbb00000000
def FH : Nat := 0xbbbbbbbbaaaaaaaa
def FI : Nat := 0xc0c0c0c0c0c0c0c0
def FJ : Nat := 0xc0c0c0c0cccccccc
def FK : Nat := 0xc0c0ffff00000000
def FL : Nat := 0xc0c0ffffc0c0c0c0
def FM : Nat := 0xc0ccc0ccc0ccc0cc
def FN : Nat := 0xc0f0c0f0c0f0c0f0
def FO : Nat := 0xc4c4c4c4c4c4c4c4
def FP : Nat := 0xc8c8c8c8c8c8c8c8
def FQ : Nat := 0xcc00cc0055005500
def FR : Nat := 0xcc00cc00c000c000
def FS : Nat := 0xcc00cc00cc00cc00
def FT : Nat := 0xcc00cc00cccccccc
def FU : Nat := 0xcc00cc00dd00dd00
def FV : Nat := 0xcc00cc00eeaaeeaa
def FW : Nat := 0xcc00cc00ff00ff00
def FX : Nat := 0xcc00cc00ffaaffaa
def FY : Nat := 0xcc00ffff00000000
def FZ : Nat := 0xcc00ffffcc00cc00
def GA : Nat := 0xcc44cc44cc44cc44
def GB : Nat := 0xcc88cc8888888888
def GC : Nat := 0xcc88cc88cc88cc88
def GD : Nat := 0xcc88cc88ffaaffaa
def GE : Nat := 0xccc0ccc000000000
def GF : Nat := 0xccc0ccc0ccc0ccc0
def GG : Nat := 0xccc0ffff00000000
def GH : Nat := 0xcccc0000cccc0000
def GI : Nat := 0xcccccccc00000000
def GJ : Nat := 0xcccccccc000c000c
def GK : Nat := 0xcccccccc00440044
def GM : Nat := 0xcccccccc00880088
def GN : Nat := 0xcccccccc00cc00cc
def GO : Nat := 0xcccccccc04040404
def GP : Nat := 0xcccccccc08080808
def GQ : Nat := 0xcccccccc0c000c00
def GR : Nat := 0xcccccccc44004400
def GS : Nat := 0xcccccccc44444444
def GT : Nat := 0xcccccccc88008800
def GU : Nat := 0xcccccccc88888888
def GV : Nat := 0xccccccccaaaaaaaa
def GW : Nat := 0xccccccccc0c0c0c0
def GX : Nat := 0xcccccccccc00cc00
def GY : Nat := 0xcccccccccccccccc
def GZ : Nat := 0xccccccccff00ff00
def HA : Nat := 0xccccffff00000000
def HB : Nat := 0xcceeccee00aa00aa
def HC : Nat := 0xccffccff00000000
def HD : Nat := 0xccffccff88aa88aa
def HE : Nat := 0xce0ace0ace0ace0a
def HF : Nat := 0xcececece0a0a0a0a
def HG : Nat := 0xcf00cf00cf00cf00
def HH : Nat := 0xcf0fcf0fcc00cc00
def HI : Nat := 0xcf8acf8acf8acf8a
def HJ : Nat := 0xcfcccfcc0f000f00
def HK : Nat := 0xcfcfcfcf00000000
def HL : Nat := 0xcfcfcfcf8a8a8a8a
def HM : Nat := 0xcfcfcfcfcf00cf00
def HN : Nat := 0xd0d0d0d0d0d0d0d0
def HO : Nat := 0xdcdcdcdcdcdcdcdc
def HP : Nat := 0xdd00dd0055005500
def HQ : Nat := 0xdd00dd00dd00dd00
def HR : Nat := 0xdd55dd55cc00cc00
def HS : Nat := 0xddccddcc55005500
def HT : Nat := 0xdddddddd00000000
def HU : Nat := 0xddddddddcccccccc
def HV : Nat := 0xe0e0e0e0e0e0e0e0
def HW : Nat := 0xeaeaeaeaeaeaeaea
def HX : Nat := 0xeeaaeeaacc00cc00
def HY : Nat := 0xeeaaeeaaeeaaeeaa
def HZ : Nat := 0xeeeeeeee00000000
def IA : Nat := 0xeeeeeeee00ee00ee
def IB : Nat := 0xeeeeeeeeaaaaaaaa
def IC : Nat := 0xeeeeeeeeeeeeeeee
def ID : Nat := 0xf000f000f000f000
def IE : Nat := 0xf030f030f030f030
def IF : Nat := 0xf0c0f0c0f0c0f0c0
def IG : Nat := 0xf0f00000f0f00000
def IH : Nat := 0xf0f0f0f000000000
def II : Nat := 0xf0f0f0f0f0f0f0f0
def IJ : Nat := 0xf0f0f0f0fcfcfcfc
def IK : Nat := 0xf0f0ffff00000000
def IL : Nat := 0xf0fff0ff00000000
def IM : Nat := 0xf2f2f2f2f2f2f2f2
def IN : Nat := 0xf300f300f300f300
def IO : Nat := 0xf3f0f3f0f3f0f3f0
def IP : Nat := 0xf4f4f4f4f4f4f4f4
def IQ : Nat := 0xf5f5f5f500000000
def IR : Nat := 0xfaaafaaafaaafaaa
def IS : Nat := 0xfafa0000aaaa0000
def IT : Nat := 0xfafa0000fafa0000
def IU : Nat := 0xfafafafa00000000
def IV : Nat := 0xfafafafaaaaaaaaa
def IW : Nat := 0xfafafafafafafafa
def IX : Nat := 0xfcccfcccfcccfccc
def IY : Nat := 0xfcf0fcf0fcf0fcf0
def IZ : Nat := 0xfcfcfcfc00000000
def JA : Nat := 0xfcfcfcfc00fc00fc
def JB : Nat := 0xfcfcfcfc30303030
def JC : Nat := 0xfcfcfcfcf0f0f0f0
def JD : Nat := 0xfcfcfcfcfcfcfcfc
def JE : Nat := 0xff000000ff000000
def JF : Nat := 0xff00440044004400
def JG : Nat := 0xff00ff0000000000
def JH : Nat := 0xff00ff0033003300
def JI : Nat := 0xff00ff0055005500
def JJ : Nat := 0xff00ff00cccccccc
def JK : Nat := 0xff00ff00ff00ff00
def JL : Nat := 0xff00ff00ffaaffaa
def JM : Nat := 0xff00ff00ffccffcc
def JN : Nat := 0xff00ffff00000000
def JO : Nat := 0xff0aff0a0a0a0a0a
def JP : Nat := 0xff0cff0cff0cff0c
def JQ : Nat := 0xff0fff0f00000000
def JR : Nat := 0xff22ff2222222222
def JS : Nat := 0xff22ff22ff22ff22
def JT : Nat := 0xff22ff22ffaaffaa
def JU : Nat := 0xff30ff3030303030
def JV : Nat := 0xff30ff30ff30ff30
def JW : Nat := 0xff33ff3300000000
def JX : Nat := 0xff33ff33ff00ff00
def JY : Nat := 0xff33ff33ffaaffaa
def JZ : Nat := 0xff44ff4444444444
def KA : Nat := 0xff55ff5500000000
def KB : Nat := 0xff55ff55cc44cc44
def KC : Nat := 0xff88ff8888888888
def KD : Nat := 0xffa0ffa0ffa0ffa0
def KE : Nat := 0xffaaffaa00000000
def KF : Nat := 0xffaaffaa0f0a0f0a
def KG : Nat := 0xffaaffaa33223322
def KH : Nat := 0xffaaffaaaaaaaaaa
def KI : Nat := 0xffaaffaacc88cc88
def KJ : Nat := 0xffaaffaaffaaffaa
def KK : Nat := 0xffccffcc00000000
def KL : Nat := 0xffccffccff00ff00
def KM : Nat := 0xffccffccffccffcc
def KN : Nat := 0xfff0fff000000000
def KO : Nat := 0xfff0fff033303330
def KP : Nat := 0xfff0fff0fff0fff0
def KQ : Nat := 0xffff000000000000
def KR : Nat := 0xffff000000ff0000
def KS : Nat := 0xffff00000f0f0000
def KT : Nat := 0xffff000033330000
def KU : Nat := 0xffff000055550000
def KV : Nat := 0xffff0000aaaa0000
def KW : Nat := 0xffff0000cccc0000
def KX : Nat := 0xffff0000f0f00000
def KY : Nat := 0xffff0000ff000000
def KZ : Nat := 0xffff0000ffff0000
def LA : Nat := 0xffff0000ffffaaaa
def LB : Nat := 0xffff0000ffffcccc
def LC : Nat := 0xffff0000fffff0f0
def LD : Nat := 0xffff0000ffffff00
def LE : Nat := 0xffff00ccffff00cc
def LF : Nat := 0xffff00ff00000000
def LG : Nat := 0xffff050500000000
def LH : Nat := 0xffff0f0f00000000
def LI : Nat := 0xffff444400000000
def LJ : Nat := 0xffff444444444444
def LK : Nat := 0xffff4444ffff4444
def LL : Nat := 0xffff555500000000
def LM : Nat := 0xffffaaaaaaaaaaaa
def LN : Nat := 0xffffaaaaffffaaaa
def LO : Nat := 0xffffc0c000000000
def LP : Nat := 0xffffc0c0c0c0c0c0
def LQ : Nat := 0xffffc0c0ffffc0c0
def LR : Nat := 0xffffcc0000000000
def LS : Nat := 0xffffcc00cc00cc00
def LT : Nat := 0xffffcc00ffffcc00
def LU : Nat := 0xffffcccc00000000
def LV : Nat := 0xffffccccffffcccc
def LW : Nat := 0xfffff0f000000000
def LX : Nat := 0xfffff0f0f0f0f0f0
def LY : Nat := 0xfffff0f0fffff0f0
def LZ : Nat := 0xfffff4f4f4f4f4f4
def MA : Nat := 0xfffffafaaaaaaaaa
def MB : Nat := 0xffffff0000000000
def MC : Nat := 0xffffff00ff00ff00
def MD : Nat := 0xffffff00ffffff00
def ME : Nat := 0xffffffff00000000
def MF : Nat := 0xffffffff0000aaaa
def MG : Nat := 0xffffffff0000f0f0
def MH : Nat := 0xffffffff0000ff00
def MI : Nat := 0xffffffff00aa00aa
def MJ : Nat := 0xffffffff00cc00cc
def MK : Nat := 0xffffffff00f000f0
def ML : Nat := 0xffffffff00ff0000
def MM : Nat := 0xffffffff0a0a0a0a
def MN : Nat := 0xffffffff0f000f00
def MO : Nat := 0xffffffff0f0f0000
def MP : Nat := 0xffffffff22222222
def MQ : Nat := 0xffffffff30303030
def MR : Nat := 0xffffffff33003300
def MS : Nat := 0xffffffff33330000
def MT : Nat := 0xffffffff44444444
def MU : Nat := 0xffffffff55005500
def MV : Nat := 0xffffffff88888888
def MW : Nat := 0xffffffffa0a0a0a0
def MX : Nat := 0xffffffffaa00aa00
def MY : Nat := 0xffffffffaaaa0000
def MZ : Nat := 0xffffffffaaaaaaaa
def NA : Nat := 0xffffffffc0c0c0c0
def NB : Nat := 0xffffffffcc00cc00
def NC : Nat := 0xffffffffcc44cc44
def ND : Nat := 0xffffffffcccccccc
def NE : Nat := 0xfffffffff000f000
def NF : Nat := 0xfffffffff0f0f0f0
def NG : Nat := 0xffffffffff00ff00
def NH : Nat := 0xffffffffffff0000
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
def n0_d1 := [[EM,GY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[EK,ES,GY],[BF,ES,GY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [1]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[ES,GY,II]]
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
def n1_d1 := [[EE,EK],[BF,BV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 2 = n1_d1.length := by decide +kernel
def n1_d2 := [[EE,ES,II],[BF,ES,GY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 2) (nx := n1_x1) (hintWords 2 512 [2]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[ES,GY,II]]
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
def n2_T : Nat := 0xacacacacacacacac
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,32,0x80]
def n2_QM : List Nat := [1,2,16,64]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d2 := [[ES,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 1 = n2_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 :=
  lowSearch n2_B n2_l2 (by decide +kernel)
def n3_T : Nat := 0x1bb01bb01bb01bb0
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n3_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s2 : SliceProp true n3_R n3_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n3_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s3 : SliceProp true n3_R n3_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n3_B n2_B n2_L (by decide +kernel)
def n3_Z : List SliceD := [(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,3,[2,1,0],true)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n3_s0
  · exact n3_s1
  · exact n3_s2
  · exact n3_s3
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[2]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [16,32,0x80,0x100,0x200,0x800,0x1000]
def n3_QM : List Nat := [1,2,4,8,64,0x400,0x2000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,3,4,1,5,2,6]
def n3_d3 := [[EL,ES,GY,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
def n3_d4 := [[EK,ES,GY,II,JK],[DM,ES,GY,II,JK],[ES,GY,ID,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 1) (nx := n3_x3) (hintWords 16 128 [0x3684201]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 3 = n3_d4.length := by decide +kernel
def n3_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5 : LevelN true n3_T 5 n3_d5 :=
  levelStep_fast (nl := 3) (nx := n3_x4) (hintWords 16 128 [0x343904400330b44a8337000100]) n3_cfg n3_l4 n3_len4 rfl (by decide +kernel)
def n3_x5 := toC16 n3_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len5 : 1 = n3_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 6 :=
  lowSearch n3_B n3_l5 (by decide +kernel)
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
def n4_d1 := [[ES,FI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2 := [[ES,FI,GY],[ES,FI],[BL,ES,GY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 512 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 3 = n4_d2.length := by decide +kernel
def n4_d3 := [[ES,GY,II]]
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
def n5_T : Nat := 0x9898989898989898
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,16,0x80]
def n5_QM : List Nat := [1,2,4,32,64]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 31 3 5 32 0x421 0x7fff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d1 := [[CC,ES]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1 : LevelN true n5_T 1 n5_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2 := [[ES,GY,IW],[BY,ES,GY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2 : LevelN true n5_T 2 n5_d2 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 512 [0]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 2 = n5_d2.length := by decide +kernel
def n5_d3 := [[ES,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3 : LevelN true n5_T 3 n5_d3 :=
  levelStep_fast (nl := 2) (nx := n5_x2) (hintWords 4 256 [0x6c]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)
def n6_T : Nat := 0x3cdc3cdc3cdc3cdc
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n6_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s1 : SliceProp true n6_R n6_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n6_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s2 : SliceProp true n6_R n6_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n6_B n5_B n5_L (by decide +kernel)
def n6_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[1,3,0],true)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n6_s0
  · exact n6_s1
  · exact n6_s2
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,0,2)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,16,64,0x80,0x400,0x800,0x1000,0x2000]
def n6_QM : List Nat := [1,2,32,0x100,0x200,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,2,1,4,3,5]
def n6_d3 := [[ES,GY,IE,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
def n6_d4 := [[ES,FS,GY,II,JK],[ES,GY,II,JK,KM],[AR,ES,GY,II,JK],[CE,ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 1) (nx := n6_x3) (hintWords 8 170 [0x6e4082c1]) n6_cfg n6_l3 n6_len3 rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 4 = n6_d4.length := by decide +kernel
def n6_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l5 : LevelN true n6_T 5 n6_d5 :=
  levelStep_fast (nl := 4) (nx := n6_x4) (hintWords 16 128 [0x22222298762222000100200000000100]) n6_cfg n6_l4 n6_len4 rfl (by decide +kernel)
def n6_x5 := toC16 n6_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len5 : 1 = n6_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 6 :=
  lowSearch n6_B n6_l5 (by decide +kernel)
def n7_T : Nat := 0x2e2e2e2e2e2e2e2e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,32]
def n7_QM : List Nat := [1,16,64,0x80]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d2 := [[ES,GY,II]]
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
def n8_d1 := [[GY,HV],[HO,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1 : LevelN true n8_T 1 n8_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2 := [[GY,IC,II],[BV,GY,II],[EK,GY,II],[DM,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2 : LevelN true n8_T 2 n8_d2 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 512 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3 := [[ES,GY,II]]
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
def n9_T : Nat := 0x2ce02ce02ce02ce0
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n9_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s3 : SliceProp true n9_R n9_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
  · exact n9_s3
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n9_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [1,2,5,0,3,7,6,4]
def n9_d3 := [[ES,FI,FS,II],[ES,GY,HG,II],[BY,ES,FS,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x175]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 3 = n9_d3.length := by decide +kernel
def n9_d4 := [[ES,FI,GY,II,JK],[BY,ES,GY,II,JK],[ES,FS,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4 : LevelN true n9_T 4 n9_d4 :=
  levelStep_fast (nl := 3) (nx := n9_x3) (hintWords 16 128 [0xa811575755575a91238432]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 3 = n9_d4.length := by decide +kernel
def n9_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5 : LevelN true n9_T 5 n9_d5 :=
  levelStep_fast (nl := 3) (nx := n9_x4) (hintWords 16 128 [0x1011111a190081111220032232222]) n9_cfg n9_l4 n9_len4 rfl (by decide +kernel)
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 :=
  lowSearch n9_B n9_l5 (by decide +kernel)
def n10_T : Nat := 0x88fa88fa88fa88fa
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n10_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d3 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0x88b888b888b888b8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n11_B n7_B n7_L (by decide +kernel)
def n11_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n11_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0]
def n11_d3 := [[ES,GY,II,JK]]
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
def n12_T : Nat := 0x98b898b898b898b8
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n12_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n12_B n5_B n5_L (by decide +kernel)
def n12_Z : List SliceD := [(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n12_s0
  · exact n12_s1
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x8000]
def n12_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,1,2,3]
def n12_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x41e4]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)
def n13_T : Nat := 0x2cec2cec2cec2cec
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n13_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n13_B n7_B n7_L (by decide +kernel)
def n13_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n13_s0
  · exact n13_s1
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n13_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [1,0,2,3]
def n13_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4 : LevelN true n13_T 4 n13_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x5e50]) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 1 = n13_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 :=
  lowSearch n13_B n13_l4 (by decide +kernel)
def n14_T : Nat := 0xaea0aea0aea0aea
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n14_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d3 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0xac00ac00ac00ac0
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n15_B n8_B n8_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [64,0x80,0x200,0x800]
def n15_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,1,2,3,4]
def n15_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)
def n16_T : Nat := 0x888888fa888888fa
def n16_R : List Nat := [0,1,2,3,4]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n16_B n10_B n10_L (by decide +kernel)
def n16_Z : List SliceD := [(0xff00ff,4,[0,1,2,4],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,3,4,5,6,7,11,15,19,23,27,31],[0,2,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n16_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0]
def n16_d4 := [[ES,GY,II,JK,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0x606060606060606
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4]
def n17_QM : List Nat := [1,8,16,32,64,0x80]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 63 2 6 64 65 0xfff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d1 := [[IW,JD],[BF,BL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1 : LevelN true n17_T 1 n17_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 2 = n17_d1.length := by decide +kernel
def n17_d2 := [[ES,II,JD],[BF,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 2) (nx := n17_x1) (hintWords 2 512 [2]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 2 = n17_d2.length := by decide +kernel
def n17_d3 := [[ES,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 2) (nx := n17_x2) (hintWords 4 256 [0xc6]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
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
def n18_d1 := [[ES,FB],[HW,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1 : LevelN true n18_T 1 n18_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 2 = n18_d1.length := by decide +kernel
def n18_d2 := [[ES,IC,II],[DF,ES,II],[ES,FI,II],[BY,ES,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2 : LevelN true n18_T 2 n18_d2 :=
  levelStep_fast (nl := 2) (nx := n18_x1) (hintWords 2 512 [2]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 4 = n18_d2.length := by decide +kernel
def n18_d3 := [[ES,GY,II]]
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
def n19_T : Nat := 0x38c038c038c038c
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n19_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n19_B n18_B n18_L (by decide +kernel)
def n19_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n19_s0
  · exact n19_s1
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(2,1,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,0x80,0x100,0x200]
def n19_QM : List Nat := [1,2,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,5,8,2,3,4,6,7,9,10,11]
def n19_d3 := [[ES,GY,II,JV],[ES,GY,HG,II],[ES,GY,IY,JK],[CA,ES,GY,JK],[ES,GY,IF,JK],[BQ,ES,GY,JK],[AR,CE,ES,II],[ES,II,IX,JK],[BM,ES,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x85]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 9 = n19_d3.length := by decide +kernel
def n19_d4 := [[ES,FI,GY,II,JK],[ES,GY,II,JD,JK],[BL,ES,GY,II,JK],[BY,ES,GY,II,JK],[ES,FS,GY,II,JK],[ES,GY,II,JK,KM],[AR,ES,GY,II,JK],[CE,ES,GY,II,JK],[ES,GY,ID,II,JK],[ES,GY,II,JK,KP],[AV,ES,GY,II,JK],[BN,ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 9) (nx := n19_x3) (hintWords 32 102 [0x16a004200813499c019003208230081ee004cd600240042018820]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 12 = n19_d4.length := by decide +kernel
def n19_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5 : LevelN true n19_T 5 n19_d5 :=
  levelStep_fast (nl := 12) (nx := n19_x4) (hintWords 32 102 [0x2f6ad2728c1ee6b00000400080000002000000]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_x5 := toC16 n19_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len5 : 1 = n19_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 :=
  lowSearch n19_B n19_l5 (by decide +kernel)
def n20_T : Nat := 0x3e3e3e3e3e3e3e3e
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,16,32]
def n20_QM : List Nat := [1,64,0x80]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 7 5 3 8 0x1249 0x7fff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d1 := [[GY,IM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1 : LevelN true n20_T 1 n20_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2 := [[GY,IC,II],[BF,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2 : LevelN true n20_T 2 n20_d2 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 512 [1]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 2 = n20_d2.length := by decide +kernel
def n20_d3 := [[ES,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 2) (nx := n20_x2) (hintWords 4 256 [0x6c]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0xbb80bb80bb80bb8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n21_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n21_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n21_B n2_B n2_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(2,0,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[2]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,16,32,0x80,0x100,0x200,0x800]
def n21_QM : List Nat := [1,2,4,64,0x400,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,2,3,1,5,4,6]
def n21_d3 := [[ES,GY,II,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
def n21_d4 := [[ES,GY,II,JD,JK],[AR,ES,GY,II,JK],[ES,GY,II,JK,KP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 1) (nx := n21_x3) (hintWords 16 128 [0x2628104]) n21_cfg n21_l3 n21_len3 rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 3 = n21_d4.length := by decide +kernel
def n21_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5 : LevelN true n21_T 5 n21_d5 :=
  levelStep_fast (nl := 3) (nx := n21_x4) (hintWords 16 128 [0x329238a32b7230032002100000]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)
def n22_T : Nat := 0xbf80bf80bf80bf8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n22_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n22_B n2_B n2_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(2,0,1),(1,2,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(0,1,2)]),(1,[(2,0,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800]
def n22_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,2,1,3,4,5,6,7,8,9]
def n22_d3 := [[ES,GY,II,JP],[ES,GY,II,IN],[BL,ES,II,JP],[BL,ES,II,IN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xb2c]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 4 = n22_d3.length := by decide +kernel
def n22_d4 := [[ES,II,JD,JK],[BL,ES,GY,II,JK],[BL,ES,II,JK],[ES,FS,GY,II,JK],[AR,ES,GY,II,JK],[ES,GY,II,JK,KP],[BN,ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 4) (nx := n22_x3) (hintWords 16 128 [0x9811dc0076076ba23010011]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 7 = n22_d4.length := by decide +kernel
def n22_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5 : LevelN true n22_T 5 n22_d5 :=
  levelStep_fast (nl := 7) (nx := n22_x4) (hintWords 32 102 [0x2017840e0340c5a8011084208c421044200062]) n22_cfg n22_l4 n22_len4 rfl (by decide +kernel)
def n22_x5 := toC16 n22_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len5 : 1 = n22_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 :=
  lowSearch n22_B n22_l5 (by decide +kernel)
def n23_T : Nat := 0xeacaeacaeacaeaca
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n23_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := []
def n23_d3 := [[ES,GY,II,JK]]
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
def n24_T : Nat := 0x6e006e006e006e
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n24_B n0_B n0_L (by decide +kernel)
def n24_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,32,64]
def n24_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [2,0,1,3,4]
def n24_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x124a3488]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0x1aba1aba1aba1aba
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n25_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n25_B n2_B n2_L (by decide +kernel)
def n25_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n25_s0
  · exact n25_s1
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n25_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [3,0,1,2]
def n25_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)
def n26_T : Nat := 0xacecacecacecacec
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := []
def n26_d3 := [[ES,GY,II,JK]]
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
def n27_T : Nat := 0x38c8f8c038c8f8c
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,5,[1,3,4,2],false) :=
  mkSlice (w := 0) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n27_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n27_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n27_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0xffff,4,[1,0,3,2],false) :=
  mkSlice (w := 0) n27_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s5 : SliceProp true n27_R n27_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n27_B n19_B n19_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,5,[1,3,4,2],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x5050505,4,[1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff,4,[1,0,3,2],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
  · exact n27_s4
  · exact n27_s5
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(3,[]),(1,[]),(2,[]),(5,[(0,1,3)]),(5,[(3,1,3)]),(5,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[2,3,7,8,9,10,11,15,18,19,23,24,25],[0,1,4,5,6,12,13,14,16,17,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,0x80,0x100,0x200,0x400,0x800,0x8000,0x40000,0x80000,0x800000,0x1000000,0x2000000]
def n27_QM : List Nat := [1,2,16,32,64,0x1000,0x2000,0x4000,0x10000,0x20000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 8 8 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,2,4,1,7,3,5,6]
def n27_d6 := [[ES,GY,II,JK,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6 : LevelN true n27_T 6 n27_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x5fae4c86250fff9c95924201090600018000]) n27_cfg (LevelN_nil true n27_T 5) rfl rfl (by decide +kernel)
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 1 = n27_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 7 :=
  lowSearch n27_B n27_l6 (by decide +kernel)
def n28_T : Nat := 0xaa80aa80aa80aa8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n20_B n20_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,32,0x80,0x200,0x800]
def n28_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,3,4]
def n28_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)
def n29_T : Nat := 0x3cec3cec3cec3cec
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n29_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n29_B n20_B n20_L (by decide +kernel)
def n29_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n29_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,2,1,4,3,5]
def n29_d3 := [[ES,GY,IE,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
def n29_d4 := [[ES,FS,GY,II,JK],[ES,GY,II,JK,KM],[AR,ES,GY,II,JK],[CE,ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 1) (nx := n29_x3) (hintWords 8 170 [0x22e4410c8]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 4 = n29_d4.length := by decide +kernel
def n29_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5 : LevelN true n29_T 5 n29_d5 :=
  levelStep_fast (nl := 4) (nx := n29_x4) (hintWords 16 128 [0x22222298762222010000000020010000]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)
def n30_T : Nat := 0xeac8eac8eac8eac8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n30_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := []
def n30_d3 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)
def n31_T : Nat := 0x2e002e002e002e
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,32]
def n31_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := []
def n31_d3 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)
def n32_T : Nat := 0x88b088b088b088b0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n32_B n7_B n7_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n32_s0
  · exact n32_s1
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [16,32,0x80,0x800,0x8000]
def n32_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,1]
def n32_d3 := [[EE,GY,II,JK],[AV,ES,GY,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 2 = n32_d3.length := by decide +kernel
def n32_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4 : LevelN true n32_T 4 n32_d4 :=
  levelStep_fast (nl := 2) (nx := n32_x3) (hintWords 4 256 [0xd2]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)
def n33_T : Nat := 0xeaaac08aeaaac08a
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaaaaaa,4,[3,2,1,4],true) :=
  mkSlice (w := 1) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n33_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n33_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xffff,5,[1,2,0,3],false) :=
  mkSlice (w := 0) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaaaaaa,4,[3,2,1,4],true),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff,5,[1,2,0,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[(2,2,3)]),(3,[]),(3,[(0,0,1)]),(3,[(3,0,1)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,3,7,14,15,17,19,21,23,25,27,29,30,31],[0,2,4,5,6,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n33_QM : List Nat := [1,4,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 7 7 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [4,1,2,0,5,3,6]
def n33_d3 := [[ES,FI,KD,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
def n33_d4 := [[ES,GY,II,KD,KZ],[DY,ES,GY,II,KZ],[EK,ES,FI,JK,KZ],[Q,ES,FI,II,JK],[Q,BY,ES,II,JK],[ES,GY,II,JK,LQ],[ES,FI,II,JK,LQ],[AV,ES,FI,JK,KZ],[BY,ES,ID,JK,KZ],[ES,GY,IE,JK,KZ],[ES,GY,II,JK,LE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 1) (nx := n33_x3) (hintWords 8 170 [63]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 11 = n33_d4.length := by decide +kernel
def n33_d5 := [[EE,ES,GY,II,JK,KZ],[EK,ES,GY,II,JK,KZ],[EN,ES,GY,II,JK,KZ],[AP,ES,GY,II,JK,KZ],[Q,ES,GY,II,JK],[ES,FI,GY,II,JK,KZ],[ES,FI,II,JK,KZ],[BY,ES,II,JK,KZ],[ES,FS,GY,II,JK,KZ],[AR,ES,GY,II,JK,KZ],[ES,GY,ID,II,JK,KZ],[AV,ES,GY,II,JK,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5 : LevelN true n33_T 5 n33_d5 :=
  levelStep_fast (nl := 11) (nx := n33_x4) (hintWords 32 102 [0xe79230085eb308411142e095a1128a14888c5a8041a507]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 12 = n33_d5.length := by decide +kernel
def n33_d6 := [[ES,GY,II,JK,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6 : LevelN true n33_T 6 n33_d6 :=
  levelStep_fast (nl := 12) (nx := n33_x5) (hintWords 32 102 [0x21084090240c831110441404f708216b00b20084028090040800807]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 1 = n33_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 7 :=
  lowSearch n33_B n33_l6 (by decide +kernel)
def n34_T : Nat := 0xaefcaefcaefcaefc
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n34_B n2_B n2_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n34_s0
  · exact n34_s1
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n34_QM : List Nat := [1,2,0x100,0x1000,0x4000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,1]
def n34_d3 := [[DN,GY,II,JK],[ES,II,JD,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 2 = n34_d3.length := by decide +kernel
def n34_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 2) (nx := n34_x3) (hintWords 4 256 [0x78]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x99b899b899b899b8
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n35_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n35_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n35_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n35_B n2_B n2_L (by decide +kernel)
def n35_Z : List SliceD := [(0x3333,3,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[3,1,0],true),(0xff,3,[0,2,1],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(1,[(1,0,2)]),(2,[(3,0,2)]),(2,[]),(2,[(1,0,1),(0,2,3)]),(1,[(1,1,2),(3,0,3)]),(2,[(1,0,1)]),(1,[(1,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def n35_QM : List Nat := [1,2,4,64,0x200,0x400,0x2000,0x4000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,2,1,5,6,7,8,9,3,4]
def n35_d3 := [[EO,GY,II,JK],[DP,GY,II,JK],[EO,GY,II,KM],[DP,GY,II,KM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 4 = n35_d3.length := by decide +kernel
def n35_d4 := [[ES,GY,IC,II,JK],[BV,ES,GY,II,JK],[ES,GY,II,JK,KJ],[AP,ES,GY,II,JK],[ES,GY,II,JK,KM],[ES,GY,II,KM],[CE,ES,GY,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 4) (nx := n35_x3) (hintWords 16 128 [0x1101981000dc25981ba43]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 7 = n35_d4.length := by decide +kernel
def n35_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 7) (nx := n35_x4) (hintWords 32 102 [0x22114418040f70042014400b5811084202d40]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0x99b8ddf899b8ddf8
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n36_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xf0f0f0f,5,[1,0,3,4],false) :=
  mkSlice (w := 0) n36_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xf0f0f0f0,5,[3,4,1,0],true) :=
  mkSlice (w := 4) n36_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xff00ff,4,[0,2,1,4],false) :=
  mkSlice (w := 0) n36_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xf000f00,4,[4,0,1],true) :=
  mkSlice (w := 8) n36_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s5 : SliceProp true n36_R n36_T (0xffff,5,[1,2,3,0],false) :=
  mkSlice (w := 0) n36_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s6 : SliceProp true n36_R n36_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n36_B n35_B n35_L (by decide +kernel)
def n36_Z : List SliceD := [(0x3333,3,[2,3,0],false),(0xf0f0f0f,5,[1,0,3,4],false),(0xf0f0f0f0,5,[3,4,1,0],true),(0xff00ff,4,[0,2,1,4],false),(0xf000f00,4,[4,0,1],true),(0xffff,5,[1,2,3,0],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
  · exact n36_s5
  · exact n36_s6
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(6,[(1,0,1)]),(6,[(2,0,1)]),(1,[]),(4,[]),(5,[]),(6,[]),(2,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[3,4,5,6,7,8,10,11,12,14,15,19,20,21,23,24,27,28,31],[0,1,2,9,13,16,17,18,22,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,16,32,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def n36_QM : List Nat := [1,2,4,0x200,0x2000,0x10000,0x20000,0x40000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 9 9 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,4,1,6,5,7,2,3,8]
def n36_d6 := [[ES,GY,II,JK,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x161044014484107006010514040606760155144440320]) n36_cfg (LevelN_nil true n36_T 5) rfl rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 1 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 :=
  lowSearch n36_B n36_l6 (by decide +kernel)
def n37_T : Nat := 0x8888bbf88888bbf8
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x55555555,4,[2,3,1,4],false) :=
  mkSlice (w := 0) n37_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n37_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xf0f0f0f0,4,[4,3,1,0],true) :=
  mkSlice (w := 4) n37_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xf000f00,3,[4,1,0],true) :=
  mkSlice (w := 8) n37_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xffff,5,[0,2,3,1],false) :=
  mkSlice (w := 0) n37_B n34_B n34_L (by decide +kernel)
def n37_Z : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[4,3,1,0],true),(0xf000f00,3,[4,1,0],true),(0xffff,5,[0,2,3,1],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[(3,0,3)]),(3,[]),(1,[]),(2,[]),(4,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[3,4,5,6,7,8,9,11,12,13,15,19,23,27,31],[0,1,2,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n37_QM : List Nat := [1,2,4,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 6 6 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [2,3,0,1,4,5]
def n37_d5 := [[ES,GY,II,JK,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5 : LevelN true n37_T 5 n37_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xa9c688]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)
def n38_T : Nat := 0x8a808a808a808a8
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,32,0x80,0x800]
def n38_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d3 := [[ES,GY,II,JK]]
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
def n39_T : Nat := 0x388038803880388
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n39_B n18_B n18_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,0x80,0x100,0x200]
def n39_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3,4]
def n39_d4 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)
def n40_T : Nat := 0x2ef02ef02ef02ef0
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n40_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n40_B n7_B n7_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,1,2)]),(0,[(3,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n40_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,2,1,3,6,7,8,9,4,5]
def n40_d3 := [[ES,GY,IO,JK],[ES,FN,GY,JK],[CE,ES,IO,JK],[CE,ES,FN,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3 : LevelN true n40_T 3 n40_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 4 = n40_d3.length := by decide +kernel
def n40_d4 := [[ES,GY,II,JD,JK],[BY,ES,GY,II,JK],[ES,FS,II,JK],[CE,ES,GY,II,JK],[CE,ES,II,JK],[ES,GY,ID,II,JK],[BN,ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 4) (nx := n40_x3) (hintWords 16 128 [0x1100dc89098ba2310110054]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 7 = n40_d4.length := by decide +kernel
def n40_d5 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 7) (nx := n40_x4) (hintWords 32 102 [0x2010bdcd005805814010821188421080310840]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)
def n41_T : Nat := 0xacfcacfcacfcacfc
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n41_B n7_B n7_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n41_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0]
def n41_d3 := [[ES,GY,II,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)
def n42_T : Nat := 0x38bcc88038bcc88
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x55555555,5,[3,1,2,4],false) :=
  mkSlice (w := 0) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaaaaaa,5,[1,2,4,3],false) :=
  mkSlice (w := 1) n42_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xc0c0c0c,3,[0,3,4],false) :=
  mkSlice (w := 2) n42_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xf0f0f0f,6,[0,3,4,1],false) :=
  mkSlice (w := 0) n42_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xf0f0f0f0,4,[1,0,3,4],false) :=
  mkSlice (w := 4) n42_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xff00ff,4,[0,1,4,2],false) :=
  mkSlice (w := 0) n42_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s6 : SliceProp true n42_R n42_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n42_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s7 : SliceProp true n42_R n42_T (0xffff0000,4,[3,2,1,0],true) :=
  mkSlice (w := 16) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0xc0c0c0c,3,[0,3,4],false),(0xf0f0f0f,6,[0,3,4,1],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,4,[0,1,4,2],false),(0x55005500,4,[1,2,4],false),(0xffff0000,4,[3,2,1,0],true)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
  · exact n42_s6
  · exact n42_s7
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(4,[]),(7,[]),(0,[]),(1,[]),(3,[]),(3,[(0,1,3)]),(6,[]),(3,[(0,2,3)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[3,7,10,11,14,15,16,17,19,23,24,25],[0,1,2,4,5,6,8,9,12,13,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [8,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x80000,0x800000,0x1000000,0x2000000]
def n42_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x1000,0x2000,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 10 10 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,4,2,1,3,6,8,5,7,9]
def n42_d6 := [[ES,GY,II,JK,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6 : LevelN true n42_T 6 n42_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x81316232602021033918807160262043341445410220540044]) n42_cfg (LevelN_nil true n42_T 5) rfl rfl (by decide +kernel)
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)
def n43_T : Nat := 0x33ff01c5c580c580
def n43_R : List Nat := [0,1,2,3,4,5]
def n43_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,33,49),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x3333333333333333,5,[5,4,3,0,2],false) :=
  mkSlice (w := 0) n43_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xf0f0f0f0f0f0f0f,7,[4,5,0,3,1],false) :=
  mkSlice (w := 0) n43_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xff00ff00ff00ff,7,[5,1,2,0,4],false) :=
  mkSlice (w := 0) n43_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xff00ff00ff00ff00,7,[1,5,0,2,4],true) :=
  mkSlice (w := 8) n43_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s4 : SliceProp true n43_R n43_T (0xffff,5,[1,2,3,0],false) :=
  mkSlice (w := 0) n43_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s5 : SliceProp true n43_R n43_T (0xffffffff00000000,6,[3,1,0,2,4],true) :=
  mkSlice (w := 32) n43_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s6 : SliceProp true n43_R n43_T (0x1111111111111111,4,[5,4,3,2],false) :=
  mkSlice (w := 0) n43_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s7 : SliceProp true n43_R n43_T (0x8888888888888888,4,[2,4,5,3],false) :=
  mkSlice (w := 3) n43_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s8 : SliceProp true n43_R n43_T (0x50500000505,4,[3,5,1],false) :=
  mkSlice (w := 0) n43_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s9 : SliceProp true n43_R n43_T (0x5050505050505050,6,[4,1,5,3],false) :=
  mkSlice (w := 4) n43_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s10 : SliceProp true n43_R n43_T (0xa0a0a0a0a0a0a0a0,5,[4,1,5,3],false) :=
  mkSlice (w := 5) n43_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s11 : SliceProp true n43_R n43_T (0x5500550055005500,5,[5,1,2,4],true) :=
  mkSlice (w := 8) n43_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s12 : SliceProp true n43_R n43_T (0xaa00aa00aa00aa00,5,[2,4,5,1],false) :=
  mkSlice (w := 9) n43_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s13 : SliceProp true n43_R n43_T (0x555500005555,6,[1,2,3,5],false) :=
  mkSlice (w := 0) n43_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s14 : SliceProp true n43_R n43_T (0x5555000055550000,6,[2,5,3,1],false) :=
  mkSlice (w := 16) n43_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s15 : SliceProp true n43_R n43_T (0xaaaa0000aaaa0000,5,[2,5,1,3],false) :=
  mkSlice (w := 17) n43_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s16 : SliceProp true n43_R n43_T (0x5555555500000000,4,[3,1,2,4],true) :=
  mkSlice (w := 32) n43_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s17 : SliceProp true n43_R n43_T (0xaaaaaaaa00000000,4,[4,2,1,3],false) :=
  mkSlice (w := 33) n43_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s18 : SliceProp true n43_R n43_T (0x303030303030303,4,[5,4,3,0],false) :=
  mkSlice (w := 0) n43_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s19 : SliceProp true n43_R n43_T (0xc0c0c0c0c0c0c0c,6,[4,5,0,3],false) :=
  mkSlice (w := 2) n43_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s20 : SliceProp true n43_R n43_T (0xc0c00000c0c0,4,[0,3,5],false) :=
  mkSlice (w := 6) n43_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s21 : SliceProp true n43_R n43_T (0xcc00cc00cc00cc,4,[5,2,0,4],false) :=
  mkSlice (w := 2) n43_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s22 : SliceProp true n43_R n43_T (0xcccc0000cccc,6,[2,0,3,5],false) :=
  mkSlice (w := 2) n43_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s23 : SliceProp true n43_R n43_T (0xcccc0000cccc0000,6,[2,0,5,3],false) :=
  mkSlice (w := 18) n43_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s24 : SliceProp true n43_R n43_T (0xcccc,3,[2,3,0],false) :=
  mkSlice (w := 2) n43_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s25 : SliceProp true n43_R n43_T (0xf000f000f000f0,4,[1,5,4,0],false) :=
  mkSlice (w := 4) n43_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s26 : SliceProp true n43_R n43_T (0xf000f000f000f00,4,[1,0,5,4],true) :=
  mkSlice (w := 8) n43_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s27 : SliceProp true n43_R n43_T (0x5000500050005000,4,[4,1,5],false) :=
  mkSlice (w := 12) n43_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s28 : SliceProp true n43_R n43_T (0xf0f00000f0f,5,[3,5,1,0],false) :=
  mkSlice (w := 0) n43_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s29 : SliceProp true n43_R n43_T (0xf0f00000f0f0,5,[1,0,3,5],false) :=
  mkSlice (w := 4) n43_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s30 : SliceProp true n43_R n43_T (0xf0f00000f0f0000,5,[5,0,3,1],false) :=
  mkSlice (w := 16) n43_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s31 : SliceProp true n43_R n43_T (0xf0f00000f0f00000,6,[0,5,1,3],false) :=
  mkSlice (w := 20) n43_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s32 : SliceProp true n43_R n43_T (0xf0f0f0f00f0f0f0f,7,[4,2,0,1,3],false) :=
  mkEqSlice (src := 2) (dst := 5) n43_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s33 : SliceProp true n43_R n43_T (0x5050505000000000,3,[4,1,3],false) :=
  mkSlice (w := 36) n43_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s34 : SliceProp true n43_R n43_T (0xff000000ff,5,[1,2,5,0],false) :=
  mkSlice (w := 0) n43_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s35 : SliceProp true n43_R n43_T (0xff000000ff00,5,[5,0,2,1],true) :=
  mkSlice (w := 8) n43_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s36 : SliceProp true n43_R n43_T (0xff000000ff000000,6,[1,5,0,2],true) :=
  mkSlice (w := 24) n43_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s37 : SliceProp true n43_R n43_T (0xff00,3,[0,2,1],true) :=
  mkSlice (w := 8) n43_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s38 : SliceProp true n43_R n43_T (0xff00ff00000000,4,[0,2,1,4],true) :=
  mkSlice (w := 32) n43_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s39 : SliceProp true n43_R n43_T (0xffff0000,5,[1,2,3,0],false) :=
  mkSlice (w := 16) n43_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s40 : SliceProp true n43_R n43_T (0xffff00000000,5,[3,0,2,1],true) :=
  mkSlice (w := 32) n43_B n34_B n34_L (by decide +kernel)
def n43_Z : List SliceD := [(0x3333333333333333,5,[5,4,3,0,2],false),(0xf0f0f0f0f0f0f0f,7,[4,5,0,3,1],false),(0xff00ff00ff00ff,7,[5,1,2,0,4],false),(0xff00ff00ff00ff00,7,[1,5,0,2,4],true),(0xffff,5,[1,2,3,0],false),(0xffffffff00000000,6,[3,1,0,2,4],true),(0x1111111111111111,4,[5,4,3,2],false),(0x8888888888888888,4,[2,4,5,3],false),(0x50500000505,4,[3,5,1],false),(0x5050505050505050,6,[4,1,5,3],false),(0xa0a0a0a0a0a0a0a0,5,[4,1,5,3],false),(0x5500550055005500,5,[5,1,2,4],true),(0xaa00aa00aa00aa00,5,[2,4,5,1],false),(0x555500005555,6,[1,2,3,5],false),(0x5555000055550000,6,[2,5,3,1],false),(0xaaaa0000aaaa0000,5,[2,5,1,3],false),(0x5555555500000000,4,[3,1,2,4],true),(0xaaaaaaaa00000000,4,[4,2,1,3],false),(0x303030303030303,4,[5,4,3,0],false),(0xc0c0c0c0c0c0c0c,6,[4,5,0,3],false),(0xc0c00000c0c0,4,[0,3,5],false),(0xcc00cc00cc00cc,4,[5,2,0,4],false),(0xcccc0000cccc,6,[2,0,3,5],false),(0xcccc0000cccc0000,6,[2,0,5,3],false),(0xcccc,3,[2,3,0],false),(0xf000f000f000f0,4,[1,5,4,0],false),(0xf000f000f000f00,4,[1,0,5,4],true),(0x5000500050005000,4,[4,1,5],false),(0xf0f00000f0f,5,[3,5,1,0],false),(0xf0f00000f0f0,5,[1,0,3,5],false),(0xf0f00000f0f0000,5,[5,0,3,1],false),(0xf0f00000f0f00000,6,[0,5,1,3],false),(0xf0f0f0f00f0f0f0f,7,[4,2,0,1,3],false),(0x5050505000000000,3,[4,1,3],false),(0xff000000ff,5,[1,2,5,0],false),(0xff000000ff00,5,[5,0,2,1],true),(0xff000000ff000000,6,[1,5,0,2],true),(0xff00,3,[0,2,1],true),(0xff00ff00000000,4,[0,2,1,4],true),(0xffff0000,5,[1,2,3,0],false),(0xffff00000000,5,[3,0,2,1],true)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
  · exact n43_s4
  · exact n43_s5
  · exact n43_s6
  · exact n43_s7
  · exact n43_s8
  · exact n43_s9
  · exact n43_s10
  · exact n43_s11
  · exact n43_s12
  · exact n43_s13
  · exact n43_s14
  · exact n43_s15
  · exact n43_s16
  · exact n43_s17
  · exact n43_s18
  · exact n43_s19
  · exact n43_s20
  · exact n43_s21
  · exact n43_s22
  · exact n43_s23
  · exact n43_s24
  · exact n43_s25
  · exact n43_s26
  · exact n43_s27
  · exact n43_s28
  · exact n43_s29
  · exact n43_s30
  · exact n43_s31
  · exact n43_s32
  · exact n43_s33
  · exact n43_s34
  · exact n43_s35
  · exact n43_s36
  · exact n43_s37
  · exact n43_s38
  · exact n43_s39
  · exact n43_s40
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(0,[]),(6,[]),(25,[]),(18,[]),(26,[]),(10,[]),(24,[]),(5,[]),(11,[]),(15,[]),(28,[]),(3,[]),(4,[]),(13,[]),(36,[]),(22,[]),(9,[]),(1,[]),(12,[]),(20,[]),(7,[]),(17,[]),(2,[]),(33,[]),(38,[]),(37,[]),(2,[(0,0,1)]),(34,[]),(1,[(0,1,4)]),(3,[(2,0,1)]),(8,[]),(29,[]),(3,[(0,1,4)]),(40,[]),(30,[]),(1,[(3,0,1)]),(3,[(2,1,4)]),(23,[]),(39,[]),(27,[]),(13,[(0,0,2)]),(2,[(0,1,3)]),(13,[(0,0,3)]),(1,[(0,1,3)]),(13,[(0,2,3)]),(14,[(0,1,2)]),(21,[]),(14,[]),(19,[]),(10,[(0,2,3)]),(1,[(1,2,4)]),(1,[(3,1,3)]),(15,[(3,0,2)]),(15,[(0,0,2)]),(1,[(2,2,4)]),(13,[(1,0,1)]),(31,[]),(11,[(1,1,2)]),(10,[(0,0,2)]),(12,[(0,1,2)]),(10,[(3,0,2)]),(23,[(3,0,1)]),(31,[(0,1,3)]),(14,[(2,0,3)]),(22,[(0,0,1)]),(19,[(3,1,3)]),(23,[(0,0,1)]),(12,[(3,1,2)]),(22,[(2,1,3)]),(11,[(1,1,3)]),(23,[(2,1,2)]),(20,[(2,0,2)]),(19,[(3,1,2)]),(13,[(3,0,3)]),(19,[(0,1,2)]),(29,[(2,0,1)]),(19,[(2,1,3)]),(2,[(2,1,3)]),(15,[(2,0,1)]),(19,[(3,0,1),(2,2,4)]),(9,[(3,0,2)]),(2,[(2,0,4)]),(19,[(3,0,1)]),(19,[(0,1,3)]),(2,[(0,2,3)]),(1,[(3,2,3)]),(1,[(0,3,4),(3,2,3)]),(8,[(0,0,2)]),(15,[(0,2,3),(0,0,2)]),(8,[(2,1,2),(2,0,3)]),(15,[(0,0,2),(0,2,3)]),(0,[(1,3,4)]),(10,[(0,1,3)]),(20,[(2,0,2),(1,1,3)]),(20,[(1,0,1)]),(15,[(0,2,3)]),(15,[(0,1,3)]),(29,[(1,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(12,[(0,0,3)]),(8,[(2,1,2)]),(8,[(0,1,2)]),(20,[(1,0,2)]),(29,[(1,1,3)]),(16,[(2,2,3)]),(11,[(3,1,2)]),(1,[(0,3,4)]),(31,[(0,2,3)]),(31,[(0,1,2)]),(9,[(0,1,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(36,[(0,0,1)]),(28,[(2,2,3)]),(14,[(0,2,3)]),(14,[(0,1,3)]),(36,[(2,2,3),(3,0,3)]),(36,[(2,2,3)]),(23,[(3,0,1),(1,1,2)]),(12,[(2,0,2)]),(9,[(0,0,2)]),(19,[(0,0,1)]),(23,[(2,0,1)]),(1,[(0,2,3)]),(1,[(2,1,4)]),(23,[(0,1,3)]),(35,[]),(36,[(0,0,3)]),(4,[(0,0,1)]),(19,[(1,2,3)]),(36,[(3,0,3)]),(3,[(1,0,3)]),(22,[(2,1,2)]),(2,[(3,1,2)]),(29,[(0,0,2)]),(28,[(2,1,2)]),(1,[(1,1,4)]),(3,[(1,0,1)]),(5,[(3,0,1)]),(36,[(2,0,1)]),(10,[(0,2,3),(0,0,2)]),(11,[(0,0,3)]),(36,[(1,0,1)]),(20,[(2,0,1)]),(2,[(0,1,2)]),(19,[(3,2,3)]),(11,[(2,0,3)]),(2,[(2,0,4),(0,1,2)]),(23,[(3,1,3)]),(10,[(2,1,3)]),(15,[(2,2,3)]),(4,[(2,2,3)]),(29,[(2,0,2)]),(22,[(3,1,2)]),(10,[(2,2,3)]),(15,[(2,1,3),(2,2,4)]),(15,[(2,1,3)]),(5,[(1,2,4)]),(30,[(1,0,1)]),(36,[(1,1,2)]),(22,[(1,1,3)]),(2,[(0,0,3)]),(1,[(2,3,4)]),(8,[(2,0,2)]),(28,[(0,0,2)]),(30,[(0,2,3)]),(19,[(1,1,2)]),(28,[(0,1,2)]),(30,[(0,0,3)]),(23,[(1,1,2)]),(28,[(1,1,3)]),(29,[(0,0,3)]),(1,[(2,1,4),(2,3,5)]),(2,[(0,0,2)]),(1,[(3,1,2),(2,3,5)]),(13,[(3,0,2)]),(2,[(2,0,3)]),(19,[(2,1,2)]),(34,[(2,2,3)]),(28,[(2,1,3)]),(1,[(0,3,4),(2,1,5)]),(2,[(0,1,2),(2,0,4)]),(34,[(0,0,1)]),(28,[(2,0,2)]),(3,[(0,1,4),(1,0,5)]),(1,[(0,3,4),(3,0,1)]),(1,[(3,0,1),(0,3,4)]),(1,[(3,0,1),(2,3,4)]),(3,[(1,1,3),(0,0,5)]),(1,[(0,1,4),(2,3,5)]),(19,[(1,1,3)]),(1,[(0,1,4),(3,0,1)]),(1,[(3,0,1),(0,1,4)]),(1,[(3,0,1),(2,1,4)]),(22,[(1,2,3)]),(3,[(2,0,3)]),(27,[(0,0,2)]),(22,[(2,2,3)]),(23,[(3,2,3)]),(3,[(1,0,4)]),(3,[(1,0,4),(0,1,5)]),(3,[(3,0,4)]),(9,[(0,1,3)]),(1,[(3,1,3),(0,3,4)]),(3,[(1,1,3)]),(40,[(0,0,3)]),(19,[(0,0,1),(1,3,4)]),(19,[(3,0,1),(1,3,4)]),(3,[(2,1,4),(1,0,5)]),(23,[(0,0,3),(1,1,4)]),(23,[(0,0,3)]),(10,[(2,0,1)]),(36,[(3,1,3)]),(32,[]),(13,[(3,2,3)]),(3,[(2,0,1),(0,1,4)]),(10,[(0,0,2),(0,2,3)]),(5,[(2,3,4)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[7,8,10,14,15,23,24,26,30,31,32,34,38,39,40,48,49,50,51,52,53,54,55,56,57,60,61],[0,1,2,3,4,5,6,9,11,12,13,16,17,18,19,20,21,22,25,27,28,29,33,35,36,37,41,42,43,44,45,46,47,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [0x80,0x100,0x400,0x4000,0x8000,0x800000,0x1000000,0x4000000,0x40000000,0x80000000,0x100000000,0x400000000,0x4000000000,0x8000000000,0x10000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000]
def n43_QM : List Nat := [1,2,4,8,16,32,64,0x200,0x800,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x2000000,0x8000000,0x10000000,0x20000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 221 221 137438953471 27 37 137438953472 0x4000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [7,0,6,25,2,11,1,8,10,24,26,3,9,4,13,5,31,20,14,32,28,12,18,19,16,21,35,59,22,15,39]
def n43_d3 := [[J,CX,DA,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
def n43_d4 := [[CX,DA,KJ,KZ,ME],[J,DA,FS,KZ,ME],[CI,DA,JK,KZ,ME],[J,CX,FI,IW,KZ],[J,BF,BY,CX,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 1) (nx := n43_x3) (hintWords 256 64 [0xdddddd5add5a]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 5 = n43_d4.length := by decide +kernel
def n43_d5 := [[T,ES,GY,JK,LI,MT],[DI,ES,GY,JK,LI,ME],[DA,FS,KJ,KZ,ME],[DA,GC,JK,KZ,ME],[DA,GI,JK,KJ,KZ,ME],[DA,GY,JG,KJ,KZ,ME],[J,DA,GY,JK,KZ,ME],[CX,FI,IW,KJ,KZ,ME],[J,FI,FS,IW,KZ,ME],[CI,FI,IW,JK,KZ,ME],[J,CX,GY,II,IW,KZ],[DA,GI,JK,KZ,ME,MZ],[DA,GU,JK,KZ,ME],[CX,DA,ES,JK,KZ,ME],[BF,BY,CX,KJ,KZ,ME],[J,BF,BY,FS,KZ,ME],[BF,BY,CI,JK,KZ,ME],[J,BF,CX,GY,II,KZ],[BF,BY,CY,JK,KZ,ME],[J,CX,ES,FI,II,KZ],[J,BY,CX,ES,II,KZ],[ES,FS,II,LP,ME,NG],[ES,GI,II,JK,LP,NG],[ES,GY,II,JG,LP,NG],[ES,GX,II,JK,LP,ME],[ES,GN,II,JK,LP,ME],[ES,FT,II,JK,LP,ME],[AT,DT,ES,GY,II,KQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 5) (nx := n43_x4) (hintWords 256 64 [0x83838983e1e065e1dfe1de5ae15adddd03366736676766e0dfe0de5ae0dd5ade0202df02365836585b58de05dd02020205025958570520]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 28 = n43_d5.length := by decide +kernel
def n43_d6_0 := [[ES,GY,IP,JK,LJ,ME],[CX,ES,GY,IP,JK,KZ,ME],[ES,GY,IP,JG,JK,KQ,ME],[ES,FB,GY,JK,LI,ME],[ES,FB,GY,JK,LJ,ME],[ES,FB,GY,JG,JK,KQ,ME],[AE,ES,FB,GY,JG,JK,ME],[ES,GY,II,JK,LI,MT],[ES,GY,II,JK,LI,LJ,ME],[T,DF,ES,GY,JK,LI,ME],[BF,GY,II,JK,JZ,KZ,ME],[BF,DH,GY,II,JK,KZ,ME],[ES,GY,II,JK,JZ,KQ,ME],[AE,ES,GY,II,JK,JZ,ME],[ES,GY,II,JG,JK,LJ,ME],[S,DF,ES,GY,JK,LJ,ME],[ES,GY,JK,LJ,LZ,ME],[S,ES,GY,JK,LJ,ME],[ES,GY,II,JF,JK,LJ,ME],[U,ES,GY,II,JK,LJ,ME],[DA,GY,JK,KJ,KZ,ME],[FI,FS,IW,KJ,KZ,ME],[FI,GC,IW,JK,KZ,ME],[FI,GI,IW,JK,KJ,KZ,ME],[FI,GY,IW,JG,KJ,KZ,ME],[J,FI,GY,IW,JK,KZ,ME],[CX,GY,II,IW,KJ,KZ,ME],[J,FS,GY,II,IW,KZ,ME],[CI,GY,II,IW,JK,KZ,ME],[AT,GY,II,IW,KJ,KZ,ME],[AB,GY,II,JK,KJ,ME],[DA,GY,JK,KZ,ME,MZ],[FI,GI,IW,JK,KZ,ME,MZ],[FI,GU,IW,JK,KZ,ME],[AB,GY,II,JK,ME,MZ],[DA,ES,FS,JK,KZ,ME],[DA,ES,GI,JK,KZ,ME],[DA,ES,GY,JG,JK,KZ,ME],[I,DA,ES,GY,JK,KZ,ME],[CX,ES,FI,IW,JK,KZ,ME],[CX,ES,FP,II,JK,KZ,ME],[AB,ES,GY,II,JG,JK,ME],[CX,ES,FO,II,JK,KZ,ME],[BF,BY,FS,KJ,KZ,ME],[BF,BY,GC,JK,KZ,ME],[BF,BY,GI,JK,KJ,KZ,ME],[BF,BY,GY,JG,KJ,KZ,ME],[J,BF,BY,GY,JK,KZ,ME],[BF,CX,GY,II,KJ,KZ,ME],[J,BF,FS,GY,II,KZ,ME],[GY,HF,II,JK,KJ,KZ,ME],[BF,CI,GY,II,JK,KZ,ME],[BF,BY,FS,JK,KZ,ME,MZ],[BF,BY,GI,JK,KZ,ME,MZ],[BF,BY,GU,JK,KZ,ME],[GY,HE,II,JK,KZ,ME,MZ],[BF,CY,GY,II,JK,KZ,ME],[BF,BY,CX,ES,JK,KZ,ME],[BY,ES,GY,JK,JO,KZ,ME],[CX,ES,FI,II,KJ,KZ,ME],[J,ES,FI,FS,II,KZ,ME],[CI,ES,FI,II,JK,KZ,ME],[ES,GI,HI,II,JK,KZ,ME],[ES,GY,HI,II,JG,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6_0 : LevelN true n43_T 6 n43_d6_0 :=
  levelStep_fast (nl := 28) (nx := n43_x5) (hintWords 256 64 [0x143b143b1f0b1414161f07dd071f23de073b233b1f3b071f3b3d0add3b473b163d3b1f3b1f3b1f3b3b3b3d0a233b403b3b3b180a20033d3b1f3b143b3b3b143b,0x303e402020205020202df0302361fe30505e2020215e1055ce0055c0302df0302361f56051f3b1f3b4f230b1f0b140b1f143b3b1f1f3d3b3b1f3b3b20203b3b,0x5065ce9065c15e815656406361f1818161618183b3b3b3b3b5f3c5f3b1f3b0b3b62e605e5e75ee7e45ee5e3025c02e2e602e1365806065c5ce0065c5b58e505,0x202650202df030202025858036b5c6c18183c18183c18181818181818681868181f07180b180b0718070a6a69366706065c5ce9065c6766e802020606361f05,0x202020502050502050502df05027403180b183c16183b03eae403030b36021502060302e202063e671502030202e802e1020267675c1d3e58036bea02020203,0xe6f0e55af0e45a7aeb03eaef796704040204e904026766e805ef65ed02ecee5eeeeb5eece30202e2ed02e1775804040204e004027758ec05eb]) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_d6_1 := [[BY,CX,ES,II,KJ,KZ,ME],[J,BY,ES,FS,II,KZ,ME],[BY,CI,ES,II,JK,KZ,ME],[ES,GY,II,JU,KJ,KZ,ME],[ES,FX,GY,II,KZ,ME],[J,CX,ES,GY,II,KZ],[AT,ES,GY,II,KJ,KQ,ME],[DN,ES,FL,GY,II,JK,ME],[CY,ES,FI,II,JK,KZ,ME],[AE,ES,FI,GU,II,JK,ME],[ES,GU,HG,II,KZ,ME],[ES,FS,HL,II,JK,KZ,ME],[BY,CY,ES,II,JK,KZ,ME],[CP,ES,GY,II,JY,KZ,ME],[CP,ES,FQ,GY,II,KZ,ME],[AT,ES,GY,II,JK,KQ,MZ],[DR,ES,GY,II,JK,LS,ME],[ES,FI,FS,II,KQ,ME,NG],[ES,FS,II,JK,LP,ME],[ES,FI,GI,II,JK,KQ,NG],[ES,GI,II,JK,LP,ME],[BC,ES,FI,GY,II,KZ,ME],[ES,FI,GY,II,JG,KQ,NG],[ES,GY,II,JG,JK,LP,ME],[ES,FI,GX,II,JK,KQ,ME],[ES,GY,II,JK,LP,ME,NG],[AK,ES,FI,GY,II,JK,ME],[ES,FI,GN,II,JK,KQ,ME],[AE,ES,FI,GN,II,JK,ME],[I,ES,FI,FT,II,KZ,ME],[I,ES,GY,II,JK,LP,ME],[ES,FI,FT,II,JK,KQ,ME],[AZ,ES,GY,II,JK,LP,ME],[DT,ES,FS,GY,II,KQ,ME],[DT,ES,GI,GY,II,JK,KQ],[ES,GF,GG,II,JK,ME],[ES,GB,GY,II,JK,KQ,ME],[AT,DT,ES,GY,II,KZ,ME],[AT,ES,GY,II,KQ,NG],[DT,ES,GY,II,JG,KQ],[AS,BC,ES,GY,II,KZ,ME],[AW,BC,ES,GY,II,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6_1 : LevelN true n43_T 6 n43_d6_1 :=
  levelStep_fast (nl := 28) (nx := n43_x5) (hintWords 256 64 [0xf2a7a7a7a7a7a783831abbbab9a7b95858a758b88983f2078d0503ef031919040400362265038df1f0eee719191919191919195a5a19195e5eedf1ec5af1eb5a,0x191a1a1a141ad39a9a83f714f707b91a1af614270022f60096141a140bf4200b14f5f3f2f500f483838307f4072783f307aa8a83b983aa836767aa67ae83f3b9,0x169a18f89a008f00db18008f008f00db0000008d070707078df88d0707078d1919f8]) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_d6 : List (List Nat) := (n43_d6_0 ++ n43_d6_1)
theorem n43_l6 : LevelN true n43_T 6 n43_d6 := (LevelN_append n43_l6_0 n43_l6_1)
def n43_x6 := toC16 n43_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len6 : 106 = n43_d6.length := by decide +kernel
def n43_d7_0 := [[ES,GU,GY,II,JK,KZ,ME],[EG,ES,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KZ,MV],[EC,ES,FS,GY,II,JK,KZ,ME],[D,EC,ES,GY,II,JK,KZ],[EE,GY,HY,II,JK,KZ,ME],[CX,EE,ES,GY,II,JK,KZ,ME],[EE,GY,IB,II,JK,KZ,ME],[EE,EU,GY,II,JK,KZ,ME],[ES,GY,II,JK,KC,KZ,ME],[EH,ES,GY,II,JK,KZ,ME],[AU,ES,GY,II,JK,KZ,ME],[ES,GY,IA,II,JK,KZ,ME],[ES,GY,IM,JG,JK,KZ,ME],[I,ES,GY,IM,JK,KZ,ME],[ES,GY,HN,JG,JK,KZ,ME],[I,ES,GY,HN,JK,KZ,ME],[ES,GY,II,JK,JR,KZ,ME],[BV,GY,II,JK,KH,KZ,ME],[BX,ES,GY,II,JK,KZ,ME],[ES,FF,GY,IP,JK,ME],[ES,GY,IP,JK,KZ,ME,MT],[ES,FG,GY,IP,JK,KZ,ME],[DF,ES,GY,IP,JK,KQ,ME],[ES,FS,GY,IP,JK,KZ,ME],[ES,GI,GY,IP,JK,KZ,ME],[D,ES,GY,IP,JK,KZ,ME],[ES,GY,IP,JG,JK,KZ,ME],[I,ES,GY,IP,JK,KZ,ME],[ES,GY,IP,JK,KQ,ME],[ES,FB,GY,JK,LK,ME],[ES,FB,FF,GY,JK,ME],[ES,FB,GY,JK,KZ,ME,MT],[ES,FB,FG,GY,JK,KZ,ME],[DF,ES,FB,GY,JK,KQ,ME],[ES,FB,GY,JG,JK,KZ,ME],[I,ES,FB,GY,JK,KZ,ME],[ES,FB,GY,JK,KQ,ME],[AE,ES,FB,GY,JK,ME],[ES,GY,II,JK,LK,ME,MT],[DF,ES,GY,II,JK,LI,ME],[ES,GY,II,JK,LI,ME],[DJ,ES,GY,II,JK,ME],[GY,II,IW,JK,KZ,ME,MT],[BF,GY,II,JK,KZ,ME,MT],[ES,GI,GY,II,JK,KZ,MT],[ES,FG,FS,GY,II,JK,KZ,ME],[D,ES,FG,GY,II,JK,KZ],[BF,DF,GY,II,JG,JK,KZ,ME],[I,BF,DF,GY,II,JK,KZ,ME],[CX,DF,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,JZ,KZ,ME],[DF,ES,GY,II,JG,JK,KQ,ME],[AE,DF,ES,GY,II,JG,JK,ME],[DH,ES,GY,II,JK,KZ,ME],[DF,ES,GY,II,JK,LJ,ME],[ES,GY,II,JK,LJ,ME],[DK,ES,GY,II,JK,ME],[FI,GY,IW,JK,KJ,KZ,ME],[FS,GY,II,IW,KJ,KZ,ME],[GC,GY,II,IW,JK,KZ,ME],[GI,GY,II,IW,JK,KJ,KZ,ME],[GY,II,IW,JG,KJ,KZ,ME],[J,GY,II,IW,JK,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7_0 : LevelN true n43_T 7 n43_d7_0 :=
  levelStep_fast (nl := 106) (nx := n43_x6) (hintZip n43_h 2020 (hintWords 32 102 [0xc3598cd218c6318c6318860981e5b0c0098e7318e63188d21821098c40982601806599e6699a631886218e730466698060980641966799a6698c6234c431086,0x321484213002a0accf0b42b098203102127fef30400420060bd6b6adab300cb2088cc8001091a631826310c8f91a6300c641946690c630d48864c01991f234c6,0x20210212000b08560581605842b5ad6b2008bfad8b209622000a500812008a22c8f2348b210c4318842000001080204802008b23c8d22c86210c4310810842a,0x16b6ada0300cb3089f604217843ff84250043af84200b42909020210212000f085ef78000004206a5a02009f60082204215843f5fc210cc010ffe10ac2b0ac24,0x10d109a6420c2208822088d20886210c2208810842af84212002a0ac2463c21685613040630424000c6000001028b0016058960000007902000000084810b00f,0x1a6318c8421089a38bff16d5ada6ca4c210882218c84a1299a5094fd695adab6b5b9324c632489225294a457e72e2689a2689b9364d9364cd334c84211342108,0x26641966f99a6698c637cc411886fc5776b4c6599a6f99269ccc6420c6599a6698c6210df3104621be88ee3bdee29da7894ee73deff1deffbfecbbda53bda38d,0x3694a52b5aeeb4ae735ad085ad6b6ad6d32f2622d24ffd6b4afeb9ad0b5ad6d5b566c997f590444a526319269ccc6420c659be6699a63188621bf13192669b26,0xd9309a2689a2689a2699ad308822088220882218843344410888423e94fe739cd294a5339cd334cd338a5319ce738fff19a5334a529dcd33da769da5294a769,0xc2689a2108822084215f9cbe4d9364d9321084150842106420c2689a2689a66b4c2689a22088220886210c22088d110422210847d17e72e842119364c8320d9,0x3ff11044fffe886e1b86f7bdef9be6ca5deff0deffbfee1b9ef7bda386318c8421082a39c7bee6ce4c2109a268842108822084632108420bc4238fe3ef9364c6,0x3ffd9765d94a5d9765d9765d977cdf36529765dff7fdc370d9765def9ce3dfcbfffc7bca5e2108e17fc367266884d20844ffdfce3def2a105e7326c9bff1344d,0x4d13726c98c61104410842f8bfce7ffce7ffffffe5f97e5f97e5f97e8fa3e8fa3e8fa3fffa3ff2a1084210842108ffd08ffd08423fce7ca52963ce7ca52963f,0x3400000000000503a0d8340e6c00739db06d4afef7bdec00ffd1fdff7bd8360db81bdff9b0141bdcbfb07d4adff7bdff7bdff60018c8421089710847f88ff397,0x1294bde94a52d6842d6b5a9f814a000bf07d4a2800000140a03e02811f07d4a47fffffc004150050140403e000000403e0420005280052800e6c00769db06d4a,0x100305eb5b56d5980611004ffff70001effd10c980137fe827c9ff8006318c6300c62011da2d86070c7398c7318c469884204210bc216908427d21084290b5a9,0x37b8c23b87f7fdcb7bdc77bdf37cd961bfeffbfef7bfef7b86e3bda94afff80084c5029485280b33d6d5ada6080c410083ffc7ff83fc07c7bf8fffffde608008,0x11f47d1f47fff47fff47d0547d0842108423ff42108423ff4211be3bffe73ffffffbe6e1bfc3fb86ffb8479cc4211947ffc437b86f9be6e508ee1bfeffb8ee3b,0x12d789adfb7ed6fffffad6bfafe422d6b27d64fad6bfad6b7aff0fbdff21042689e2cfdfffbfeb27d647bdff7ffe27ad7fe73ffe7ffffffffe73ffffffffffff,0x1294bde94a421bfd3f7bd294beef4a52d6b5bfe252f5a56b5afeb5afeb5ad7f5afed6ffef7ae0b47c422132d6a1af135bffb7ed]) (hintWords 256 64 [0x3d3d3d3d3ce2413c3c413c3c42342ce3e2323232322c2c3de13c3ce03cdf3c3c3fdf3a323a3e3a383ede383ddd3c3c3a3a2f2f2f2f362f2f2f2635322e2d2b29,0xe93232e74dde344ce8e72c48483d3d3d3d3d3d3d3d3d3d3d3d3c2b3de630e4e53ce0392be4464544e34143414444433d3d3d3d3d3d3d3d3d3d3d3d3d243d3d3d,0x3d223d443d50222245444426453d3d263d3d3d3d3d303d3d3d3d3d3d3d3d3d3de53ceb3cf03cefeeed3c3c3c3c3c3dec3c3ce1dd4ee83deae33f22ebe9e2dfea,0xf8f6613232faf5f4f95f5cf35c5c5c605ff85d5d5df2f75d36f6f5f45cf35cf25c5cf144223d])) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_d7_1 := [[GY,II,IW,JK,KJ,KQ,ME],[FI,GY,IW,JK,KZ,ME,MZ],[GI,GY,II,IW,JK,KZ,ME,MZ],[GU,GY,II,IW,JK,KZ,ME],[AA,GY,II,JK,ME,MZ],[GY,II,IW,JK,KQ,ME,MZ],[DA,ES,GY,JK,KZ,ME],[ES,FI,FS,IW,JK,KZ,ME],[ES,FI,GI,IW,JK,KZ,ME],[ES,FI,GY,IW,JG,JK,KZ,ME],[I,ES,FI,GY,IW,JK,KZ,ME],[ES,FP,FS,II,JK,KZ,ME],[ES,FP,GI,II,JK,KZ,ME],[ES,FP,GY,II,JG,JK,KZ,ME],[I,ES,FP,GY,II,JK,KZ,ME],[CX,ES,GY,II,IW,JK,KZ,ME],[ES,FS,GY,II,IU,JK,KZ,ME],[GI,GY,IB,II,IW,JK,KZ,ME],[CD,ES,GI,GY,II,JK,KZ,ME],[ES,GY,II,JK,LG,ME],[BD,ES,GY,II,JK,KZ,ME],[ES,GO,GY,II,JK,KZ,ME],[AT,ES,GY,II,IW,JK,KZ,ME],[ES,GY,II,IW,JG,JK,KQ,ME],[ES,GN,GY,II,IW,JK,KZ,ME],[AB,ES,GY,II,JK,ME],[ES,FO,FS,II,JK,KZ,ME],[ES,FO,GI,II,JK,KZ,ME],[ES,FO,GY,II,JG,JK,KZ,ME],[I,ES,FO,GY,II,JK,KZ,ME],[ES,GP,GY,II,JK,KZ,ME],[BE,ES,GY,II,JK,KZ,ME],[ES,FS,GY,II,IQ,JK,KZ,ME],[BF,BY,GY,JK,KJ,KZ,ME],[BF,FS,GY,II,KJ,KZ,ME],[BF,GC,GY,II,JK,KZ,ME],[BF,GI,GY,II,JK,KJ,KZ,ME],[D,BF,GY,II,JK,KJ,KZ,ME],[BF,GY,II,JG,KJ,KZ,ME],[J,BF,GY,II,JK,KZ,ME],[BF,BY,GY,JK,KZ,ME,MZ],[BF,FS,GY,II,JK,KZ,ME,MZ],[BF,GI,GY,II,JK,KZ,ME,MZ],[BF,GU,GY,II,JK,KZ,ME],[BF,GY,II,JG,JK,KZ,ME,MZ],[BF,FC,GY,JK,KZ,ME],[BF,BY,ES,FS,JK,KZ,ME],[BF,BY,ES,GI,JK,KZ,ME],[BF,BY,ES,GY,JG,JK,KZ,ME],[I,BF,BY,ES,GY,JK,KZ,ME],[ES,GY,HE,II,JK,KZ,ME],[BF,CX,ES,GY,II,JK,KZ,ME],[ES,GY,HF,II,JK,KZ,ME],[BH,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,JO,KZ,ME],[BI,ES,GY,II,JK,KZ,ME],[DM,ES,GY,II,JG,JK,KQ,ME],[AE,DM,ES,GY,II,JG,JK,ME],[ES,GT,GY,II,JK,KZ,ME],[ED,ES,GY,II,JK,KZ,ME],[ES,FI,FS,II,KJ,KZ,ME],[ES,FI,GC,II,JK,KZ,ME],[ES,FI,GI,II,JK,KJ,KZ,ME],[ES,FI,GY,II,JG,KJ,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7_1 : LevelN true n43_T 7 n43_d7_1 :=
  levelStep_fast (nl := 106) (nx := n43_x6) (hintZip n43_h 1565 (hintWords 32 102 [0x846a72d135bffb7ed4b5e26b7edfb5bf6fbff21042fc1ef688421085ff8bf9fe7e2f8bffffc5f4a7e84a7fbe7129fff7bd8f65dec7b1effbdef7bdef7ffff70,0x11f4a7e04952902409ffd294a5294a53f48429fa7e980a0912522ba5374a5294a5294892212522ca53ecdf371252210929109c84a50842108125224210847c42,0x84fac84213e427d6469084fffff2fe05fffff2ffe58e499f90a4f9239267e41409f110441105027c448908481210840b0ffe0587ff0264442905611129fa7e9,0xc7318c6313ff5ddadf98c6598cd31966698c6118c4218c622fe5f932412c848ffe417ffffe48b210842109ff908427c9f69084fffff5fd6b5afe42116421084,0x14088120981c9724009a67b06d2a4a5294ec00490065f8c6218c9ed16c02006499be003fffa0ab1ad604897341b260a8cb32cd937ff932cc6698c1334c6,0x1f01966211ad39cc1698060980641966799a6698c6310860000601826280c6400c6599e6699a63188621908001290014a002694cc009ce69025499822003800,0x129fa5294a4a92c5298c7ff896694c0a9827e94ee09fed254cd292c131da7704ce694a1139ce659a5332ce739a4bbdcd3f57cc4f99666b53f00e091953fe277e,0xc6210cb57973f9a260a8cb303cb344cbfc626f9966319a631826319a6318c6398c42188637e2b635bf34fe631966319a6318c6599a6318c6118c421086218df,0x84213e459084fc3ef7fc84cfde4fbc8b27d647bdef5ade2fbc515b0010780609881084c1304c0300cb33ccd334c6310c431ce60b4c0304c0320cb33ccd334c6,0x2cffd210a42108421231e168484087ff085eb08484fafeb5afe82116f7ac9ffbc847ad7ffffe42208ffb484210247b4842108d2108427fffffd64213e4213e4,0x44110441104411044890841104217c2cffc81f93ed21084091ed21084234842109ffffe9f93ff0fd1f487e42085f83de227c44cff3fc8b394a442fe441085e1,0x5727ffffe48b213e4f909ff9124f909ff93ff5ffe42116427c84fac8422fe4f93e42109ff910842208ff39742108c932441104c932410842108421084210882,0x84310c421484fc4040900441164791a4598862189f31084213ff415641006357c0020c9f8ad60204802208b22c8d22cc4310c4f98842108be7cba26482593e4,0x862a47f48d2548f69184210a961084212002a0ac8b0b42b098203102127fef205605a1640ad6b6adab300df5ac82231610848409081204802008b23c8d22cc6,0xc231884fb4863189fffdeb5fc8423c842108423c8422c8427d64210210988409826280c6400c6599e6699a631886218e7305a60182601906599e6699a6318c4,0x115ffb3ff3122617ffff9966319a6518c6420c67b4c6]) (hintWords 512 56 [0x1f0d86c6b819ae04361b4046d007e3c46c36359aca2691e0f1fe69349a0d0682e3f8b85c2e1a1fa481b171fc5c7e994b85c318d9f8631e989f6623117c785f,0x3bc32170a84c21e23e3b1d0eb073a0f20c3c1e3fdf673178be0c3c7d41608f73719cda5882c0c6d027a9b8ce6733c04cefd7a170b86d2c196090032bc8b85c,0x808747c5835c5a2308361b0d900361ac5a76341a2266889120c65d88c54d2638a1e6271288bf21d0c3c0b616323142a210f3c17cbf093c17e1c5d84434ba5d,0x30bd4651a7a208b08379a08b1198c3c87a2e16c5ced0f8b4360e758a40e1717810f8cf12850743a1d])) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_d7_2 := [[ES,FI,GY,II,JK,KE,KZ,ME],[J,ES,FI,GY,II,JK,KZ,ME],[ES,GY,HI,II,JK,KZ,ME],[BY,ES,FS,II,KJ,KZ,ME],[BY,ES,GC,II,JK,KZ,ME],[BY,ES,GI,II,JK,KJ,KZ,ME],[BY,ES,GY,II,JG,KJ,KZ,ME],[J,BY,ES,GY,II,JK,KZ,ME],[CX,ES,GY,II,KJ,KZ,ME],[J,ES,FS,GY,II,KZ,ME],[ES,FS,GY,II,KJ,KQ,ME],[ES,GC,GI,II,JK,KZ,ME],[CM,ES,GC,II,JK,KZ,ME],[ES,GC,GY,II,JK,KQ,ME],[CI,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KI,KZ,ME],[ES,GY,II,JK,KG,KZ,ME],[ES,GD,GY,II,JK,KZ,ME],[BP,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KF,KZ,ME],[AT,ES,GY,II,KJ,KZ,ME],[ES,GY,II,JG,KJ,KQ,ME],[AN,ES,GY,II,JK,KZ,ME],[ES,GK,GY,II,JK,KZ,ME],[ES,GA,GY,II,JK,KZ,ME,NC],[CT,ES,GA,GY,II,JK,KZ,ME],[ES,GM,GY,II,JK,KZ,ME],[AO,ES,GY,II,JK,KZ,ME],[ES,GY,HB,II,JK,KZ,ME],[ES,GY,II,JK,KB,KZ,ME],[AQ,ES,GY,II,JK,KZ,ME],[CU,ES,GY,II,JK,KZ,ME],[EI,ES,GY,II,JK,KQ,ME],[AE,EI,ES,GY,II,JK,ME],[ES,GR,GY,II,JK,KZ,ME],[DD,ES,GY,II,JK,KZ,ME],[DC,DN,ES,GY,II,JK,KZ,ME],[DN,ES,FI,GI,II,JK,KZ,ME],[AE,DN,ES,FI,GY,II,JK,ME],[DN,ES,GY,HK,II,JK,KZ,ME],[BY,DN,ES,GI,II,JK,KZ,ME],[DN,ES,GY,II,JW,KZ,ME],[AR,DN,ES,GY,II,KQ,ME],[ES,GI,GY,HS,II,JK,KZ,ME],[DN,ES,GI,GY,II,JK,KQ,ME],[AE,DN,ES,GI,GY,II,JK,ME],[AE,DN,ES,GY,IH,II,JK,ME],[DN,ES,FT,GY,II,KZ,ME],[AZ,DN,ES,GY,II,KQ,ME],[DU,GY,II,JK,KZ,ME],[ES,GY,HX,II,JK,KZ,ME],[ES,FD,GY,II,JK,KZ,ME],[DV,ES,GY,II,JK,KZ,ME],[ES,ET,GY,II,JK,KZ,ME],[ES,FI,FS,II,JK,KZ,ME,MZ],[ES,FI,GI,II,JK,KZ,ME,MZ],[ES,FI,GU,II,JK,KZ,ME],[AE,ES,FI,GY,II,JK,ME,MZ],[ES,GY,HG,II,KZ,ME,MZ],[ES,GY,HL,II,JK,KZ,ME],[BY,ES,FS,II,JK,KZ,ME,MZ],[BY,ES,GI,II,JK,KZ,ME,MZ],[BY,ES,GU,II,JK,KZ,ME],[CY,ES,GY,II,JK,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7_2 : LevelN true n43_T 7 n43_d7_2 :=
  levelStep_fast (nl := 106) (nx := n43_x6) (hintZip n43_h 1532 (hintWords 32 102 [0x1ad109bfffdf17ad6ffffff7fd6bfac8b23de427def7fe0ffbc2103d0f0348f7956f6ad66cfdf9599e67bde27bdeb23caf27d48f8445d10d130546f980801b86,0x6318d6b18063f8c6bfa95f1a86a213ff18fff2114afa8635108427fe350440d3da068541fffea57d9f8b7edfffedffc0d5b5a669bed2348a6b50d6b1ed319ad,0x3b0a9410ffffc98ca529ec7a9adca94252946328cf698c6099a6318e6311a63189ff8c74fd29ffd28007fea5529fa2954a0c7ff84231ffff18c6318d43f8fff,0x2002100205eb5b56d528060196411063fe54a52884fffff00420029403108c7a96d5ada603cc65a88847fea57fea57fe008400ffc030a8654a4aa57ffffef63,0x1ef7842b7a5e0691eb6ad61301e622def291ea5294ace7e0084c05280b229ee5a9ab5b4c101959fe564510007842000000219eb5b56d000067988459844e71e6,0xcb33ccd334c6310c43294a09c2a5294a0854afa95f52863087fcfffff513e4f909f513e421084e71e1081e8780817ad4f7896d5b406799ff591e44a5e97fdef,0xcd318c4310ca51823334c0304c0328cb33ccd334c6311a6210c6303dd87d81ec00637fea5182d300c1300ca32ccf334cd318c46988430000300c13140632006,0x802008b23ccd22c86210c431081090c10850103c215ac21680c13048120c210852a500812008a22c8f3348b27c84310c4f98842042131081304c0300cb33ccd,0x10806a004a9494630abe1fa10040108a5063fd37b0042007e801a8012a52518c2ad854afff2affcc40800852945029cb53dea5b56b69801310022042420481,0x9ffb3ffffd9ffa94b6c60c5816c5fca3f8d1f22d105818b18c6619826280c6400c6599e6699a631886218e7305a60182601906599e6699a6318863108618fff,0x3ff1fffc0847f50c631fc21084631909ff9064210842106320c8320fff00d23f8c03f8fff180e01fc642117ffd29fffffffffe00295ff8c610fffff908421084,0x16d301e659044e70060900441164791a4590862188331084380213806108c0350c01080084806a48c01080000006a00c0904021084280802a08c290a4200f07f,0x9f690c6313ffffc3fffd6ff9a264fc21090260900401164791a4590c421881310840842108486084200802f0ac2b0b4c009881098002100108000000c47adab,0x16d584d9facc03001f1084001045c9063d0f431946018e235b5651b5eb7ae230347f1b46018c7ffffff8fe21097e1fc11ffffe6598c6698c131866698c6398c4,0x63ffc7ffdcc408c6840c6500e8b1bc235b56b698013180327fe06adad334df691a4087e36b5a6335ad6884df83f16fffffadeb6fdbffb59f834810010802def,99]) (hintWords 512 56 [0x4517cc06010a2512582c084be5f8f466445d873e2425d91476310d7bc863d0c4442e39201947d110a8da14b109429623d1d441610a87842190b1c8dc65ec83,0x178bd1a2f17a592b241e8f47a9048240cc6649248ce6f438892323478b51d2346a343c2f7d07908844217cbf1f8d441f28140a0502582c20502814097cbe8a,0x50974ba5d930d87a229319d14fe55aa8ce667eaa14f2532a7d349a4d24120904f0a12a3d4aa5534904826532901e2351a3c4826d369a48241209a4d0bd1a8d,0x253252ec55586789c9d56673344950a794c4650ac942864e5d])) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_d7_3 := [[ES,FS,GU,II,JK,KZ,ME],[ES,GY,HD,II,JK,KZ,ME],[CE,ES,GU,II,JK,KZ,ME],[CP,ES,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KQ,MZ],[ES,FW,GY,II,KZ,ME,MZ],[ES,GV,GY,II,JK,KZ,ME],[ES,GU,GY,II,JK,KV,ME],[AF,ES,GU,GY,II,JK,ME],[ES,GU,GY,II,JG,JK,KZ,ME],[ES,GU,GY,II,JK,KQ,ME],[AE,ES,GU,GY,II,JK,ME],[ES,FU,GY,II,KZ,ME,MZ],[AT,ES,GY,II,JK,KZ,ME,MZ],[ES,GY,II,JG,JK,KQ,MZ],[CF,ES,GS,GY,II,JK,KZ,ME],[ES,GS,GY,II,JG,JK,KZ,ME],[ES,GI,GY,II,JL,KZ,ME],[CM,ES,GY,II,JL,KZ,ME],[ES,GI,GY,II,JI,KZ,ME],[CM,ES,GY,II,JI,KZ,ME],[ES,FV,GY,II,JK,KZ,ME],[B,GY,HY,II,JK,KZ,ME],[CG,ES,GY,II,JK,KZ,ME],[B,ES,FW,GY,II,KZ,ME],[EG,ES,GY,II,JK,KQ,ME],[AE,EG,ES,GY,II,JK,ME],[DR,ES,FI,FS,II,JK,KZ,ME],[AE,DR,ES,FI,GY,II,JK,ME],[EA,ES,GY,II,JK,KZ,ME],[DR,ES,GY,HG,II,KZ,ME],[BY,DR,ES,FS,II,JK,KZ,ME],[ES,GY,HR,II,JK,KZ,ME],[DR,ES,FS,GY,II,JK,KQ,ME],[AE,DR,ES,FS,GY,II,JK,ME],[EB,ES,GY,II,JK,KZ,ME],[D,DR,ES,GY,II,JK,KQ],[AE,DR,ES,GY,ID,II,JK,ME],[I,DR,ES,GY,II,JK,KQ],[ES,GY,II,JK,LO,ME],[ES,FK,GY,II,JK,ME],[CX,ES,FI,II,JK,KZ,ME],[ES,FI,FS,II,KZ,ME,NG],[ES,FI,FS,II,JK,KQ,ME],[AE,ES,FI,FS,II,JK,ME],[ES,GI,GW,II,JK,KZ,ME],[ES,FI,GI,JC,JK,KZ,ME],[ES,FI,GI,II,JK,KL,KZ,ME],[CH,ES,FI,GI,II,JK,KZ,ME],[ES,FI,GI,II,JK,KZ,ME,NG],[I,ES,FI,GI,II,JK,KZ,ME],[ES,FI,GI,II,JK,KQ,ME],[AE,ES,FI,GI,II,JK,ME],[ES,FI,GY,II,JG,KZ,ME,NG],[ES,FI,GY,II,JG,JK,KQ,ME],[AE,ES,FI,GY,II,JG,JK,ME],[ES,FI,GX,II,JK,KZ,ME],[ES,FI,GY,II,JK,KQ,ME,NG],[ES,FI,GN,II,JK,KZ,ME],[I,AZ,ES,FI,GY,II,KZ,ME],[I,ES,FI,GY,II,JK,KQ,ME],[I,AE,ES,FI,GY,II,JK,ME],[ES,FI,FT,II,JK,KZ,ME],[AZ,ES,FI,GY,II,JK,KQ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7_3 : LevelN true n43_T 7 n43_d7_3 :=
  levelStep_fast (nl := 106) (nx := n43_x6) (hintZip n43_h 1566 (hintWords 32 102 [0x145fdec7fd6d5ada6004c6008831bdef7ff21098cd6e46310c6b2046340c0b784cd5adb9fbcc337f2020c8318c6d698cf334c6098c3334c631cc62108d318c4,0xc021324c988420c7e1b86370c031ac6bf8063ce7e358d6318c0318f2ecff2319dca57cee7000e77fe7721031ffe10800e77fe109ce10ffe0039dff988100108,0xd93042318847084e3fe4624a441088421082209ce84210841ce10a103188400840042003528624a4410a042108400882739039200813008822c8f2348b21884,0x33ff8d6358c6300c63ffffff8c6108c7ff802100d4a195292843f47fe00fc27421080200747fe10ffe31ffe008400ffc03528654a4a10fffffef600ec26cad4b,0x14a21024193e45114451064791e44908427c84210df59ae6319e370c2708c7f18c68085cef8fe3181df1fc21fffc0fffe0300c130c7f1fc63a0c031ac6bf8063,0x9f3108439c24093ff2121fffe8bffd9ffafeb5fc2127fe439c84093e439204f9164613e459084210845282409063fffff2114a52be353d8f50de94bc2122be4,0x63580631909ffb3e3085601a066210ef1adab5b4c37988b1106319082224642128b210845908630c6318d8427c83204c5010884108b210ef211a4590c421884,0x12b784210842108c2008020080210842100400084000042100421084200802308020080200842108c7ff8c63c8c6e77fe318c6e00c7e70c7f5ac7f1807458c7f,0x2308486084280802f0ac2b0b40609821084240996f6ad4000fe3000000000d5adab7bd6d001a31842108424084210040178566585a6004c520421090200801f,0x20a4abe15282a0842a080290a82108421f84011800100020080200842008020080210842108004084210040678561585a6004c408483f8401183ff0801f1fc20,0xa528140500a098000000107028a540b3996400401ad01080014a0014a0140529400294a50154a280000000000140e80a02a01042000294a80214a820a82a000,0x3fffffea57fff4aa7fffffffffeb5bdfffc5eb5bdfffffff7fdef7bdef7b3ef7fffffafebffc00fffff31bfffafff5ad7f4814a000b304d4a2800000140a0260,0xdffffe6698c6319a63188439cc6099a639be6f9966f99a6698c631086fffffffff1fa53ffa95fffd2affffffffffffffffffffffffffffffffffffffff4a7ff,0x60fffff07c6588ffff8020f7fffffd29ffc21f800909cfffffffffffffffffffffffffffffd29ffc21fffffffc00484e7ffffffffeb0ffffffff16ffe137d6b,0x463108427d5ffc541507ff57fff8a82a083dffffff32cc6334c6098cb334c631cc6213ff9963fffe210955ffffe6598c6698c1318cf698c6398c4210dff8cb1,0xf83ff88c0307fff7fcc632cc6334c0318def18cf698c6]) (hintWords 512 56 [0x960f11e2d1e4b11a8d13180ba5d2e974c05d2e97559263b0f47a3d1108844223399c442211088d0684aabd52685719ccead569a0d06633120912b951a15268,0x5bc11068357a0d06b75a8f44a225acb4425d11168b448242bc8b21532989058140bccc61308bc5e2f178bd622f190c8ce6158998cc5e2f4853a673791478ad,0x5c2f178bc53ae65ca753a9d4ea753a0d06a75cae972a75ca9d4f2f53a9d4ea753a9c42a753a9cb05853961052e26a0d0693410a0ba6541a0d06835badd2718,0x41aa954aa554c554aa5519cceaa552a8ceaa55b0556aa9810906c05fa0d0683552ad7e96412f57a8341af97a6d5eaf57abd128957a96412f4daa753aa150a8,0x9c4ea65399c22a6f339acc25d36414d514834188a668341cd2673241b11069641b0d06c361b0d866e552a984c21130956c25520e60aa552a9548a41ae506aa,0x1073d9e20a793a5ba5845399bae67682])) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_d7_4 := [[ES,GY,II,JK,LP,ME],[ES,FL,GY,II,JK,ME],[AX,ES,GY,II,JK,KZ,ME],[ES,GY,II,JA,JK,KZ,ME],[BL,ES,GY,II,JG,JK,KQ,ME],[FC,GY,II,JG,JK,KZ,ME],[I,FC,GY,II,JK,KZ,ME],[EJ,GY,II,JG,JK,KZ,ME],[I,EJ,GY,II,JK,KZ,ME],[BY,CX,ES,II,JK,KZ,ME],[BY,ES,FS,II,KZ,ME,NG],[ES,GI,II,JB,JK,KZ,ME],[BY,ES,GI,IB,II,JK,KZ,ME],[BY,ES,GI,II,JK,KL,KZ,ME],[BY,CH,ES,GI,II,JK,KZ,ME],[BY,ES,GI,II,JK,KZ,ME,NG],[I,BY,ES,GI,II,JK,KZ,ME],[ES,GY,II,JK,JU,KZ,ME],[ES,GY,HM,II,JK,KZ,ME],[BY,ES,GX,II,JK,KZ,ME],[BZ,ES,GY,II,JK,KZ,ME],[BY,ES,GN,II,JK,KZ,ME],[CB,ES,GY,II,JK,KZ,ME],[BY,ES,FT,II,JK,KZ,ME],[ES,GY,HY,II,JK,KQ,ME],[ES,GY,II,JK,LR,ME],[ES,FY,GY,II,JK,ME],[ES,GI,GY,II,JK,KZ,NB],[D,CX,ES,GY,II,JK,KZ],[ES,FS,GI,GY,II,KZ,ME,NG],[L,ES,FS,GY,II,KZ,ME],[CZ,ES,GY,II,JK,KZ,ME],[ES,FS,GW,II,JK,KZ,ME],[ES,GY,HH,II,JK,KZ,ME],[ES,FJ,FS,II,JK,KZ,ME],[DT,ES,FS,GY,II,KZ,ME],[ES,FS,GY,II,KQ,ME,NG],[ES,GY,II,JK,LS,ME],[ES,FZ,GY,II,JK,ME],[ES,EX,GY,II,JK,KQ,ME],[ES,GI,GY,II,JK,KZ,MJ],[D,ES,GY,II,JK,JW,KZ],[AR,ES,GY,II,KZ,ME,MN],[I,AR,ES,GY,II,KQ,ME],[CH,ES,GY,IB,II,JK,KZ,ME],[ES,GY,IB,II,JK,KQ,ME],[ES,GI,GY,II,JT,KZ,ME],[ES,GI,GY,HP,II,KZ,ME],[BW,CH,ES,GY,II,JK,KZ,ME],[DO,ES,GI,GY,II,JK,KZ,ME],[CQ,ES,II,JK,KZ,ME],[CK,ES,GY,II,JK,KZ,ME],[ES,GF,GI,II,JK,KZ,ME],[ES,GI,GY,HJ,II,JK,KZ,ME],[ES,GY,HJ,II,JK,KZ,ME],[ES,FM,GI,II,JK,KZ,ME],[DT,ES,GI,GY,II,JK,KZ,ME],[CR,ES,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KQ,NG],[ES,GY,GZ,II,JK,KZ,ME],[BA,ES,GY,II,JK,KZ,ME],[ES,GY,II,JJ,JK,KZ,ME],[ES,EU,GY,II,JK,KT,ME],[ES,EU,GY,II,JK,KQ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7_4 : LevelN true n43_T 7 n43_d7_4 :=
  levelStep_fast (nl := 106) (nx := n43_x6) (hintZip n43_h 1854 (hintWords 32 102 [0x35a2ffe5d6b5afc3f0fc3f02ffe58c230d6b5a414a5297ffffca5294a5294a5294a5294a58c631fc4a5296318c7f1294b129610840a529610840a52c0a584210,0x2e205fe91a7e34a5610b56d5b56d5b4c16b5a6699ad69164001605fd610b56d5b56d585a66b4cd6988d593fffffe5f97e5f96318c7f18c6312ffe5294bffff5a,0x212000f085ef78000004206a5a02009f60099273807bc1fffffce738f7941c4211c0000d109ad001bc10b8003c007bde00001c000a068802681a06801707fe0,0x84000213340d6b5ad2116b7bfff5ade0003fffbfef7bdeffbdef0000b02fffffdad003eb0016b5800007c0000001085e10ffe1094010eb410802d0a42408084,0x18f698cd6b08d693ff781a1081e8781af7bcab7b56133fff7accf37de223c8003c21000000000d004a07ad665b400100065accb5808227feb07fff07fe06ada4,0x6f5842f1bc6f2adef0bda65ada67acc478c9ff81ab6b5a4204345b5ad319ad6b54a0016afafe0085a05280b034af52cc15b4c059882513ff0356d6b484085ad,0x60f834800d03001ce7200352868fa348003ff4536008400a6c030a87b4a761503e31d3631ef631efe0001e06b5ab6b5bf790806b40d6b1ed319ad6b4631bc63,0xcb318c318c6018c035286018c0350060980a52806050ca098000000031806a50cb399640040107010807c63f8c601a86018c00769ce00d4a180630000000d40,0x86210c31ac6b5ad6b5afe60846b4216b281745ad615accb5b4c702c265904b20c6b5ffe318c6a1ad631ad6300c63ffc7f03c6420c63198c632cc630cc7398c7,0x63fc57f6b40631966334c631966698c6118c427e235ad6d305605a16b5ad6d584cb300cb208831ac6d698cb334c3304d3f98dff98cb37da6334c6318c7318c4,0x2941ffe388c78a7e941ffe38c631f8c7fa52941ffe3fc63fc463f18fe3a0e9f1d28018ff4a7fe318c6e18c6350fe3a53ffffffffffec18ffffe59f58d6b0000c,0x6a007694ec6107ffb52b7f5286318fe31fc7ff8fe31fc7ff8fffffcb418ddf1ffe3fffffffffff8c7f1ffe3fffffffffffffff450637506318fe3f8e231fe94,0xe003b6a56f6006fe42116f2114a5294afa94000c6a57d4afa800fa8007fdefffdef7bc0ffbdef7bc6f000c6210c6018cf3194a3194633cc6fa3fb0042007f60,0x24230465b0c452d4b2289ff908127c9f2409f2408b22c8c2108451084229442048a27c8a2288a2288f23c8921084f908427d0ed8021001db00d4a1ed29d8420,0xc631086529296b7ff0042002940335eb32d6d3080a59924128870042700c211806a18021001c900d49184210803c08c2a0a429080210000000d4018120f8780,0x1a6004c41289f67c2230826fc7e6598cd31826698c6398df8bdef0840f43c0d33d6d5accd6accf3088f2180b5294651946599e6fb4c6698c6304c6334c6318e6,0x66208645280000426029405980f72d4d5ada10abfff84c03088a2294007d4a5000a52bfffa94a50c0e18021fa94a528000855fffcc10800a500c07b1ea5b56b,0x1004010842000421084240900401064011a4010c421881200c631863085e60ac0300c267ad6d5b463598061f06401063084631f1660bc601816f099ab5b4cf,0x2000021084010046100401]) (hintWords 512 56 [0x55b145e8562b150a5d35a19111d8b2dd5eb7178bc5e2f178bc5e32190b0f8321108844221209048241109048241209048241108a4882120927b3b9b4d2632f,0x292258ac5974f8c13e2e975349a59981305d2e974ba6d141b5543955874bace671758a2f65b2c4c30130f4422914325908817a158a8562b158a6b17c8156c5,0x48240442269b4c442269b4d8a266289844d36988844221134c44221108844d369b48ea6d3a8998ac5130884422112ed76d15daed76bb5dcb452bb5db445229,0xc562b055cc562cc27e2f1790a7e9a370bcdc6c60300629a4d19c5e9a339bc7a2b468951a8d46a351a981ea052090])) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_d7_5 := [[ES,GY,II,JH,JK,LB,ME],[ES,GY,II,JK,KO,KZ,ME],[D,ES,GF,II,JK,KZ,ME],[BO,ES,GY,II,JK,KZ,ME],[D,AZ,ES,GY,II,JK,KQ],[GY,II,IR,JK,KQ,ME],[AE,GY,II,IR,JK,ME],[CS,ES,GF,II,JK,ME],[ES,GE,GF,II,JK,KZ,ME],[C,ES,GF,II,JK,KZ,ME],[ES,GF,II,JK,KQ,ME],[AM,ES,GY,II,JK,KZ,ME],[ES,GJ,GY,II,JK,KZ,ME],[ES,GQ,GY,II,JK,KZ,ME],[BK,ES,GY,II,JK,KZ,ME],[GY,II,JK,KZ,MA,ME],[GY,II,IS,IV,JK,ME],[Z,GY,II,IV,JK,ME],[I,GY,II,IV,JK,KZ,ME],[GY,II,IV,JK,KQ,ME],[AE,GY,II,IV,JK,ME],[I,BG,GY,II,JK,KZ,ME],[BT,ES,GY,II,JK,KZ,ME],[ES,GW,GY,II,JG,JK,KZ,ME],[ES,FR,GW,II,JK,KZ,ME],[ES,GW,II,JG,JK,KZ,ME],[ES,GW,II,JK,KQ,ME],[CO,ES,II,JG,JK,KZ,ME],[AT,ES,GY,II,JK,KZ,ME,NF],[BB,ES,GY,II,JK,KZ,ME],[AJ,ES,GY,II,JK,ME],[I,ES,FJ,GY,II,JK,KZ,ME],[ES,GB,GY,II,JK,KZ,ME],[ES,GY,II,JK,KH,KQ,ME],[AT,ES,GY,II,KZ,ME,NG],[AT,ES,GY,II,JK,KQ,ME],[AE,AT,ES,GY,II,JK,ME],[DT,ES,GY,II,JG,KZ,ME],[BC,ES,GY,II,KZ,ME],[ES,GY,II,JG,KQ,NG],[DT,ES,GY,II,JK,KQ,ME],[ES,GX,GY,II,JK,KQ,ME],[AK,ES,GY,II,JK,ME],[EF,ES,GY,II,JK,KZ,ME],[ES,EW,GY,II,JK,KQ,ME],[ES,GN,GY,II,JK,KQ,ME],[AE,ES,GN,GY,II,JK,ME],[I,ES,FT,GY,II,KZ,ME],[ES,FA,GY,II,JK,KQ,ME],[CV,ES,FT,GY,II,JK,ME],[ES,FT,GY,II,JK,KQ,ME],[AE,GY,II,JK,LM,ME],[Y,AE,ES,GY,JK,ME],[AL,ES,GY,II,JK,ME],[R,Y,GY,II,JK,ME],[R,Y,GY,JK,ME],[Y,ES,GY,JK,LX,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7_5 : LevelN true n43_T 7 n43_d7_5 :=
  levelStep_fast (nl := 106) (nx := n43_x6) (hintZip n43_h 2431 (hintWords 32 102 [0x129018c6319269a8c6efcc6599e6699a6318c2318c4310c002c2100000034cf5accb68002000cb019ad0112418c2100c6108c0300cc61b52d318660187c19104,0xa5d947fd8f63197652976519763def7bf8c7f294a51ffe386f702ef65180000007c00c2100c0300c0318c0318c6318dad7842b78de3699eb6ad6632de620de4,0x86210df529535294a5355f6fe7322be418c63f8c681a3e3f8c65197e3ffffff8c7f1ffe347fe82ffe52a10342068ffd08ffd08421084206318ca328f631f365,0xc934d46377e632ccf334cd318c4310ca518c9318cd328d3518dd518cb33cdf698c2698c631986208c43294a529bf6fdaa6a8d137cca334cd3289f27c8a2349f,0xc421800018060980601966799a6698c621886fcd4a4a54a529494a5299fe6952549fa92954d538cd5f52bff4a7e94a52a9a67b4ed2a4a5294ed3b4a529318c6,0x240200000028170240218c6669866098a03190031966799a6698c62188639cc1698060980641966799a6698c631086528c1698060980651966799a6698c6,0x12902549120000140a02802408094812a489294a402480000000a05c0900800000090080948100000a01080910009481494880a50009481294a4024812a48800,0x12903de04a55f7bca04a50a480004a5296a52d6800dba5374c1224a522489294a522489294a7294bb37cdc4948849489c84a50842108120424a448421004a400,0x140f812040120295005014042009401004800000108001290014a00129003e5814a92812a4fc0948005295204a9254a52900000000000281f0241002405,0x82310cb344cb344c94bd610bd6d0856f5bd6d5ad6d584265bcc45bc81085e10abe1094010e9410802d0a42408084084804a4004a409525004a409524a94a520,0x273f8e311fd29f84210ee619ec230ec290a43b0ec231ac2158d7f5fd610adab6acd132feb208831ac6d698cb334c3304d3f98dff98cb37da6309a6318c421be6,0x630856f7ad6f5842f5bd6f5ac216ad6d33d6623d64f00060182618d610ac6b02c0b0856b5ad7f584415816002cf338c211fc731a4214a67f9a7e3fa467084ff,0x106599e6699a63188d318c431882310cb5781e300c10186108ce9084e919523384271c6232a525084211876148521d876139c2139c7398cb34a6659ce730ef61,0x3183e0053e0084000000350020480a3187600fc1f0001f0001f003ff07c0f18fe80042003b600854376d3b4ec1b07c0076c6318f7b0011f6980609806,0x3e1084200f0290a43c080230846350c0348fe300fe1e0c210fc3f0b3ff0843f487e1087e10840000063ffc010806a00409014630fc01000000000000000f83e0,0x61485210076109dca3b8601806908520739c900dc9180213800000fe003860483ff084e1081c1770230f0290a43c080270042700021001c9000210000000120,0x12148781e04ea084ea1a9435253f57d5f0f1413ffff087ff52bff0042007fe0181432a525087ff08761d8428087e1ffd21fffe1087615243b084210876100401,0x215255408421005411854148521504010842a18429084210988d310260980641966799a6698c62188638c2138d210a46a48d410a87f52be3fa53f0842118541,0x37b1806318c0007c6b18c0318c6318c631dc2118fff004201a8032a52a08541f854a529405014a5294a0854a18fff00420029401a8032a52a0854752941d842a,0x60f8c21194031fc0318c23180601806000fe30802318cc61b4c330cc330ccd334c631086210c3198083006818ddb1b86108c7f18063084691ec601fc63fec63,0x340983f3f826a516600167ff9660fce60023ff4000a5015f5201ff83fffffea514000001f0200a0501f014a802100fa00a0280807c000000300c630000318003,0x1230846008403524600840350060480a1084230a8290a428080270042700c0a1940900000004080814a0000000140a03ff07d4a87c00814a0501400000087c1f,0x26599665743f0a43f0942302ce657252e9a4a99a4a99a4a59a4a57252ea4634296699a4a599529294a5294a5294a5994a94a5304c1254cd33495304c1252a665,0x134a5254b929715292b929715292d231a25294a6694953b4ed3b4ed332a525294a5294a5294b32953bda5d4fb9df8ba9f8d26599665]) (hintWords 512 56 [0x550e5561d14108a6301e1f0842553a9c422153a9d506c6b35998d66b35a80d6653587a3d1e8f47a3d1e8f5a853221107a3d1e8f47a3d1e8f4785f3e0f078a8,0x40a058b3540a050281a2241033f484fa8733a24ca8d45a2186849a190c86452470f686da9648d1a8da1a36848d468f68341192a954aa552a954aa552a95632,0x40889022240b71b84f2793c9edc6e13c9edc502807aa0500f47a3d1e8f47a3d500f6782610a4120909d326723d644e0425262cdd028140a050281])) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_d7 : List (List Nat) := ((n43_d7_0 ++ (n43_d7_1 ++ n43_d7_2)) ++ (n43_d7_3 ++ (n43_d7_4 ++ n43_d7_5)))
theorem n43_l7 : LevelN true n43_T 7 n43_d7 := (LevelN_append (LevelN_append n43_l7_0 (LevelN_append n43_l7_1 n43_l7_2)) (LevelN_append n43_l7_3 (LevelN_append n43_l7_4 n43_l7_5)))
def n43_x7 := toC16 n43_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len7 : 377 = n43_d7.length := by decide +kernel
def n43_d8_0 := [[DF,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MZ],[DR,ES,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KZ,ME],[D,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KQ,ME],[AE,ES,GY,II,JK,ME],[ES,GY,II,JK,KZ,ME,MV],[EC,ES,GY,II,JK,KZ,ME],[EE,ES,FS,GY,II,JK,KZ,ME],[EE,ES,GI,GY,II,JK,KZ,ME],[D,EE,ES,GY,II,JK,KZ,ME],[EE,ES,GY,II,JG,JK,KZ,ME],[I,EE,ES,GY,II,JK,KZ,ME],[ES,GY,HZ,II,JK,KZ,ME],[E,ES,GY,II,JK,KZ,ME],[ES,GY,IC,II,JG,JK,KZ,ME],[I,ES,GY,IC,II,JK,KZ,ME],[ES,GY,IM,JK,KZ,ME],[ES,GY,HN,JK,KZ,ME],[ES,GY,II,JS,KZ,ME],[ES,GY,HQ,II,KZ,ME],[ES,GY,II,JK,KZ,ME,MP],[ES,GY,HT,II,JK,KZ,ME],[BV,ES,GY,II,JG,JK,KZ,ME],[I,BV,ES,GY,II,JK,KZ,ME],[DF,ES,GY,IP,JK,KZ,ME],[ES,GY,IP,JK,KZ,ME],[DF,ES,FB,GY,JK,KZ,ME],[ES,FB,GY,JK,KZ,ME],[DF,ES,GY,II,JK,LK,ME],[ES,GY,II,JK,LK,ME],[DF,ES,FF,GY,II,JK,ME],[ES,FF,GY,II,JK,ME],[DE,ES,GY,II,JK,KZ,ME],[DF,ES,GY,II,JK,KZ,ME,MT],[ES,GY,II,JK,KZ,ME,MT],[A,ES,GY,II,JK,KZ,ME],[DF,ES,FG,GY,II,JK,KZ,ME],[ES,FG,GY,II,JK,KZ,ME],[DF,GY,II,IW,JK,KZ,ME],[BF,DF,GY,II,JK,KZ,ME],[DF,ES,FS,GY,II,JK,KZ,ME],[DF,ES,GI,GY,II,JK,KZ,ME],[D,DF,ES,GY,II,JK,KZ,ME],[DF,ES,GY,II,JG,JK,KZ,ME],[I,DF,ES,GY,II,JK,KZ,ME],[DF,ES,GY,II,JK,KQ,ME],[AE,DF,ES,GY,II,JK,ME],[ES,GY,II,JK,KZ,ME,MW],[DZ,ES,GY,II,JK,KZ,ME],[EK,ES,GY,II,JG,JK,KZ,ME],[I,EK,ES,GY,II,JK,KZ,ME],[GY,II,IW,JK,KJ,KZ,ME],[GY,II,IW,JK,KZ,ME,MZ],[ES,FI,GY,IW,JK,KZ,ME],[ES,FP,GY,II,JK,KZ,ME],[ES,FS,GY,II,IW,JK,KZ,ME],[ES,GI,GY,II,IW,JK,KZ,ME],[D,ES,GY,II,IW,JK,KZ,ME],[ES,GY,II,IT,JK,ME],[AA,ES,GY,II,JK,ME],[ES,GY,II,IU,JK,KZ,ME],[G,ES,GY,II,JK,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l8_0 : LevelN true n43_T 8 n43_d8_0 :=
  levelStep_fast (nl := 377) (nx := n43_x7) (hintZip n43_h 5770 (hintWords 32 102 [0x108409a2689a2689a26e4d9320c8364d9334cd308822088220882234441089111044119c2398e211a4810846ea04211ae21198211ac213446f884d1198230844,0xec19c270dc63084681a06249c270892908529124431247139c270fce7084e842103664624a447104e1384e208901108230882910449088220a1084490ce72e8,0x9524400840000000502e048047104e110401104415052148441005820a0220202205c2203022008220082207c220442201ce139c3d3a0e709c323a0e738427,0x14d700e63c400300c0300df699bf339c028106400a6a2986629c62b446134a639cc021c802389f2288d24486210c233082230c80042e000210014a0002100049,0xe13980601866019a66982409004e1064e11a4490c4218e70c8a701cdd41c073506733067315a7309a7338e6610e6110e6700007000a5000a5000d3b40d7362d,0x348fa3e842108ec9df39dc5a7cb339ca5916452ccb32b8e7716312d3ffa16732b8e781650940b487e059ccb2846070042700c211807f18021681a968da969e20,0x3f39ce10fcf9fe603664794a60209c270b0213842c0e43908c390a641fa4390e43f39dce39ffdfffee39dd8fffbffe3e839dc8fa248923e89225293be8fa3e8,0xa1401012828160181700a110041283e1700e110181104e1604e70f4e839c270c8e539ce109cec19c270d0630846c1b06249c270952908529826036246e39c27,0xd437cd4598d5618cd334c6308c6618d531986310ce0042e000210014a000210020902549803e10b80000000503e0482016042c080390e42a0a4290e4200b181,0xc62198627cc43380637ce6300de37cca334cd318c2318e637cc6618c437fff635b831be6330cd37cc13420637d06364cd334c631084698c62198627cc437cc3,0xc6311a63189f098c7098c0378c337ccd334c6310c13420637d0637ccc334cd318cc218df218cc318e637cc6398dff98c1360cd364d0320df330cd334c6311a6,0x1010b02d0a4260e4c40848c304e10fc213983ffb02163190422010a5a96e4d9331822088cfb000600630019e0516c5554c5b979630dffe58b37d6bfdd8000421,0x821148e01220200802008020080230872448e208041088020882228822088221c822308421081085810b3e14843f084210a83e0ac2a0a42b0f021084308043f,0x892108421ce1914e0393a8380e4a0ce460ce4280e4100e4710e4890e4610e4110e4700007000a5000a5001c100081004a57c4201408220052514c2314e21782,0xb50162583e02080072c805afe02008007fe09008200880b800061c0109c03084601a0600840042403ba471010e12008020c802008020824384802088320889,0x4c1499ce03fc0282152bdc52eaae2a8be716bfffe10f39c0fc3ce441c4211c0001f10b9f228e00880a39024000841088000000f80000001c003e20006300000,0xa52d8b62c711c175a2c58cc16d62c9926159a2b18c616d62c99167e5394a6cfb3f39326280a0298a6260a11c47138c6716331010a026098260a626098210858,0x29264990641906418c631926459d94252832acab2ac84611842108558c84711c42318558cac23185d9765d976318c65d9765d9767f45d48acfb3e5d30b62d8a5,0x36247101c270b811004e10000000d80181208082709c2c084e10b0200f0230f0290a43c0803f9425284611842108328ca328c8328c84711c4231842318518c,0x503004820201c310b8016042c080300b02a0a4290882c09c2c0c82009ce1e9d00384e191ca0380e10c8f00306709c3418c211806c1880709c250002100209,0x14580155016e5818027c0062c9ff817f580000300e0402193a00004200294000420041204a930630250a008094140b00c0b805088020940e0062100000,0x210a83e0d1610d5410fd210fd610f021084300043f404200a4290902021021230813843f084e408000087e00000000420fa4002009f6018027c022018000063,0x4d1344d1344dc9b2641906c9b26699a611044110441104468882112222088237c4237c4237d02108df4084235c4235c42358426fc4610881087e10ffff08421,0x3e810846b8846b8846808df109a2113e89a3f3bfeff9a11317c5f1205315c5f8fe3f9a1138deff8885117c5f1204815c57108421445f42108fa2fce5d084204d,0x2028090240ae2b8a0280ac2b08484211f45f9cba108464d9320c8364d9309a2689a2689a2699ad30882208822088227c441104668882113e211be211be810846,0x4411044111a220844c0882208de108df108d240857108d7108df109a237c42688d21184227d0547cb7fdfe5420bffffe5420bfbdfe2288a2408a2288a2288a2,0x2fdbfae84745a168481685716bdfc7a4847717bf74216852178481205715c421085214908423e8bf397421081344d1344d1344dc9b2641906c9b26699a611044,0x1a26e4d9364d9334cd32108449084210d109a6420c2208822088d1104224444110461104470846f8846b8846b8846f884d11be213446808dd40842113a8f23fe,0x102008d7508cc508d6109a237c42688df1184225e97708a2288a22bbf1752f7a14422fd05448a82a0a8108a82a0a280a02b8ae21084280a0240917e72e2689a2,0xe130846fa042fa04218ae3f8849fa44208442400007000a5000a5000d1340d1344d534060180601806019a6698041100411044511a4110c4219c204902008dd,0x12371ce13864739c21f9fe847c77b8fe94fc41384e16044109c2110441184414fc3f48441104c64210844b884719ce5c4d13726c98c61104410842f84417705c,0x1243108639c3241ce73750739cd719ccc19cd611da737c4769cdf3984721ce1e9d07384e191ca739c2139d83384e1a0c6108ee340c49384e12a5210a5284fc77,0x420080211044108dc100ce0085e408175285f1085f1085f11f82000e7084e71842340d034842d4b52d1b52d398264190619b26699a609024110441904468882,0x3e0103e2100a0ea1c0402457028a6018a700bc1004228240700e060040e08400204012957108421001f100fc10980470c631908421124738ce5da2134d9c9842,0x1b96a1a86e5b968a22688426b44d6c5a2137e26884d109a2136e26d84213442134426b44d136026b800038005280052800e08004080252be0f800e0000000140,0x826904227c44108821104223044b084d209a223044110441104411044108441122420844421088a2fce5d08420421084210842108421344d1344d1344d10859,0xc62108d310c6348c411886f9866a50c6ee0c6a2cc6ab0c6fb4c6fb4c631986308c6a98c231886fa3e88fd9f67fe847c4d1344d1344d13624893e4412246122d,0x20641be6619a6698c6234c4318d231046219c031be7319c031bde31be651bed31bed318c6618c731a46308c621bf8fddad3198669be6e1a503190831b26699a6,0x3ebbfd8c0039ce18c6234c431be0318e131be031bfe31866f9bed31bed318c621b26940c6420c6f9986699a631a44318443184631cc6918c731bf831b8669b26,0x39c943884239cbf1a2134d9c98821104651f81ff147307ff6738c632084439c1344dc9b26ffc44113f70300c00c60702f7f7ae05a94b72ee2b9bffb8966ffeeb,0x3fb8ee3bdc6108ee10770fb3f1db9165096ff2fc8bba7ffbffe9bf97fb9eff3fecbb842118ef9ce339cbfffcf87815042aa2b9cefb8a5a94bfff8bfaf9c0879c,0x3e8fa3fffa3e8fc908423f2421084211ffa1084211ffa11fea108fa10847d0847f9cffe5f86f9b86e5096e1bfee11e73108c611fff10dee1be6f9b9425b86ffb,0x6c60c4948841384e1104270844110441184414882248441107fce7ffcffffffff1ce7f1ffff1ffffe8fa3e8fa3fffa3ffc2108fa10e41fe7423ff423ff423ff,0x220082201c2207c22044220082209c2209ce1e9d07384e191ca739c2139d83384e1a0c6108ca360c49384e11252708449489221892389ce1387e7384272eb45,0x4b117e417c45593fff801f5adc0085c0004200294000821100024812a48801080000000a07c090082208441004411054148521104012882508808088140880c,0x141f056150521f87e10842129421d2021f85a14848189081090a409c2110427207ff7842f7bca8414214b52d89224fffff11044fad6c00c6007fc0a2feaaabeb,0x162bbd625896212c4212c4f5d842109625aee25adeb7adeb789627ac427ad6b5884bcf33f42108109eff89777bfeb12d627896bfbc210bc2167fe90856108421,0x136109224892970929fa042124424892212449488494a5294892248922109221253f16529fa108466f9b8929108494fc484211f43fe213c4f13c577adff5bd6f,0x9f24724cfc90c922225896258a4b7c962589f85ac21105027c44110441409f110a51448424085230842d882824424a44242129fa2e248922ba5374210812449,0x1a6764e63e6062cd06420a6a6586666062b446134a6108c220882208822088d2088231044308cc2088c37fe5fc0bffffe5ffca280a0287c50f8be2fc724cfc85,0x9f5a5732ad6842d6b5c16b12cc25ae0b32d6b5b17fbad7f5fdad691a46b5705a44b12fe89a213bfeff9a1131344d1344d1344d8e4d9f9a6641a39367e6688c2,0xc0ffcdf27fe4ce4a84156c62e10f896612e30818ab59529fffff6b5a4691ad143e917c49fc57758d7f5f62b5d28ba2d6baad6b5ac845ad79c2fe65fd66593eb,0x3fe4a7e048fe919089ca520300c422529e35ad2348d6a5332a5284252b4b170480eb309603a4c95ad314a4496a6096fe2039c00f7a3e7023152be426529ce3e0,0x2e2b884210a0287e689f51344d131091344d0810917a5ddf415122a0a8288a2288a2289022bbf1752f7a15082944228a0280ae2b89024084210a028252008400,0x12a4fc403a44928000000000000a07e00f82208000907c40825c248009100495244081d368092c02529488004dfb7f0be2f8be2ffbf1f46f7efc42f8bf0f8a02,0x12148441104e70c8a739c3d41ce70d0670b06709527089270fce70c4e70b027088270b800040004a40052802100a0ea200402458028960189800404892002120,0xe7084e71842398d03124270a5284cc7f48ce109e6844c77b8fe94fc4109c211044118441]) (hintWords 512 56 [0x130a9cade130ac54e46f86dba26148a852e313389c02970b81bcdd6f8882225120904a24128944826120944822128904422108844221108783a1d0db79ba11,0x7a3cde4f11c8e05e2f178bddaeb133c05e3717bbddcec163a84c2676bb04ceb750bc682f178bc66e9178cdd02c190c8622a17899ce2e168a1cc2a160b1c21e,0x1142844222292613082288a08fd79045bc2283889f8f18309a0b047d8e6070280c008231208c482317f905fcfd7e3ec22397d3e5f011088a1eef67a8e07038,0x870be02347cc4e2511190ca1b102740058f81643044260f0c5ee4e1313a141b18bd84c4e87c2c62f518130990e86930984c84c20970c8592c94fe7992822dd,0x130f47a261e8f47a3d1e8c07a3d1e8f47a3d290f44a3d818907a3d1c9447a3d1e8f47a3d1e8f62c3d1e444783c1e0f0783c1e456283c1088479027fbe9e84e,0x32c946d241b48e3d1791486411f8f476391b8d4663117210d0842f160b85a2c140c8642c160c8642c2a8b05854160c46231224487a3d298f4883d298988844,0x381c0e070131c0e01190cc07222130883c6e0d99e52670ec943b2f37c7cdf1a37cb8db2d17ca2492c14460ba3995caa53281c8d86c65939964c361b0d86c65,0x391c8e53238cb66271])) n43_cfg n43_l7 n43_len7 rfl (by decide +kernel)
def n43_d8_1 := [[ES,GY,II,IW,JG,JK,KZ,ME],[I,ES,GY,II,IW,JK,KZ,ME],[ES,GY,II,IW,JK,KQ,ME],[ES,FO,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MM],[ES,GY,II,IQ,JK,KZ,ME],[BF,GY,II,JK,KJ,KZ,ME],[BF,GY,II,JK,KZ,ME,MZ],[BF,BY,ES,GY,JK,KZ,ME],[BF,ES,FS,GY,II,JK,KZ,ME],[BF,ES,GI,GY,II,JK,KZ,ME],[D,BF,ES,GY,II,JK,KZ,ME],[BF,ES,GY,II,JG,JK,KZ,ME],[I,BF,ES,GY,II,JK,KZ,ME],[DM,ES,GY,II,JG,JK,KZ,ME],[I,DM,ES,GY,II,JK,KZ,ME],[DM,ES,GY,II,JK,KQ,ME],[AE,DM,ES,GY,II,JK,ME],[DL,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MX],[DX,ES,GY,II,JK,KZ,ME],[EN,ES,GI,GY,II,JK,KZ,ME],[EN,ES,GY,II,JK,KZ,ME,ND],[D,EN,ES,GY,II,JK,KZ,ME],[CM,EN,ES,GY,II,JK,KZ,ME],[ES,FI,GY,II,JK,KJ,KZ,ME],[BY,ES,GY,II,JK,KJ,KZ,ME],[ES,FS,GY,II,KJ,KZ,ME],[ES,GC,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KJ,KZ,ME],[ES,GY,II,JK,KJ,KZ,ME,ND],[D,ES,GY,II,JK,KJ,KZ,ME],[CM,ES,GY,II,JK,KJ,KZ,ME],[ES,GY,IH,II,JK,KJ,KZ,ME],[F,ES,GY,II,JK,KJ,KZ,ME],[ES,GY,II,JG,KJ,KZ,ME],[ES,GY,II,JK,KE,KZ,ME],[J,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KJ,KQ,ME],[ES,GA,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MI],[ES,GY,II,JK,KA,KZ,ME],[AP,ES,GI,GY,II,JK,KZ,ME],[AP,ES,GY,II,JK,KZ,ME,ND],[D,AP,ES,GY,II,JK,KZ,ME],[AP,CM,ES,GY,II,JK,KZ,ME],[EI,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MU],[ES,EZ,GY,II,JK,KZ,ME],[DN,ES,FI,GY,II,JK,KZ,ME],[BY,DN,ES,GY,II,JK,KZ,ME],[AR,DN,ES,GY,II,KZ,ME],[DN,ES,GI,GY,II,JK,KZ,ME],[DN,ES,GY,II,JK,KZ,ME,ND],[D,DN,ES,GY,II,JK,KZ,ME],[CM,DN,ES,GY,II,JK,KZ,ME],[DN,ES,GY,IH,II,JK,KZ,ME],[F,DN,ES,GY,II,JK,KZ,ME],[AZ,DN,ES,GY,II,KZ,ME],[DN,ES,GY,II,JK,KQ,ME],[AE,DN,ES,GY,II,JK,ME],[ES,GY,II,JK,KZ,ME,MY],[DW,ES,GY,II,JK,KZ,ME],[GY,II,JK,KZ,LN,ME,MZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l8_1 : LevelN true n43_T 8 n43_d8_1 :=
  levelStep_fast (nl := 377) (nx := n43_x7) (hintZip n43_h 5914 (hintWords 32 102 [0x2b5ad7f5e5704ad624ad7ffad695b1655a16b5ac6b02fde5adc05ad6b5896b82d625ae0b5aecb5896b5ad6bfe5605afebffeeb5fd7f5c16912c4b5fd6b5b2ff,0xa9827e94ee699ed3b827fb494a92a6692c131da7704a5295ad6b0852bef96ba296b5ad610dd7f5afebfa52b5ad2b0ac3c4a5732ad6842d6b5c16b3ac225aceb,0x926922221984230c235882214c8423e94fcb3996693a4e9824a9fce739a6459966984e6984d294a5332cd25495259cd314a6259ccb1ffe309cd334c2659a530,0x2319b3ecfce2c989a2689a2689a26c6268fcd399a333462667cd1688c28b4ce89cc78b8d22c66837511894d48b0cc650c58b446f8a2d29842308822088220882,0xe10c8f33b06709c3418c211cc6c1892709c2548921385299a663fa47139c270fce7084f38c6636307f4a7e209c270d8213842c0882208c220a429088220fe33,0x181700400882004d204a93f100e1104a000420000000281f703e1885c00241f0b981705810044110541106ceb05c7094290a42208027387a741ce13864729ce7,0x18f5bd6f5bd6f589eb13d6b5affffffe847c427bfe25b1effafef5896f12c4b12c4b1084c5ad625884b12c4b702610c9d3000210014a0084128500404a0a0580,0x21ffd08fa441089290852912449124421043f17c21ffd08ffd8cffc4912442105c108441108281044110442488220fd1f44beff884f13c4f131eb7fd6f5bd62,0x91c933f20a04f888220882813e224484240962d8a5294b6b16d628842b1042f8ac2240902149327c9f2448424085293f68584c088410885f40432fb0411044c,0x84fa084592cb2104b2108427c84fac8d21084211842088427c8325091251642556422c9f31098210d43104427c841188427f45d40bffffe5d7cb1c933f21499,0x24ffc84244852208b230962908259084213e4fb48421084610822108021c802789f2289127cc426084338c41109f210462109f8ad8b5908b27d64213e409265,0x164fad625916bfac0bfac21090842108127da42108409024013c4193e4490c42188409265213e821164612c92104b2108420884230841108721be421c86fc484,0xa10fd010ac2b0ac240c48c2042208482204e10fc213903ffac215b1655a1610ad6b5ac9127d6cfad7f5fd6c5904b1116c5afec02c6b02fcba2d6baad6b72d62,0xa94a4bf68be96e5b96fffff89224ad8bf8063003fe02d4a5b96917dbffa44b6ffff003eb584215842c5fd610856b0843f084210a83e0ac2b0ac3f0fc2108433,0x125dfd25d94a9fa4bb8a4bb995294a5ef4dfe9fac2b0a4214a78952d4958429e278b5bde52a5284253f4b5296b5396a529489a93a43f4a4ed0ffef4a5ef79508,0x10842109ffd28fa1284a3e8423e94fca5295294a52529525495258a53f294a58ffff2fd29295294a76549769da7692c1254953b4ed2e49d27495254976549774,0x46134a6630cc208c2230df4a7e94a5292a4bf4a7fffffe5fa53f2a5294fd3f4fd0942509fa7e9724e93a509fa51ffa51ffa13f4a3f84a3e8424a84210842129,0x12148781e07f284a5067d9f67d9ffb7ed8360dfb58df9be6f9be6bfcdfb99a669ae4b92e4b92ff25d84692e433084619df398ffb98bf4191f29aff6199f118ad,0x3a741ce13864729ce7084e760ce1386e319c21b8d8360c49384e12a5210a5304c06c48e27384e1f9ce109e1ffc06c60e094c041384e16042708581e078118781,0x350c01080104806a48c01080000006a00c090402c08581006e1b8c3750521486e10058c094280202505c2c19c22194220082507c37044370302209c2c09ce1,0xe10b02408421007c118521487e100421ffc84093e4f920441164613e4590842114421084010e4013c4f91a4890c421ae623084b908c310847002170077086e3,0x6409024013c4191a4490c42188409210213a8211641912459084210846108721ae421c86213a1404300c0211842b584290fc24092e10902c09021186e109c24,0x1ef7bde27bc4f23c8f7fde27b1e213c4fffc24093ffca95901ce007fc0ce7ff8ffe007d4a2120847e8bffd9ffafeb5fc2120844613f7f82fffb0800842421084,0x14fe3d4f43fef789ed13de57b7ef7bd8f7bdef13d827bc427bff07fdff7e9e57fc847b5edffe2f899ff799e4fbc8f7bc4a7f1ff53de843df17bc4f309ef2bccf,0x9ff93ff27e84efc95fd7e4f918c27c9f27c9f2569fffc9ff90842108c21184fc1ff781fa781ff7be2f7b5e57b73f8bc0d7fded7bfefcbc4f7bc4f7bc5f789ef,0xa6ae586666a62b446134a6108c220882208822088df93e2208c4110c233082230ddfd3ffa7ff5afebfffffffffffffe91ffebffe4992649f24724afc9fc93ff,0x1e613d4e5194c791ff511ea13f8a57d44513ff5314c1284aea3e8ffd95655884544d1344d1344d137f9367e6ca0c841b2c33326fb4cdf99d9398f9718b941908,0xe17ff390042007b20665f97ff3fe702113c4f4e53f5295956419067391645918c61187f95280a5000a5014a2122d5354a5670a0181f51884ffd4a5294afa942,0x4fcab2a12b9c0042007b80e70844b52d5672a018062106319064ff339fab884238aff0077984f01f86fff8f63f9c7884f52b821733c4650a47f2ae705979c39,0x1ef7bdef035ed7fdffcbde27bde97bdec7884f13d4a02940029405294a8a95f5654a8a80a07d595673f5654a567f95294a52bea509e013d4e503ea53d8f529ea,0x22d7b5ff78de1785ef13fea7bd087bfef79de113de7787ef7bd8f7bdeffbf2f609ef109ef529e9781ea781ea7bdef53fef7b5e57b54f53d4ffbde27b44f795ed,0x14a5318a5294aafd4ae7d4affd5f52beaffd4ae714affd5552aaafffff57ffffab9f52bff5569f5319f62bffffffffb3ece71e10f1fa795fc0854f7bde27b5ed,0x18a0014a0300753155003820010200805e08450094aa8000000000381f0440e00140a8040f881c108004080201f821300252982108420019d5295f528ea3a94a,0x14af8fe94fc4109c2150441185414fc3f48441104e70c8a751c3d41d470d4e3386ac38ce12a4e1124e1fa8e18a8e1604e1104e1700007004201408020050300a,0xbbda9505738a57fea8ffeafabffffd4affe1bdc15cda95ffff6afd37fdc15f87f72dff7bdff7f3a8213a8ec184e138d4350d210a5284a86a48d410a94842875,0xd5a88cc654c5688c2694cc61ae4b92e4b924c255846c89fb90cc2118611984111864215f51d475394557d5f5155f5295f5294a5420a5736a57e1fdaa7b2aa6a,0x704a60209c270b0213842c0a83c08c2a0a641fa43c0f03d94252832acab2ac87dbf6c1b06d5ac6fcdf340d235586630d0699b033be731fee348b2820dd47645,0x2c09c2c0c981aa8290a43708027387a7428e1386472a8ea384323c14c19c270d46c184e11a86a1892709c254a4214a60950d491c54709c3f5282152bff50d4a,0x9f211862108e0402193a00630250a0080940c005810014a008070b035000210020900805088250254980021000000381f0c42e00140a8120805810b0200dc22,0x8120c210853f084e121c2160481084200f8390a4290fc200842a5108127c8a2288a2288f23c892108a21084f918425c842008a2008a2288d24486210ce31184,0x9f52980204212108321084484812009e2708d22486210c4204905109d4109f23c8f224842108423084390df210e43109d0a021805410bc21fa4217854120481,0xf9618b9419082999961999618ad1184d29842330823088c329412049ffab2a57fe42294a57d4a7b1ea53d297842450880528005280a57d5157c0057d4e0298a,0x13f104e1385811042708441104611052148441107e8a23f467d9f6211f1344d1344d1344dc9b26c9906664d9619a6698441104411044111a41104620886764e6,0x421000c100e310d8039c3d3a0e709c32394e73842739d83384e191d8338ce109d8360d03124e1384a9484294a1341b12389ce1387e738427a21141b18cf8fe9,0x3e21196f7b8031b80360c6c1806a180630010200d4a180630000000d4018040f884328d0040ca060d8338d8328c4010ca0f8d8088d8010062180081006a50c42,0x28bce59fcac595ad82c88421084b1144d60b225b7f0fffff593eb2656b17c63fd21f4211ffafec58b2b5bc8f208421085f17c45168442344269851314c21096c,0x3ec67fffffff7fb3ff25fecc918cfffe4fb09f27c9f27c946118421184633ff87ff9faf3f5e5625e5e27884200be000b40f88ad10a22135a0035eff8c7982119,0x2084416c61194593eb5fc63511441304c01ce007bc0211b18b4c00198660beb67d8232d4aefe9ffd3ffffffffd324c9324f9324f93e4f93e4f93e4f908421197,0x671998319d6618d0340c741c06360c6b1d06b18d635fc7918c79c8c4310c6c1e4611858319c2b384621ac6108c03f0c21f8d23c8c03c8ffffff231e484fff39,0x14afe6084668bce59fcafeb5e463c885912f2cc8199c896018c631e463210641906108c03f0c8468d2d30c06e0c63a406342063a2c6360c6bfad63f8f8310c4b,0x3ff58c6b5ae0847d7f62c63fff3fcfde97a44cf88421080948002d01296a52d2b4424ad89109ab6800d7bfffffc791e739cfd595640738019f03f9fe639c8019,0x63f8d83f8d9f1b06c6307f1b18c60c6318c6b58fe2f8de17846108ca3d0c2168d2d68e2d7bd6ba406342063a2c6360c6b10fe3c8c4310c4b19c6160c67587f0,0x6719c6e197f41d3e51c2032ee639eca3ffe838fe83fff7df8c7fffc63fffffffc63ffffffffffffc63e7ffffffffffd9f60ce338c7f1fc7f1fc6c1b06c67e8c,0x6847e8840d081a3ff42108423ff42068421081a108f8c63a0fe3f8f631c374853701ff63f8c7f852901ffffa0e1bdc3631f374fd37ffc3ffdc07bdef7bfefee,0x270a0213842808101420230a8290a4280803d18c7f1fc63f8fff1fc63f8fbfffc7ffffff18d1f4211f40ffffffe8fa1c338ce340e481ffe81ffe81fd081e108,0x3e14022140101104e1404e70f4e801c270c8e801c07084e80306709c2e18c211806a1880709c25000210010900d491b80709c2e000210000000d401812028827,0x80864e400010800a5000108008425c04a92500420700080000a05009014280850140028405015052148501004a80a03d4200708900a0500605002844010500,0x143e210bff908421085ffb8421085ff8902423fff204810bff15fffb88421210840bff10bff10842108421084210842ffc59ffdc21084842119be6e210848]) (hintWords 512 56 [0x3451cd2693451a8a783118a89432fd08bf413118a813f9f1927b3c3218e7663318c275399c4dc223c9a4d8783c914745f2b93cd47f3499caa4c288d8c85828,0x874e85e30aa0b85b4da4d0c650da9ce459420f0c2a476a60768f410dce2a275a5d4061469fcf66f4f1f1ae9c6ba69ae994ba2cfa946b35c8c6069a49a4d348,0x3e94cfa442214ca2241e8f4483d1e9447a251e890a23d1e8f47a3d1e8f2aa7c1e0f0f87b109ec8434160a2ad55160a0502c190c8582c160a0502c160a0594e,0x401285e66179fc5e2f178bc5e2f178bc5e7e178bc5e2f178bc5e761599c5e7e0dd62ae22110c05e2f178bc5028178bc5e2f178bc5e2f178bc5e2f178bc8956,0x30174c05d42175085d30174ba5d2e974c05db0176b3650b85c2e173005d085d2e974ba5d2e9767f182ea16c963b1586c13eaf85d055eaed71095bad5650317,0x1946c6432190c90881b805d0811b7a11087fb4a10bf6e0bd09036d0b879036c0ba31165fb458ab76b0b86e831a40da90369b4586b5408c980c1672ed98ba5d,0x40a05022110886d42110886ce2140a41022110885211d48242cd64af5123974b9d76e4171918464321905c646130dc42e170bd8c6432ae0c8c232190c86543,0x49e04ac562b158ac28141585180bf85c5028bf5f45e2f17998cc924905cfe8717df03d7b465e90e6737de6f1771108822281421d0f76ba844428110886e481,0x2b15837884ca670e981426050984ca6132984c26130984c26130984ca6132984c26130984c2630c2f178bd322f4c0bd2e2817e15102817e105f831424d2982,0x4ea74509d4ea7d3a9f4ea753a9d4ea753e9f4ea753a9f4ee313a4f14253169a4d158ac284a250ac564ba71342f4a0bcfe1b17958ac1b2b22f15894d26b0b82,0x1e8f47a3d1e8f47a241e9447b7e1e8f47a3d1ee35209048273138748241209010a40429048241217d4824042214fe35349d4d2753e9d4d269349a4fa7d3428,0x140a05028140a05028140a05028140a05028140a0502814022290f716951ea5f14954a9492e3d1ee0c7a25])) n43_cfg n43_l7 n43_len7 rfl (by decide +kernel)
def n43_d8_2 := [[ES,GY,II,JK,KZ,ME,MF],[ES,GY,II,JK,KZ,LL,ME],[Q,GY,II,JK,KZ,ME,MZ],[DG,ES,GY,II,JK,KZ,ME],[EQ,GY,II,JK,KZ,ME,MZ],[EQ,ES,FS,GY,II,JK,KZ,ME],[CE,EQ,ES,GY,II,JK,KZ,ME],[EQ,ES,GY,II,JK,KZ,ME,ND],[D,EQ,ES,GY,II,JK,KZ,ME],[I,EQ,ES,GY,II,JK,KZ,ME],[DR,GY,II,JK,KZ,ME,MZ],[ES,FI,GY,II,JK,KZ,ME,MZ],[BY,ES,GY,II,JK,KZ,ME,MZ],[ES,FS,GY,II,JK,KZ,ME,MZ],[CE,ES,GY,II,JK,KZ,ME,MZ],[ES,GI,GY,II,JK,KZ,ME,MZ],[CM,ES,GY,II,JK,KZ,ME,MZ],[ES,GU,GY,II,JK,KZ,ME,MZ],[ES,GU,GY,II,JK,KZ,ME],[CN,ES,GY,II,JK,KZ,ME,MZ],[ES,GY,ID,II,JK,KZ,ME,MZ],[ES,GY,IH,II,JK,KZ,ME,MZ],[ES,GY,II,JG,JK,KZ,ME,MZ],[ES,GY,II,JK,KQ,ME,MZ],[AE,ES,GY,II,JK,ME,MZ],[ES,GY,II,JK,KV,ME,MZ],[ES,GY,II,JK,KV,ME],[AF,ES,GY,II,JK,ME,MZ],[AF,ES,GY,II,JK,ME],[ES,GS,GY,II,JK,KZ,ME],[ES,GY,II,JL,KZ,ME],[ES,GY,II,JI,KZ,ME],[ES,GY,II,JK,LA,ME],[ES,GY,II,JK,KU,ME],[B,DR,GY,II,JK,KZ,ME],[B,ES,FS,GY,II,JK,KZ,ME],[B,CE,ES,GY,II,JK,KZ,ME],[B,ES,GI,GY,II,JK,KZ,ME],[B,CM,ES,GY,II,JK,KZ,ME],[B,ES,GY,II,JG,JK,KZ,ME],[DR,ES,GY,HU,II,JK,KZ,ME],[DR,EG,ES,GY,II,JK,KZ,ME],[EG,ES,GY,II,JK,KZ,ME],[DR,ES,FI,GY,II,JK,KZ,ME],[BY,DR,ES,GY,II,JK,KZ,ME],[DR,ES,FS,GY,II,JK,KZ,ME],[CE,DR,ES,GY,II,JK,KZ,ME],[DR,ES,GY,II,JK,KZ,ME,ND],[D,DR,ES,GY,II,JK,KZ,ME],[DR,ES,GY,ID,II,JK,KZ,ME],[F,DR,ES,GY,II,JK,KZ,ME],[I,DR,ES,GY,II,JK,KZ,ME],[DR,ES,GY,II,JK,KQ,ME],[AE,DR,ES,GY,II,JK,ME],[ES,GY,HW,II,JK,KZ,ME],[ES,GY,II,JK,LQ,ME],[DB,ES,GY,II,JK,ME],[ES,GY,II,JK,KZ,ME,NA],[DC,ES,GY,II,JK,KZ,ME],[ES,FI,FS,II,JK,KZ,ME],[ES,FI,GI,II,JK,KZ,ME],[ES,FI,GY,II,JG,JK,KZ,ME],[ES,FI,GY,II,JK,KZ,ME,NG],[I,ES,FI,GY,II,JK,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l8_2 : LevelN true n43_T 8 n43_d8_2 :=
  levelStep_fast (nl := 377) (nx := n43_x7) (hintZip n43_h 5249 (hintWords 32 102 [0xe1384e760ce13868319c21f0d8340c49384e12a527087494a13a1b123f1ce1387c739c21f1e084406c60f494e841384e1604270858140501185014852140501,0x340100a1104a0079097012a4e81f085c0703e1885c07001e0000a074090682e605c1604419398171c250b801f20280a8290a42808027387a741ce13864729ce8,0x1084fd09627e80850e085df4210847d8cffd29fa1017042140442120280a441124280a028407ae400280b80e100e14064e2801d085c060281605c00294006821,0x384e13846938433084619c0398e011a4590106ea3e029a8061980a18ad1184d2998c330823088732181421010c908421010f9080850c085c8421090852908529,0x352460084e00840000003500604821f3b827104080a001185414882248401007e00024007380079800378d0360dfb58d700c07180601806019a669804e1004,0x2480084f2084013e4490842106421084212e4a13e4a2c84ab0846916431086a188c213e4230c4210e709ce109c070042700c2118c211806a1a4214802100109,0x3f0842100401187814852100401084005100407c031e400000005818bfad600000018c010800000084f812000080111840500bf800c22ffffb3ec21144f9004,0x2408084084970842109084210240900401064e11a4490c42188409200213c021004010040108421084f908427820086010042a087e908521004812048120421,0x24806a48c0109c01080000006a00c0900ac7104e20844040401004611004100401004215042af84210842a0a82b0a8290ac3c0f021084300043e504200a429,0x22617c46fffffca52288be7098e1114467043ffc3e8423ff1fd831652910844813e210be210a5f0884209ce139c21380e0084e0184231842300d434842900420,0x4ffc442688a26c440683e26e7f9fa449c80001005f17c4210be2c9c2d38445135c10e608467e3ce6ecc8c594a641c884210484d0b4211445fc1e27fc4d13622,0x63a0e8318e835d46358c6b6ada3fe07f30fe330c63cffff18ce131c23a0cc30847f80c6840c631fc691b063b8c8327ee3ffee390c2218822fe85a008a207e0f,0x7f4a7e1080002008e77fe2088231f47f18e8300c6358d6b1aff118063f8f23c8c79f8c0318f3fcff3f18ce159c23a0d63084701a0631fc691e461188242747d,0xe751d5f89cff01c1909c39cfc0001c19767f9f9f27cc108cfc79cdd991fd29c842110824278ee01dc701cff3b94757e2d3b40601b2109ffff9dc7cc10880d8c,0x446fc9f11046208861198411186213e741cff3a0e7b9cf7134edc9c26384e108c62144f938427421081b32312522084e2390e44084210841104e7f1dc03b8e0,0x129104211083f41cfffdce7fdd08f89a7689a2689a26e4e639cd9320dfc9b3f37da66fccec9cc73b8c5ca0c8414d4cb0cccd0c5688c2694c7398443904411044,0x211c06818c621fda368ff918c4318c5f1084390c22188273fce801e2701cf739fe239c4709ce10642118c42000070090210842f9f27084e84211f1e73766462,0xa9025304fde97fd2d4b5210a7e94a529427e3fa461081a06e529f80004812912529924224a4231e87a18ca328c6f5bd7f1adab28da318d3f18ce169c2328da3,0xe13c03bf87fb08c3b0a641fa43b0ec231f86e18dc300c7f1b8670ace11ac6108d8318c701a0610ac6bf8fe918063f8ff918c0318d8eb8fe30883fba53a4e809,0xe3420684a5084210147fe809ce1f9fe73a0ff19c270d0633843f1fc7f1cd2709c254a4e10c129fc3e980fe91c4e709c3f39ce10fcf0ffe03ffc704a607704e1,0x224044208c220a4411242208827387e3384e1f8c6108fe9384e1fa5210a47f48f07384e1f9ce109c7ff8fe94fce809c2709d01187e14fc28487e1f864741ce8,0xf0149121205715c4210850140e70f4e839ce109cf719c270dc63084681a06249c270892908529124431247139c270fce7084e842103be4624a447104e1384e2,0x323125223882709c271046110522089211044191d0739c2139c6840c49489084202210901ea0e7916e73b8a8414473944811445115c73b8a841697bd0a211447,0xe7d0ae2d78e7f76f7ee842d08e7f0ae2b884210a4294bc73f51f45d1a1091f47d0810907386e3384e1b8c6108c49384e1125210a46248fe7384e1f9ce109c77,0xed8360dfb58df9cc739a0691be661a0d3360677ce639dc62c106448a6a7d86632862b446134a639cd221c902408c2308d913f021984230c233082230d739fc2,0x3f091cec8320c6318c8320c9324cefce7941873d595643e73c210842ac643e73fe12942ac6561ffc2e73b2ecbb18c632f267eecbb2ecffce7941873fd92643ed,0x3a839e5061cfe62110f1cfad211afb19af1cfe82110eb19dd7ffa41cec421084310c4310c4310cffce7941873d194643e73c2108428c643e73fe129428c6521f,0x61703e10040101ce138027384e309c614852138401fb8e1eb8e7915873b8b461667394a529665995c73b8b18968c650b3995c73b0b264a056318c2ce659322c,0x8c213e421064a5084efc84a2c84a8c846916431086a1887213e421cc4210e0084e01842300d4300420021201a92300420000001a803024103b021701c100401,0x6108e0340c84f8d2360c8311063a0063efc63a2c63a8c6bfad63f8c0300e8b19c64f8c675906318c6c21064f906409210213e821064f9124210642109f2109f,0xeafa8e7f9e27f8007003ee39ce42049f21c90220832309f2248420084211c4f908421c8e0109e7109ff909f5108d24486210df2108418c64193ff1e46367d9f,0x6327c8360c6c70f832088cf8c6e00c7e70c7458c7518d7718feb58fe300c0339c24093ff064e073bff21208443e37318c70fe94fc212084439dc039fce383ff,0x2420401004010040168801088c108621084210842100401506e1485210840108421084210842100401004010041f08422004400842318c2118c701a06108fe9,0x6699a60902401044110446912411882219c1398e1618a04190029a8061980a18ad1184d29842330873088c3042108481204210842008020080200802008421,0x12000420703e8423e0fa95f0012981044108411048428b42fbde26884d30a26298221023f088c010be0087e000420021000042d0352d4b52d700c17180601806,0x28608ae0ffc22300630000007d20000020004200000003ef780ad00222035a0034400042000000ffc00ba800100009040010801100050b7e10080dfc3ffffc09,0x630042000000b83e04800008041100140afe10080bffff7ffc0a503ff00420703e8423e0003e94fd4a19064ffc4110484a5fb7a2eecab2eb6ad6d37fe6,0x21004010040100421087e10842808021704010a821fa4214840108401084210843f0842108020080230802008020084005000007c7918000000005818bfad60,0x12008400420094a940f83e310c4297c221083f1145a12def5b56b695a11081ff844d0345f68c610fc200802109024210200802008c200b4c009821085c008500,0x290a82a08421700214282100521485410042108581084300fc29087e908421084220882f08c290b4220b421085c008508087e150401f840108421f843f8254a,0xa07c09040f009c30081c176c3b0a8290a43b08030804a1701c128281f83e1700a198261283e170221700e70843f0a82a0855f084210842a0a82a0ac2b,0x121487e1005c80fc2807c2807c2807c2807c280602801ce17200a0280802400000080811f0a0080a0280210007c217000a500100860003a0e4812a4c01f085c0,0x42b90421104211324c910441324c9044111841104481050208441104415c8211042208441088221090200210002102549f802100140f8120f9d0138501f8541,0x3ddef8a8416c5b14a8416c5b17df8f8a84163d8f4b6b1510441084211044116415104410842208bf39742108108421084210842108e438a04109041090410984,0x2232a525104e13858108421287811878148521e0781753ee996659966577e2ea7e342ce65743f0a43f02ce6594230fe8ba91745d14a529745d1745d17a82a3e5,0xa0881c038040640401398039c3d3a0e709c32394e7384273b06709c3418c211947a1892709c254a4e1095292a4a32a46771ce1387e789ce73842789cbad1471,0x843188433800038005280052800296c5000a50594a28220038000000050220b00a083800d681f52a05b58b100205280a0ea1c0402457028a6018a700a5100f6,0x3ffffdff5fdeb7adeb5b56d5b56dfadbf5b7ff37fe6ffcdff9bf15fda230bed37cdf37fe6ffcdf5fcccfbcdffb446f9ab5f98df27c9f27c9f593ef27da4fac86,0x3ffffffffffffffdbf6fdbf6fdbf6fe3ff9be6ffcdff9bed1185f69bff398fff9bff37fe6f9be6ffda231cdfffcc6f93e4f93e4f93e4fb49ff90c4218c421bff,0x3cf7bdef7bde97888f23fef0f03ffbfff7bde5d68bff89a26ffeb5c571347eb3016b000630381fffbdf02d4a5b97f2fcd1ffcab3000b5ffe22089fffd97fffff,0x3fad6be5ffda2137e6fc631f98a651fe18fd4730482111ffd3f4f795e5ffdef7bfef8bded795ed8be267fde6ffdeffbfef7bff17bce131c2f2bcca085ff53dfd,0x7fff7bffffafff5ffeb5fd410aa8afffbefa96a52fff5afffe07817bca5]) (hintWords 512 56 [0x392b05f9bcd6654345cc65f2c93caaa728a9c998cc6223198cc66350c78c6a4c929322a6529c7207514a905058388a71f8e180a060225088946a250a844c26,0x140bc50a1130bdbba9d469c45a61167f3b9bcad2241a5d20bcfea93468f4463d086f3594d018cc7478fa8d4b9f54a8cd19e319745f9dcce4f382231a88bb46,0xd604444221109b4ba412948a224226a08844566587a301e8f47a3d1808843ab1e0f044221e69f4222110f078221148b562c31e9b5432a4ab560283198cc628,0x17ebcfe45d019ce46fd806f5da3532996448392c94a45da1606072148a36629d90a31c28140a06022146c760281408851afd70a050111808b5a28141148a45,0xc8acf24b45299381bfdf2ccba5dde6e166b332190ba5d178bf7ab3de0bf76b3dd6e506835a6e0c864599912664dbed9bc72228a059ad331989048da9c8e5b1,0x361b0d86c366e326a75424eb26c926042281112044481e2f104dc2dfee47a3d290944851db8f787c1df08443b6e1acd6c4f59ad051c214190c871141905fc1,0x49877961d0e8743a1d55075541d0e8743a11e50750794552af055b0ec943bc95429d51c853a4f8e6c36719269349a4d4e9354294d893361b0d8a73629cd86c,0x60f3b8ec162a04cbd4e9a4fa43449a0d0693160b0582c1624c5893ae0b24c2c1674556aa55f415483e7f3906aa55aad541d0eaa9541d0e9fd06aa55a4f9bcc,0xed767b0932173c8493210bc5e341a0d05e2f1a49d26931624fae93210d068344175ba5d5])) n43_cfg n43_l7 n43_len7 rfl (by decide +kernel)
def n43_d8_3 := [[AZ,ES,FI,GY,II,JK,KZ,ME],[ES,FI,GY,II,JK,KQ,ME],[AE,ES,FI,GY,II,JK,ME],[ES,GY,II,IZ,JK,KZ,ME],[H,ES,GY,II,JK,KZ,ME],[ES,GY,II,JD,JG,JK,KZ,ME],[I,ES,GY,II,JD,JK,KZ,ME],[BL,ES,GY,II,JG,JK,KZ,ME],[I,BL,ES,GY,II,JK,KZ,ME],[BL,ES,GY,II,JK,KQ,ME],[ES,FC,GY,II,JK,KZ,ME],[FC,GY,II,JK,KZ,ME],[EJ,GY,II,JK,KZ,ME],[ES,GY,II,JV,KZ,ME],[ES,GY,HG,II,KZ,ME],[ES,GY,II,JK,KZ,ME,MQ],[ES,GY,HK,II,JK,KZ,ME],[BY,ES,FS,II,JK,KZ,ME],[BY,ES,GI,II,JK,KZ,ME],[BY,ES,GY,II,JG,JK,KZ,ME],[BY,ES,GY,II,JK,KZ,ME,NG],[I,BY,ES,GY,II,JK,KZ,ME],[AZ,BY,ES,GY,II,JK,KZ,ME],[ES,GY,HY,II,JK,KZ,ME],[ES,GY,II,JK,LT,ME],[CW,ES,GY,II,JK,ME],[ES,GY,II,JK,KZ,ME,NB],[CX,ES,GY,II,JK,KZ,ME],[ES,FS,GI,GY,II,JK,KZ,ME],[D,ES,FS,GY,II,JK,KZ,ME],[ES,FS,GY,II,KP,KZ,ME],[ES,FS,GY,II,JK,KZ,ME,NF],[BS,ES,FS,GY,II,JK,KZ,ME],[ES,FS,GY,II,KZ,ME,NG],[ES,FS,GY,II,JK,KQ,ME],[AE,ES,FS,GY,II,JK,ME],[DP,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KK,KZ,ME],[K,ES,GY,II,JK,KZ,ME],[ES,EX,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MJ],[ES,GY,II,JK,JW,KZ,ME],[AR,ES,GI,GY,II,JK,KZ,ME],[D,AR,ES,GY,II,JK,KZ,ME],[AR,BN,ES,GY,II,KZ,ME],[I,AR,ES,GY,II,KZ,ME],[AR,ES,GY,II,JK,KQ,ME],[ES,FE,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MR],[ES,GY,HC,II,JK,KZ,ME],[ES,GY,II,JK,KZ,LU,ME],[N,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MS],[ES,GY,HA,II,JK,KZ,ME],[ES,GI,GY,IB,II,JK,KZ,ME],[ES,GY,IB,II,JK,KZ,ME],[BW,ES,GI,GY,II,JK,KZ,ME],[D,ES,GI,GY,II,JK,KZ,ME],[D,ES,GI,II,JK,KZ,ME],[ES,GI,GY,II,JC,JK,KZ,ME],[ES,GI,GY,II,JK,KL,KZ,ME],[CH,ES,GI,GY,II,JK,KZ,ME],[ES,GI,II,JK,KZ,ME,ND],[ES,GI,GY,II,JK,KP,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l8_3 : LevelN true n43_T 8 n43_d8_3 :=
  levelStep_fast (nl := 377) (nx := n43_x7) (hintZip n43_h 6043 (hintWords 32 102 [0xa584210294b029610840a581605297fffbdefffdef7bde003c6f701eff79ef7bdef7bfeffbdff7b2effbcafd3def6bdedf99ef8c5e6299ec7be2f794cf23c44,0x11ffff5f4175ad6be52fffff94a5294a5294a5294a5294b18c63f894a52c6318fe25294a5895c5394e529645294a5f94a529685297e5294a52cca584210294a5,0x1a0037fffffe5f97e5f97f1fc7fffc7f1fffe5ffff8fbbe729fff2ffff2ffff2ffe5fffff87e1f87e1f2ffff2fe11820b2fa3ff294a5d6b5a2ffe5d6b5af97bf,0x4a40052802100a0435002b68963589734406892d0352d4b52d134ed134ad701b10340d0340d034ad3b6cd737ed6b7ed025200244012549135891258d6a52d,0x270b40d4b46d4b62009c2d0340d1b40d6b5ad084210044118441685216840139c3229c070f50701c3419c2c19c2569c2269c2e69c3669c2c09c2209c2e0000e,0x167685ab5b5ab0352b4ac005ac0b02c0b02d6b58d60581605ad6b12d7f5b44b5b96d5d96d12d6d5ad6d035605ad605fd6912eeb5b17f380213806108c03f8c40,0x1605ad7f59044fac0b1ac0bf2d6b5adcb58966fad625996bfad8bbad2902d6b584295f96a5d56b5d16b5afeb5fd6b5fd21585694ae605affa5ad6bfb5675844b,0xa582669fa6694a52b5afeb5fd6b4ad210ad4bf2d6b5ad6bfac2b4852b9956bfe96b5adab5b4cb8988b4904659d61fad67307ff5ad2bfacabd2d6b5b56d59a26,0x5010842fce7f4a7e59cca94a529996692a4a92c529896732c631896259a4a54a529dcd33da769da7e94cd29da769724e93a669296699cca9a4e69fce699cd25,0x10842337cdc4210ac2108e238a0210ba810842920421098210ae210842108561084214042130421404214042120421204215c4215c4217c42108561084214042,0x24c8b3e82a305bfeff2a1051144512045114458e2382a1058def82e042b14501405f40b0815c5717c42b08501410842208bf39742108108421084210842cf338,0xa5b16c58e2382eb45ad58cad4b6b16ecbb0acb958c630b6b16ecbb3fa2ea4567d9f2e985b16c5294a5b16c58e2382eb458b1982dac59324c2b3456318c2dac5,0x2108401e0461e052148781007fa2eb05b16c5294a5fd3f42eb452dac58e2382eb452dac5a6234fc3f02eb452dac5a43f0c4230ee8bac1595654ba616c5b14a5,0x207387a7400e138647280e0384383940c19c270d063084601e86201c270940038425000a900ca91e0f101c2709dc03c401384e0000001e00302405104e138581,0xa5000a500052d8a0014a0b29452940502008014145300c5380528807b140e002200000000140c02c0288070440e0020e0035a07d4a816d62880c809cc06000,0x16f5bd6b6adab6adbf5b7eb6ffedffdb8fb7ff6fe2b689a26b7ffffffffffeb7fdeb6fd6bfb5bffb7edfb7edfb7ebfb6acfbdbffb7ff6ffedffdae01400c38a0,0x30007fe007fe0037ed037edfb7edfc400681bffb7ff6b44d135a0ffc00ffc1ffffedfffff6b7ff680ed381a0681bffb7ff6ffedffdbffb7ff6fffffe3effafef,0x1ef4bd817befc784007800f7bc00003e00140d8804d0016b8ac0d07d6d58160ffc10103ff00c6000000a2c00aa80b72c05037e00156df816bfb000fdc00f8000,0x426fdbf0441f6c042f95aa3fc3ffa8ed0bffa7e9ef2bc1ffbdef781ef6bdb1781affbdbffbdff7fdff7bc4f7c3effbde70b4e1795ed5042f53fcffbdef63def,0x1efbddef03c0f03def6bdedfb5ef881ed83c4f2b5ec7bfef795afffc0f783ff5ffebfafebfffea0854aff9545fd5557d7ffad7f0ff9fe7c2f7941ffeb5f0000d,0x422084226499220882649920882230822089520be4108822088211057208441088211044213e40000f7bc007bde07bfeffbc0f1bc0f03fef7bd8f7bdef03d8c,0x108a7b5fd6908d535fd7bf8f5108a53ffa6bf8d23e8f2108423e8a23e8d2308fa10847d0ce72e84210210842108421084211c871388212082120821308215c82,0x3e209c270b0210843c0f0230f0290a43c0f03fa7dd32ccb32ccaefc5d4ffe859ccae87e1487e059ccb28461f715d22d0bf294a52c4b12c0b02f51447e9fa7e9f,0xa0a8dc038d8060c4010d8039c3d3a0e709c32394e7384273b06709c3418ce10d07f1fc6249c270952908529fa683fa46e39c270d4e73843f3d3ffa0fff1fd29,0x637006ea0dc370c0350c031800e7006a50c1f18dc0000001a803f83e0ffc031800e703e357d43ffffff801f738651f50e020722b818a386c19dc370ca310043,0x1c631cc6a98c73188621bf8ffdad318663194669be6a1b06a2cc6ab0c6699a6319c031be7319c031bde31806699a63198631cc6a98ce31884218c4218c4219c0,0x1ac637ecfb3ecfffff5d57f6ad6d6b3ed6b3ed18c636b466318d83186669be3318e131be031bfe31866699a6318843108619a9431bb831a8b31aa3319a6698c6,0x610ae655affa5ad6bb2d6b12d6bfaee45917f58441ec7f18fd7fad5755fd7f5b56d5b56dad1716c5bf6c5b8ac6adaaeadfb5adfb7edfb63f6f68dafd656b5a5,0x16912dada2e2ba2d6baad6b5afe65af1f59a865896bfad6232c8bb91adeae2b5d17418d745aeab5ad635ad6d1b62b5af0bf997f5996b5c56bfad67098e15d166,0x75f8c7fa7ff4fffffffebf1b8631b87fa0fb41fc7f1b18cfb0751b2e31b2ecbb2ecbb2ecbb06cb8ff15fc6d5b56b5ad605ac0b4ae605afda5ad6b5ad6b52d7f,0x23f8b86719c6e1c8b4a507fa52851d2832d2639d0a3fffff18ff4a5294a507fffc7f8c7f88c7f41c29fa4075a0eb518eb5efc63fd2351d475f8c7fa77f48d475,0x3e3ffffffe31f40e5f47e43a529d1ffbf1f7bdef718efc7dea3bffffa81f7bdef6941d07f18ff41d3e388c7fa5294a5283fc7e388c78a5294a5283ffff1fe231,0xe210902109021098210982108421084210982109821084210fe3e8c7f18fff1ffbf1e063fe07ffff1ffe3f8ffdc338ce370f181ffff1ffff1fffff8c7ff8ffd,0xcb8040630576018a532ecbb2e003108423086738c42108108421084210842cf33842108cb199c30421084210982120421084c10842108421084c10842608e2,0x2e01c3101c2c09c2209c2e0000e0318028100400a06014c5000a501803a98aa800e7000e700402b84e282aa555c00440000000700e0881c00281504411032e0,0x82110e0084e060c2708c0350c01080114806a48e2009c20000001d540c0c090442108401e04615052148781004e70c8a701c3d41c070d4670b0670940708807,0x11f4339cfa108408421084210842164992208826499208822084721c4c20848208482084c2084c20842208422088c2088c20882208822098410882208822108c,0x147504275306709c351b0613846a1a86249c270952908529fa5435246e51c270fd4a3843f52bff50d4a1fd29f882709c2c084210a83c08c2a0a4290f03c0a108,0xc038eaad58aa800e7000e700402b84e283ea57c1f001c000000703e0381c00281f07c1f032e0032e01018c15d80ffd5557eecbb2e0030e70f4e851c270c8e5,0x1ad31946518c66994651946fa8c663cc6699a63188431086700c6fa8c601946019a6698c6718c731be6330c621886700007018c01408020050300e5558a0014a,0x3ed2b5ad2b6956fdbf6c6affe3ff6b5463186631884f80c6384c601bc6019a6698c621886f9bea31bb831bff3198f319a6698c621886618c731be631cc65294a,0x18afa95d52951fc55f547f157d57fdd5fafd5d8fe31ffdbf6fdbf6fdbf6fdbf6b5ad6fd9f67d9ffb7ff6b7ff6be3ffbfeffbfec63db1fc5ed7dff77ffedfb7ed,0x1ca3a8eafa8aafabea2abff517f354fe5553ff87feaffe0aea94afa95ffa95dfa95ffa95ffabffffd5ffa94cbaaecbb2fffb1ca52aaa5294afabeaa57ff57d4c,0x42108421084215c421084210a221084210bff52beafa94afabea52bf152bf1fc551fabeafab1152a3157e3ffabff8c63157fea57ffffabff57d5fffffffffff,0x200f0230f0290a43c08028421184339cba10840842108421084216799c2108466ecce2e21084211c471384212042120421304215c4210842108421544213042,0x307387a7400e138647280e0384383d00c19c270d063384341807f1880709c25000210022900fe91d40709c2e044013840000003c7c18181208882709c2c08421,0x6370c0350c031800e7006a50dce19468020650506c19c6e19462008650380388c0000003500780441f8b0071d46e00063001ce00d4a1fe31f880c1886c06000,0xe02bca0381a8b802017427140e023c80454ad38008800501c1103800f000e00140c0220d200e42002031c243000f210e0214afa228d2000fb80e18f0e70074,0xe10802808c280a4290a02009ce1914e0387a8380e1a0ce160ce1280e1100e1700e1f00e1604e1104e14201d72000401c072007020127140e02baa030145314e,0x2e03801384000000350060480a209c270b021084200f0230a8290a43c080274002709c1e184e1180681f8013840042403d247e004e10000000f0018120d2021,0x10038220700107001e841c0a29502ce6510190139809001039c3d3a00709c323940701c213940c19c270b863084601a86201c2709400084002a4035246e01c27,0x42388a27cc631846211c6238050024e2800a501c05794001660700be2826a514a50141d43807015c0a2980629c02944014ca0700110001e001c00281404c05,0x32441104c932411044610e4113e410882710482084415c821104220844108822109f239c021c802389f2288d244842709f210c43648e2209f25c9f2088c21084,0x8a27cc6718846188021c802389ff909f5108d24486210c2210c642108fa2fce5d0842042108421084210842390e271042410424104261042b90421104211324,0x2ce3988621800700c70980601866019a669a20300c030cdf334cd318843188434406700c6f00c601806699a62188673884093e471204713e461204490840108e,0xad6b44d339a66b5a4890846a44d380213806108c0350c010b40d4b46d4b4ee000c030cca334cd304812009c20c8a234892188431ce1380c70186619bed334e6,0x14a00006345aa6a94af80c0318dffa94a529545294c799ca33d5f7fd5f2288a65d4e701a7681ae6c5aa681ad73546335a96fdad337ed334df699cd9b5cd5b7ed,0xc0a1b80900421084210803c08c2a0a4290803c0a94002863f98dffa94a5294e5194e59beb5a86357fea0294002940319b1534c00198a513ea2294052800,0xc0fa8cd6ffea5294a57d4a12cc25a9ca32def5d9ea5896a7a53f2288a48927384e0084e0380213806108c6108c0350d27087e900420039201a923f9dc03b800,0xa5014a0014a035aa8a9aa6a9298e140]) (hintWords 1024 51 [0x241482409025090240902409824091b965983208240903909026090240902409024090247782409024771d9759d3741c877421209dc7608320cc60a0650b1db,0xc77847b0847b0a02f0d0260c43f784c60c8280c42c0bc2f0bc26781df0c8280881d0748276882750240902409026099d109826209c909824090240902409024,0x8829c262a0a56f0586645829ca82a0a72216052c6c160881b06c29ca71b06c1b06c1b0281b06c1b06c1b1840981705dbb65c17099e57902678de20994a52826,0x1ed7b0ab2ac1d2a81d0747f221eb7a88819d9a2acab61467588675301d0741d19de90741d0741d0741d7a01d0741d0741d098a829ca829c8879c6c1b1e622088,0x2f7b42f2202f0bc2f538340bc2f0bc340bde50bde30bc2f0bc2f7c82f0bc2f0bdf10bc2f214c57c0c57b1e7314c51adef05c2f2202f58d4d0b1ee0b1e478826,0x165135504b04d43ce32308c0888c7e0220888c230c5304cc33022330cc088cc7dccc7d8ca328ca0e4ca098ca328260c0ca0c0267d5b3388281ac177d1f3324c8,0xc10a2001b428175ff0bdfe0bdfd7f03933c5d224897ec89224891b06c05c17224311745d1745d224cd1745d1745d7e4220982606dfa0bdf87e5e6135c613417,0x2609875148250942280c5208a01084211f0210842108421085c880821084216f829085670847c0a4297d4d08042830428315fa314c579cc50a0c571cc105c17,0x2f818170bc28151860bc2f08817814220bc2f10a040bc521b4531b425094260942509425098267242609053144511b42409425095bf1d4520942514c751b475,0x8d2348d2341726c9b26098260980bc2f26c2f260982609826c982602f2609881c9826098260982602f0bc9b0bc2f2608e2348d8182f204170bc1705e0505c2f,0x810f187240212403c2403c2403c2403c240210848108421084210842124021810908208d234282348d3202f0bc280bc422348d0bc2f0bc2f0bc2f0bc172348d,0x1e8381d729cb0a01d078678346f8301b82e0a374e406de9824a94b82b0ac310c4310781e0782520608084810847c20481084210842108421084212403c20490,0x8441d076101bc1d83c2f7adcd10a0d8241b315ea73028])) n43_cfg n43_l7 n43_len7 rfl (by decide +kernel)
def n43_d8_4 := [[BN,ES,GI,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KZ,ME,NF],[ES,GI,GY,II,JK,KZ,ME,NG],[I,ES,GI,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KQ,ME],[AE,ES,GI,GY,II,JK,ME],[DS,ES,GY,II,JK,KZ,ME],[ES,GY,II,JG,JK,KZ,ME,ND],[AZ,ES,GY,II,JK,KZ,ME,ND],[ES,GY,II,JK,KW,ME],[AG,ES,GY,II,JK,ME],[D,ES,EU,GY,II,JK,KZ,ME],[ES,EU,GY,II,JK,KZ,ME],[D,ER,ES,GY,II,JK,KZ,ME],[D,ES,GY,II,IJ,JK,KZ,ME],[D,ES,GY,II,JK,JM,KZ,ME],[D,ES,GY,II,JH,JK,KZ,ME],[D,ES,GY,II,JK,LB,ME],[ES,GY,II,JK,LB,ME],[D,ES,GY,II,JK,KT,ME],[ES,GY,II,JK,KT,ME],[D,CM,ES,II,JK,KZ,ME],[D,ES,GY,II,JK,KP,KZ,ME],[D,BN,ES,GY,II,JK,KZ,ME],[D,BS,ES,GY,II,JK,KZ,ME],[D,ES,GY,II,JG,JK,KZ,ME],[D,AZ,ES,GY,II,JK,KZ,ME],[D,ES,GY,II,JK,KQ,ME],[D,AE,ES,GY,II,JK,ME],[ES,FH,GY,II,JK,KZ,ME],[ES,GY,II,JX,KZ,ME],[ES,FW,GY,II,KZ,ME],[CM,ES,GY,II,JK,KZ,ME,NG],[I,CM,ES,GY,II,JK,KZ,ME],[ES,GY,II,IR,JK,KZ,ME],[GY,II,IR,JK,KZ,ME],[BJ,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,NE],[BU,ES,GY,II,JK,KZ,ME],[ES,GY,ID,II,JK,KQ,ME],[AE,ES,GY,ID,II,JK,ME],[ES,GF,GY,II,JK,KZ,ME],[ES,GF,II,JK,KZ,ME],[CJ,ES,II,JK,KZ,ME],[ES,GY,II,JK,KN,KZ,ME],[L,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KP,KQ,ME],[ES,EY,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MK],[ES,GY,II,JK,JQ,KZ,ME],[AV,ES,GY,II,JK,KQ,ME],[ES,FM,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MN],[ES,GY,II,IL,JK,KZ,ME],[BN,ES,GY,II,JK,KQ,ME],[F,ES,GY,JK,KZ,LY,ME],[ES,GY,II,JK,KQ,LY,ME],[ES,GY,II,JK,KZ,LW,ME],[O,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MG],[ES,GY,II,JK,KZ,LH,ME],[X,ES,GY,II,JK,KQ,ME],[ES,GY,II,JK,KZ,ME,MO],[ES,GY,II,IK,JK,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l8_4 : LevelN true n43_T 8 n43_d8_4 :=
  levelStep_fast (nl := 377) (nx := n43_x7) (hintZip n43_h 5756 (hintWords 32 102 [0x213ffff3b8ee2eb455ffeb2ad65087e439041107f15354df8c7f6b7ffffcbad156f7adeb5bc631244901ce007bc06b54af9a20c0226719e28afff788cb247e4,0x3ca5014e5014afa94000140545aa680c0328213abffffd4a5294a5286c781ee181e94bc21f9144507816b7c7700ee380e789fea3abe0001a06b9d8380c0f9cce,0xe703807f9c00739ce07d4affe31fe000fb81077dd0029405280a084eafffea5294a52eaa029cb07d6b5042a0f02a5380a5794a0000d3a9a6000df528875114a,0xe0380e001c003808038080380e039c07015f5000a501c03c4e0039ce7022a57dc0380f1001c070000503180441f8b9c0281c0700a0a2be0fa9c02ba609b8a0,0x421044910449604428844239c205280039c1f52bee01c07c000a07fe0f83ff7381f57c1f5381f7381f77c0738007383ea57ffffffe007d009390e701ce0280a,0x2e31b07c1872142021c22e10dd08421210a5224892248b210e10842337cdc494882709c211044110822b8522089211442210581384e1105011090110ae110981,0x6e1806378de308c23fbc6f18063182e31b07cf8c6318c030042300c0300c0100c231f86018dc300c6358d630847f18c6300c03085635fc7f48c6018c6018003,0x11d47511469114625e39fa88a228d23488a22842108eb8e7915c73b8b4a1667394a529665995c73b8b18969f8d0b3995c73c0b081690fc0b3996508c063f0c03,0x892088427c8739021090840902401004190046900431086204c631824f808440084010040100421184210e431c86f1cfef1cfa8ea3af1cfe8e238d463a41cfe,0x86110880043f0002100108000210004902449100812008020080200802082721c2c20808208082080c2081720802208022088c2089f204e4384802088220889,0x1ad6b4cd318cd20084201b3035bf035ab681a56b5a7698ed335a0681a10848421026304812008020c9c2348921884318c12400427c0420080200802108721887,0x6619d6660c605ac601806018c630846018061098c3681a300c63300c630c8020f831fc031f4031d06319de638ccf181e01806018000085a0681a3681a1098c0,0xcd304812708020c9c234892188431ce197ce0f8ce6e8ce6d34e6fb4e6f1cdf21cc821cc318423084601806630da968c03198c3300c3e0c9c20c7400c7f00c67,0xe797bc73fbe847fc73eb4846bbaeebc73fbe847f1dc775fc69073f9084211d4751f4691847ce0084e018423f8c030042d4b40d1b52d3e00709cc0300c3300cd,0x2070042700c211807f18021681a968da969e20384e60180619806699a6090240138419384691243108639c3df9c1419cdf19cc569cd369cce39a0439be439ba8,0x1c303943701200838139c27004e008c230fc0101c210843f71c1d71cf22b8e7716942cce7294a52ccb32b8e7716312d3f1a16732b8e7816102d21f816732ca11,0x2294e120303e9335a9224894cd494f7494fd203acc2580e932def5bd6b7a9294a5270042700c211806a18021001c900d49184210803c08c2a0a42909dc000000,0xb02d6900009027e000c6368da3f8c6d68c211807e1b5a9198603106920c7328c7dd0c6b7bd6f5adf11a469189633bcdf78ceb3252008400f240d68c6368da9,0x6108c6300c030846d4b46018c660187c1938418dc018fc018d631afe31816b1806018060044000b42d000006b40000060f8c21300062012400260003c000169,0x381004e70ffe7050670fc67094070cc070b8e0804e1f84e118fe30046118c0318f8318c030042d00da600cc400c831b8031f80318def1bc60780601807f18c63,0xe70fc670fc670fc070fc070b8e0904e1404e1c7ce03fc1f184e11807f1c40138400fc7e900fe919e20384e0000001e00302411f84270841f0ff811878148521,0x4214447130421084e1090210842108421084210a22108421086108c010807f48cf801c2700fe018120f842108c3c0a4290f02009fe0183e3f81200000008381,0x2b18c63765d9765d8c6319765d9765d884211845f9cba1084084210842108421679972108466f9b88421084711c4e1085d40842149021084c108571084210842,0x1ce761cefc5cef79cec45cef79d88c63f8ba9f761d4fd1dfa4698a468effdcef79df8c7f88c714ffe9d739d8732acab2acabbf173bde7558cabb1173bde7558c,0x16b504215702a5380a5794a0000a3a8ea000ea3a8ff5294af294053940528000280a8a95f0281f09c2a57fffca95ffa94a5294a57c6a7b1ea1bd29784215703f,0x4210842cf33f42108cb3378084210a021084210a0210a02109021090210ae210ae2108421084210842140421404a5014a004e152bfffa94a529545a9555297f,0x105140501204815c5711445120451144510842fffff2a105a5ef48085028845421088219ce5d0842042388e280842408424084260842b8842108421084210842,0x41384e160421084a1e0461e052148781e07fa2ea45651942e985b16c5294a5b16c5fffff2eb45a31942dac59324c2b3456318c2dac59324cfa0a8f96f4bd0a8,0x1f1b8111b80c188021b007387a741ce13864729ce7084e760ce13868319c21a0ca3d0c49384e12a527084a9495251952389ce1387e7384272eb451ffe32a525,0x3e5814a384210700637007418dc300d4301463280052806a50c03180000006a00c16014031801ad006a50cb6b17e0040a519468020650506c19c621946201c65,0x35ad6be528c631946519463294a5294a5194bf295c338ce328ca528ca528e65194a588c7f294a51ffe3294a528fe5894a380c70294a52947080ca5294a391605,0x18618c63f8c65f8fe5fffee19c671fc7df8fff2fc63f8fff197ff2fc7ffe3ff1fc6380e1f197ff2a07ffcbfffa3ff1fe1f814a51eb432ffe5f8d1fd7d03d6b5a,0x1b18fcd18fcd39c4d18ccd5ab0cc654df688c26fcce89cc78b8d22c66837511894d5a94d6654c5688c2694c2118441104411044111a411046610446184661044,0x2bfab2bf10bec1099decfbf9b2acaceac98be2f8a6298be2fc7f1ffe71ec675fb2bf10be26098260a6260982108426099d8ce319b2acaceac989a2689a2689a2,0x381f0440e00140a8120f8129001220080c4892c0092a4a529488004f713c626cab2b3ab262f8be298a62f8be26098260a6260982108588e2338c678,0x2453a8e1ea0ea386a3386c3384a938449387ea3862a3858138441385c0001c010805020080140c025890014a014074d93500809124009a40201d2249409527e0,0xa94a52a9a67b4fd334cd304ed2a4a5294ed3b49d4109d4c184e11a86a18921385299a5435246a0854a8c543aa95f1fd29f84210a82208c2a0a4290882209ce1,0x425b04212c425ac42108426084217e6a9a4e93a5c92a66a9a4aa5252a5294a295494a5299966954e699a4aaf94aa4a54a9cd589c6734cd3f9c67ffa951f9529,0x1615052158781e05084220862f8b42d0b58962589625ad6bcf33f421085b32b12d6212ce23ad8212d0212d0212d8b12d8b12c4b12c4b12d8212d821304210842,0x187387a7428e1386472a8ea084ea62ce1386ab60c270ad4b52c4b384e12ad67084a95956a5ad6b8a8e1387ea5042a56b4a5a94b2ad65104e1385810842150781,0xa5014085a0055b00b629605a96259d6c5d56b2956502cab0096559d655ad6b58000000000397f0440e5ad405816b28197001970096c60aec5ad4a5956b2dc00,0x14a528a5528a52955f294aa2955f8a9452abea57ca52955ffa945294aafa95f294a5fffff728ea3a8aa2a8aa2a8aa99545297e52aa252aa052aa052a9c0001c0,0x1a2689af6bdb1f9bff34cdf353e67d0cd1184d33be731fee31668323e5359ec331e5315a2309a5308461104411044111e469044310861198411186f954a5294a,0xe10d06f1bc6279c27095e2484e17a5e97bdef7c4e709c3f39c213ce3198fef7fc6f4a5e209c270b02108422088230bc2f0a4220883f8ce319bfeffbfef989a2,0x1e21bc0f4bdef7bc4f3bc4f2bc03180000006f78dcff8e2373de903c03180091006f78c4f60c4363de94bc40024e70f4e839c270c8e539ce109cec79c270d9ef,0x654a4a918d3b9a67b48d3b1a5294ed3b4b86719c73194b31ce65194a39cd319cc719cc704cc7f4cc6e00c6e03e837b86f1bc6210ca343d032becf63cef2bc40,0xa9494a5febe58fe3f4a5294a529124491244912449109252a64529525f952549525495294a53d9cc6318ca398d231a5332cd25f94b34947118e259cca38fff4,0xa94d8a5295252a4a92b929714b34cd25294a5894b48c6854a4a94a5254cd334953b2a4bb4ed3b4a5294ed3b4e9294953afa525294bf7252e2a5252ffe57252e,0x9524a00000507c1101405003c000140e81202880912402048ac4fca249400488024a9294a5220013349d2749528420a52b929714b34cd25294a52a4a99a525,0x3641ce70d0670b06709527089270f8e70f8e70b0270882708840eb900020050150038100914a00252028289624a002940100a970920100a74c8a2494002a125,0xe13858108421405011850148521405013a0e1384e71842328d03124270a5284946548ce109ca84147f88ca94944109c211044118441485211044139c3229ce7,0x852a089a0a800207387a741ce13864729ce8384e139d83384e1a0c6108ca340c49384e12a527084a94a12519523f1ce1387c739c21f1ca84147188ca949441,0x1304c403810094ca0029409828a62a6002940058a59cca0102d329667994130226804d4a28220038130441104c000000050220980a0820020326244c00f2113,0xa2294bf288a5294a577bce294a5a4634294a54411047cb0295052a208820a82a20884ca741ca5414a5994a8994a8294b329513295134151341508403ae40008,0x1c31842300d43100e1384a0100270801a2e9201a923700e1385c000420000001a80302405104e13858108421004411854148521104014210ea79c5294a529665,0xf953f0254928807489250000003800d00005029a07c1106800480a04a400488024a922031224b0094a52200127387a7400e1386c7280e03842728183384e1,0xd00a0049c5001290014a00840283a8d00e02fc144b00c4e80202449]) (hintWords 1024 51 [0x18a1d8531d86e1d82609a171f1d008421685890ac7c0ac2b8281b7b5cf0d21885dfa7b1ce85a152b81b7281d0743133ccf1bc6e0bc2f0741d0bc2f852138486f,0x22087e1e1fe0f20481088222061b0882208822098300982208a1d0e430874810e430870de3961b204810a21a8642c22c6e14c260982674426148250942414424,0x7f314c5314c112a1805c260c43105c260c5b5688310c41705c312388e098220882214825090510882288422088221f1c108822098220861c886198681e0c42f,0x5309024091c209424090300902488c240902414cd50902409024090240847c084211f2220a0310c4cf33c300c4310c43188e220c4310c4310c42f0bc420d216,0x227084210847b7ec340d2290b2280b0a5294a5294a5294a589c6c1b06c1b226896241b06c1b21f8446c1b02409024094240902409024090d514c250942409024,0x2809a2c13c4f13c4f13c4f0a0d713c21084211ee2b8aa0705c390bc2f0bc2f0be140bc2f0bc2f0bc240847c084212403c240900f0900f0901f0310c43109421,0x90240902204411])) n43_cfg n43_l7 n43_len7 rfl (by decide +kernel)
def n43_d8_5 := [[ES,GY,II,IV,JK,KZ,ME],[GY,II,IV,JK,KZ,ME],[BG,GY,II,JK,KZ,ME],[ES,GY,IH,JK,KZ,ME,NF],[ES,GY,IH,II,JK,KZ,ME,NG],[I,ES,GY,IH,II,JK,KZ,ME],[ES,GY,IH,II,JK,KQ,ME],[AE,ES,GY,IH,II,JK,ME],[ES,GW,GY,II,JK,KZ,ME],[ES,GW,II,JK,KZ,ME],[CO,ES,II,JK,KZ,ME],[ES,GY,II,JG,JK,KZ,ME,NF],[ES,GY,II,JK,KQ,ME,NF],[ES,GY,II,JK,KX,ME],[AH,ES,GY,II,JK,ME],[ES,EV,GY,II,JK,KZ,ME],[ES,GY,II,JK,LC,ME],[ES,GY,II,JK,KS,ME],[F,ES,GY,II,JG,JK,KZ,ME],[F,AZ,ES,GY,II,JK,KZ,ME],[F,ES,GY,II,JK,KQ,ME],[F,AE,ES,GY,II,JK,ME],[ES,FJ,GY,II,JK,KZ,ME],[I,BS,ES,GY,II,JK,KZ,ME],[BS,ES,GY,II,JK,KQ,ME],[ES,GY,II,JK,KQ,MD,ME],[ES,GY,II,JK,KZ,MB,ME],[P,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MH],[ES,GY,II,JK,KZ,LF,ME],[AC,ES,GY,II,JK,KQ,ME],[ES,GY,II,JK,KZ,ME,ML],[ES,GY,II,JK,JN,KZ,ME],[ES,GY,II,JK,KH,KZ,ME],[AT,ES,GY,II,JK,KZ,ME],[ES,GY,II,JG,KZ,ME,NG],[ES,GY,II,JG,JK,KQ,ME],[AE,ES,GY,II,JG,JK,ME],[DT,ES,GY,II,JK,KZ,ME],[ES,GX,GY,II,JK,KZ,ME],[ES,GY,II,JK,KQ,ME,NG],[ES,GY,II,JK,KY,ME],[AI,ES,GY,II,JK,ME],[ES,EW,GY,II,JK,KZ,ME],[ES,GN,GY,II,JK,KZ,ME],[ES,GY,II,JK,LD,ME],[ES,GY,II,JK,KR,ME],[I,AZ,ES,GY,II,KZ,ME],[I,ES,GY,II,JK,KQ,ME],[I,AE,ES,GY,II,JK,ME],[ES,FA,GY,II,JK,KZ,ME],[ES,FT,GY,II,JK,KZ,ME],[AZ,ES,GY,II,JK,KQ,ME],[GY,II,JK,KZ,LM,ME],[R,GY,II,JK,KZ,ME],[ES,GY,JK,KZ,LX,ME],[Y,ES,GY,JK,KZ,ME],[ES,GY,II,JK,KQ,ME,NH],[AE,ES,GY,II,JK,KQ,ME],[AE,ES,GY,II,JK,KQ],[GY,II,JK,KQ,LM,ME],[R,GY,II,JK,KQ,ME],[ES,GY,II,JK,KQ,LX,ME],[ES,GY,JK,KQ,LX,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l8_5 : LevelN true n43_T 8 n43_d8_5 :=
  levelStep_fast (nl := 377) (nx := n43_x7) (hintZip n43_h 5829 (hintWords 32 102 [0x424c9021092c10937125294a4491244910927489224e52972108466f9bc042489301092910930489304884848848488574885748849124491244910a0910a09,0x18c616d62c99267d0547cb7fddc5420a280a02fa05f40ae2b88a228902288a22884213bff715082fef7fc042814422a1094c1174a6e84210249d274c1224f502,0x919c0109ce0084000000350060000010842108420088230a820b06c9088200ff45d48acfb1c5d30b62d8a5294b62d8aeffdc5d68bf633e5b58ae64985668ac,0x34f53de5781297bdef03ded7b5e10bfef7a5e97a5ef7bde1081af6bfef4a5e97bd2f63c377a427384e7084e0380213806108c6108c0350fe7b24e2002c070003,0x1002609000a9294104a9294a525048b04fcb04941000129481ef02c215ad695254b525610abea4a549fa43f4a42f794094e9490000d4a5bf4a5a0035294a5e9,0xa50280a07ca0d241f0201a02000000090681f280094800a500a03a4e5480a52a409524b3280a0280a028289283e9280e7480000000000140f81202941f04405,0x822088d208823448227cc233082230c04a41f01d27fa52a495df07d3f07d3f01ce9000000281f02405f83e0c03e002520fa5494a529403ff927ff427e0f8009,0x5ffc4e78cfe73fe718cc4d3b44d1344d13631398e7f9a7389a3199a31f9a31f9bed1184df99d1398e7718b34191129a9161991a18ad1184d298e73088720882,0x5f17c473fc5814c5f17c4210b073c6718cf188e311f885fc0851ffce7fcfe73fe7ffcc473fc5314c5f17e273fe718ce3f8ffe217c473fc5f14c5f17c4210851,0x27b08c3b0a4290ec3b0ac7e5b96b72c031ad6b5ac215fd6b1acabd2c215ad6b1adcb5ad6bfac0b5fd7f5fe2bbad6c5fd61107ff39f13f9cff9e31311cff14c53,0x2028084210a0281ce1f9e673ccff19c270d063084651cc679a4e9384e54a6659a4a32a4783c4e709c3f3c4e7384313967328e31195292fc2709c30084210ee61,0xe7f47f1efc42f88e7f0be2f884210a22fca673f51344d131091344d081091d71cf22b8e771694288e728a45908a2288ae39dc58c4b4fc685108a239e02808a2,0x122c843f42108cdf3712522104e13858110901109011098110ae1124411244110a0110a0109c27084411045708841124291044208a0139c3e39fc239fe2f8bfe,0xbad1690fc0b3996508c3a839e45f1cfe2a105b1ce52a105b16c5f1cfe2a105ef7bd2dac541cf04210844110459054411042021822e10dd08421210a52248922,0x1e51e86108d6b1fdc36a5a36c5a3e0c220ad6e00c7e70c6b18d7f18c03f8c0360ee3ee8e7915c73b8bad1667394b62c8a59966571cee2eb45a7e342ce6571cf0,0xe70fca73d0670fc67094e9f9ce189ce1804e1804e118c2f0bc6f7bdee1bc6f1bc6f085af7b5af1b42f1846f701eff39ef7bdef7bfef03d8fbbfef78c6f085ef,0xe70fc670fc670fce9f9ce1c1ce1904e1404e1fe8e7394e308465194672a4e13a525295251952338427294a51fe232a52580427084a5094a11878148521e0781,0x1a7309a53084601044010441104469044310861198411186184233fd2709d232a467084e3ffc654a4a1084230f0290a43c0f02729c7ad0cba4a7e5d6b5a0f381,0x2605afca5ad6b5ad6b52c0b4ad2bfad7f00011003ff003de001a2681a2689a26b806038c0300d10181f33446134d601cc7014d22c40837511014d4030cc050c5,0xa0440901409480134cf60da5494a529d80092940504c130141454c1f54c073a6209822098209983e99812902d6b0ac2b52d2b52d4b5ad6b087ebfac2b4852b,0xb42aa6a5155ef2a9ffabeaa7e8aa628afa95f2ce6557d0aa220afaa08553f44290a57d134151f47dd3001290014a01ca93a4a004cb34812a49411001c000000,0x1552b400000e07c110380e003c000140a83e0d200c4200203182430004200852988621880019f51d475394842bf45294a514aa57d4afa9459aa732aa6a29554,0x2453a8e1ea0ea386a338583384a938449387ca387ca385813844138508075c800100701c801c08049c50300a6280501d4c55400aa9550034e00805d09c500108,0x129d082709c2c084210a82808c2a0a4290a02809d0a09c27530613846a1a86908529425435246a0854a421435287a4a748084e10a82808c2a0a4290a02809ce1,0x180021001a94347d1a4001f39c353a14709c32395474282709d4c19c270d063384341a86a1892709c254a4214a50950d491f8e709c3e3a8e10f94a421435287a,0x1501a103eb9001a06e07d0038d03938a01d06370d83a0ce328fe01fd4300c60100a310ca0021001a94307c63701c0f8e23700000006a00c1f068031804060c43,0x14214318c6c50d8a1a86352a85a15435286a18d4aa5143528659ccaa18d4aa428850d4a1a2682a2088386719c6e1d28a2946554c735147f55071550705507f,0xe191ca0380e109ca060ce1386a360c2708c0350c40384e128001080054806a48dc0384e170001080000006a00c0901441384e16042108401e04615052148781,0xa62800aa9550200753155000b3000a50080528a6504d4a2800003800f000e07c1103800502a0980a065c0065c0203182bb00c529859ccb700187387a7400e1,0x421084210842108421084210859e65c8421111084217c59666e2108421084e10902108421084210ae2108421085f10842700a0049c5014a0283a8700e02b80c,0x4f9004f13ff27fe4693e431086a80e63818628106400a6a0186600e62b446134a6738cc208c2230c84211f4084711c5510848108481339cba1084304710857,0x1201b9230042700420000001fc0070c0907fe109c2108421007811878148521e0401f8000f801ffffe007fe0037ed037cdfb7ed700c07180601a8030286699a6,0x1d37146018c00000035006e1fc1103860f83ee00fe3001ce738141abea1b87077dd01ffffffc00f9ce13a821380e03843f3b81f3b86760c0300d210a4010800e,0x6307c6aea8681c9c87387ffffff003ee701c30394370d0070103701c000000701c07381f19c7f3fc6070dca1ffe3281c3700a339c6018c00739ce00d4a1cc65,0x122088411302c09c2708828088480884c0884c08842089220892c0884c08847387e338cff1ffe339c6018c035286e1fddf77c6018c035006e1fc1803860f83e0,0x4d298e735c8725c972308c2349721984230c233082230c84043f431810fd8842109085291244912459087e8421196333f60929104e138422088226044208921,0xe1804210855f0ff811854148521e0781efce7ffd873d595657ed3b7edfb6ad637e731ce6f9be6ab0cc61bed337e677ce639dc62fd06474a6ad586632a62b446,0x2732dce7615972b18c616732dd9761ce1f9fea3fd47f8ce3387e7f8d4350e69384e12a5210a53fffd2a1a92389ce1387e751c21fa95ffa87f52be3fa53ff84e1,0x2c39ebe39f556335e39fd5632bafff4839d88621886218862192f1cfd4550c4691a47d1f42108475c73c8ac39ea5ab0b339ca5294b32ccae39dc58c4b5632a5,0x14a529210a5224a92a489410a94842b3752bf712522104e13858112901129011298112ae1124411244112a2112be109c2708541104420aae14882248441104e7,0x1bf6a9aa398e7328df353e6550df699bf3394731d4e31548321453514c3314e315a2309a531ce6510e4513e4f9144693e431086119841118642821faaea087ea,0xe7816102d21f816732ca11875073ca9f39e9f4229e39f5a42354d7f5e39fd442294ffe9afff4839fc842108fa288fa348fa3ff5295f5294a5294a529a76a9bf,0x3c0a4290f02009ea31806018060f8c03a8020184e709c013a8290a42a08021386e10fea71f5c73c8bf39dc5a7cb339ca5294b32ccae39dc58c4b4ffe859ccae,0x29450fea5507f4a7ff084e10aa81a70230a8290a43c0f027387b43a9c7195270cd270fd470c5470c0270fc2709c0109c0008400724000840000000483e108420,0x21084615052148781e04f450d4a1fd2957d5f5055c09ce171c7f49c3f49c3f51c3851c3209c2809c3ff9d47a28ff19c271a86a1a4214a694a25435246a0854a,0x4210ce338d8310d0210d0210d8338d8310c4210c4210d8210d821086360848108421b04210c42108421084210847f8ce138d210a46a48d410a87d52be3fa53f,0xd22fc083751d014d519ccc1d4c5688c2694cc6180419004b93e325584692e431086119841118642063fa06318d0340c43188421086210f231b9084206cc8c42,0x3ff003eef8ca3f81c3280e71947304c6507c7f0447f0407f07c70074031fc03f8ea31806c181a3681be68dac6b8061b8c0f1bc030d86600df699bf3386731c6e,0xa22884210902288a22bbf174042815082d2f7a14422fdc03fc671fc6070fea18063001ce7380352860f8c6e0000000d40183e0f8063001df77c1f1abea1ffff,0x20280a1f715d22b28c7168c2ccb3297e52c8b32ccaefc5d22fb1e2d18ca16732b99f648ac940ac631859ccb26458280a1f415122c90214917a5dd710ae5420a2,0x28e87e0596b522d21f84a1184cb32d8a5b14b32ccb32ccb32cca2288bf715d22fca2148aea7dc5108a5a50aefc5c5108b22fb1e2d3f1a0a028084210a0228a02,0x7301c270940008400715c900d491b80709c2e000210000000d40181202b82709c3008421081c1720230a8290a4280803fd17522ba9f7175a2bbf17175a2d3f1,0x180380050280980a8040e83c00807dd287dc84380852a089a0a80021457c1f538052cc139941f03811038104381f44007387e7700e807c6709c2e18c211806a,0x2652c625a7e342ce6544a124151044113415104425d7511f4151347d11421084381457d4e07c1d57d4e04c053cce50381f77cbf77cbf04d4a2b81f0440e03818,0x3112d3f1a16732ba1f84a50a43f02ce6594230743f0fc9d2941d4fba14fc0b4a166599665994b22c8a59966577e2e84a302c625a7e342ce652d2852c8b229665,0x1252b929714b34cd25294a5894b48c6852cd33494a94a5254cd334953b2a4bb4ed3b495334cd254ed3b4fe4e753ee2d285996652fe5f2c8b22ccb32bbf1748b1,0x273296942bbf1716732c8b1c44b4fc68e87e059cca5942502d21f84a1184d2749d254fca5294ae4a5c52cd33494a5294b349533495252a4a9f94a5294b3494b3,0x4cb32fe4efc8aea7dc5]) (hintWords 1024 51 [0x1fd0741d0a02409024148240942414c2414c2462c30092310902414c24090240847c1f23010a328bc288ccc1360308c8310c4310c6318c22f8ba2d0c4310c431,0x280a0282063b086371ee3a8e2368d2390c826088288e07f1fc7f0a0280a07f1fc3908a370a2360e4280741d075ca0a2350741d0a0280a0280a0390a23472828,0x21084210842108421084212402124090240900847b8f02f8cc398f0287fc2435cd7090520942414e3b1f0390847c1363a0b0281508120431090240902809024,0x240785d36ad728f9550b5340b5110b64490e3f74a429064005c2f8fc1e0bc1e8e42f079aa05c2f5c41e4ce3e8f4ef08881204210842109826098d9364260a021,0x8191a172048108601315d69148120422918810a0810a0c5204c57c1d5314819164285600094250942509051092410fdd4149560b83f0b9120b8219102108421,0xc8765c392a497624c90c210842108421094250942509426098250c02609a4b928730bc2f0bdf275c730bd359241705e480a0282048191c81204219102120481,0x300442208a5008825084210862131ddc2403c634210f0900f0900f0900842193c21084219364f931f476e4e6324d09452325da08822088241464b91c2208608,0x222042220451954302065494c222042220422940812042220481204222042509651090391442408830940210842208a52086512042220422204390448108881,0x3995481])) n43_cfg n43_l7 n43_len7 rfl (by decide +kernel)
def n43_d8_6 := [[Y,ES,GY,II,JK,KQ,ME],[Y,ES,GY,JK,KQ,ME],[ES,GY,II,JK,KQ,MC,ME],[AD,ES,GY,II,JK,KQ,ME],[M,AE,ES,GY,II,JK,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l8_6 : LevelN true n43_T 8 n43_d8_6 :=
  levelStep_fast (nl := 377) (nx := n43_x7) (hintZip n43_h 502 (hintWords 32 102 [0xbf294a52cca52cca52ba31714a52d231a14b32cca52c210817e5814a529610840a5996652961084265394e5294a52cca52cca5294a5994a5994a5994a5994a5,0x154fd3eafa95f2ce65ffffffc9cea7dc5a50aefc5c58c4b4fc68e87e05fca5094245a43f0942309966597cb32ccb32ccb32ccbf295d4fb8a52966529665294a5,0x28382a83faa03fa8ea3a9cafd15fa2bea529ca2954557d45fa9459aa732aa6a295542d0aa9a94557e2aa7feafaa9fa2a98a2bff52a9f2ce6557feaa7e0afaa1f,0x3ee383b4538631b865fabea28d431a9542d0aa1a94350c6a5528a1fd4aa0cb3995431a9548520a1a9432ce659423070ce338dc3ffd4528caa98e6a28feaa0e2a,0x6108c010806a48c010806a00c0901421084615052148501004e500c0a19409000000040809ce1f0ce1f8ce1fa4e1f24e1f00e1f00e1f04e1404e1]) (hintWords 1024 51 [0x250925208421204210848120421094210842108422084210842108421084900f090084902403c240900f0900f090944810888108a54206550908195653])) n43_cfg n43_l7 n43_len7 rfl (by decide +kernel)
def n43_d8 : List (List Nat) := ((n43_d8_0 ++ (n43_d8_1 ++ n43_d8_2)) ++ ((n43_d8_3 ++ n43_d8_4) ++ (n43_d8_5 ++ n43_d8_6)))
theorem n43_l8 : LevelN true n43_T 8 n43_d8 := (LevelN_append (LevelN_append n43_l8_0 (LevelN_append n43_l8_1 n43_l8_2)) (LevelN_append (LevelN_append n43_l8_3 n43_l8_4) (LevelN_append n43_l8_5 n43_l8_6)))
def n43_x8 := toC16 n43_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len8 : 389 = n43_d8.length := by decide +kernel
def n43_d9 := [[EE,ES,GY,II,JK,KZ,ME],[ES,GY,IC,II,JK,KZ,ME],[BV,ES,GY,II,JK,KZ,ME],[DF,ES,GY,II,JK,KZ,ME],[EK,ES,GY,II,JK,KZ,ME],[ES,GY,II,IW,JK,KZ,ME],[BF,ES,GY,II,JK,KZ,ME],[DM,ES,GY,II,JK,KZ,ME],[EN,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KJ,KZ,ME],[AP,ES,GY,II,JK,KZ,ME],[DN,ES,GY,II,JK,KZ,ME],[EP,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,LN,ME],[Q,ES,GY,II,JK,KZ,ME],[DQ,ES,GY,II,JK,KZ,ME],[EQ,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,MZ],[B,ES,GY,II,JK,KZ,ME],[DR,ES,GY,II,JK,KZ,ME],[ES,FI,GY,II,JK,KZ,ME],[ES,GY,II,JD,JK,KZ,ME],[BL,ES,GY,II,JK,KZ,ME],[BY,ES,GY,II,JK,KZ,ME],[ES,FS,GY,II,JK,KZ,ME],[ES,GY,II,JK,KM,KZ,ME],[AR,ES,GY,II,JK,KZ,ME],[CE,ES,GY,II,JK,KZ,ME],[ES,GH,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,LV,ME],[V,ES,GY,II,JK,KZ,ME],[CL,ES,GY,II,JK,KZ,ME],[ES,GI,GY,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,ND],[D,ES,GY,II,JK,KZ,ME],[CM,ES,GY,II,JK,KZ,ME],[ES,GY,ID,II,JK,KZ,ME],[ES,GY,II,JK,KP,KZ,ME],[AV,ES,GY,II,JK,KZ,ME],[BN,ES,GY,II,JK,KZ,ME],[ES,GY,IG,II,JK,KZ,ME],[ES,GY,II,JK,KZ,LY,ME],[X,ES,GY,II,JK,KZ,ME],[BR,ES,GY,II,JK,KZ,ME],[ES,GY,IH,II,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,NF],[F,ES,GY,II,JK,KZ,ME],[BS,ES,GY,II,JK,KZ,ME],[ES,GY,II,JE,JK,KZ,ME],[ES,GY,II,JK,KZ,MD,ME],[AC,ES,GY,II,JK,KZ,ME],[AY,ES,GY,II,JK,KZ,ME],[ES,GY,II,JG,JK,KZ,ME],[ES,GY,II,JK,KZ,ME,NG],[I,ES,GY,II,JK,KZ,ME],[AZ,ES,GY,II,JK,KZ,ME],[ES,GY,II,JK,KQ,KZ,ME],[ES,GY,II,JK,KQ,ME],[ES,GY,II,JK,KZ,ME,NH],[M,ES,GY,II,JK,KZ,ME],[AE,ES,GY,II,JK,KZ,ME],[AE,ES,GY,II,JK,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l9 : LevelN true n43_T 9 n43_d9 :=
  levelStep_fast (nl := 389) (nx := n43_x8) (hintZip n43_h 6568 (hintWords 32 102 [0x252833ecfb24c87e1f8421087d8c863f8fc2528618cfc3f884992641906318c6424cfc1929499894bf2933f29325093250933ecab2ac932d0933f0b33f294a4c,0x311bfeffba11117c5f1205115c5fc0bf8c0bf890b08c0a48c0ab7a8bf7b0be2c0ac28e2388a1118def88885194a2290a4240902b8ae210858f8b029471297e50,0x211846108421163211c47108c611633108c612649906418c631906419894a51933f2933f29325093250933ff932acfd64c933f69424cffe50b33128ca4cfa228,0x5fc7f1f92112c5effc085f148521204815c5717c5f10b129605297fff17fff17e5f4745fefd1217ef5156ff17edf17c5fffc5614a52c605f94252833ecfb24c,0x3fff975a2fd8cfd8a2f88a260982608a260996158569084c133e2b17e2b1642b1642b17e2b16a2b16d617c562e0562cac2fa248fcaffbfee84485f17c4814857,0x3f715856120531585694851fc7f342271bdff887c5817e16f885fb0bf0f8a0240902fdfe2bdac2b0a42b485f1405f87f45d48acfb3e5d30a2288a2288a2288bf,0x18260a62933e265a4290ac2f8982933f290bf290a5390a5390beca8aac90bf217e321623215ac2fa268fceffbfe6844fe2fc3e2fc242ff7e8e8bf2fa3e2adea2,0x5715ed21585610a0287ed617ed6149161751617ed6156d615ac2fdac2c5ac2fd85f94e529b3ecfce4c98ac2b0a6298ac2b47f1fce319c58cffec2f8ac2933e2,0x195932ecbb2ecbb3f7933f79325793257933f265af267ef667ef2662f2656acfa0a8f96ffbfca8414451144811445117ffffca8417f7bfcbf10ac51405012048,0x108fe2b51545fad6ac67ebf10be26098240915f8aa2ab2b260be2f88426099f942528328ca328c87e1f842108518c87ffffc2528518ca43ff85d9765d9764995,0x2ecbb3f5ab3f5ab250ab250ab2b565a1567e1667eb5662b564aacea3e8ffea2fd6a2fd6a2ea2a2922acab3f562115ad582f8be240bff158551584260abffffff,0x19f67c5f67c524745d44852932c2f8be2b0becc0b0cf8ab51765094a0cab2acab21f87e10842156321fffff094a15632b0ffe1765d9765d95932acab2f267eec,0x3e89165247d152d5122d9122fd162e1122e1122ca48fa288fd3eca33f46211417c5f1205413054fffffa2114a7d8cfd3e217c4c13048122b2654526084210982,0x342943e284a4290a4894902b8ae21084280a1f415122b28c715082ccb3297e8448b32ccaefc5d22a3082d18ca16732a1886491244a484310c44d054310cfa245,0x1954559245b5247f5647e524625244a48e8a50e8a50ea2089425245fb7f56fd15452bdd0880b42d48561745610902d0ae2d7bf8f4a1d1605284108862f7ee842,0x2c290be2b0b1190b1190a521751044a0ceb3cc4221ed7f5aea112d7d8cd7bf8f4a08ea218633bafe348933e864a48922484310c4310c4310cffa48ffa489491d,0x21267e1667e526625264a4cfa0a8916f4bb8a8414451144811445115df8b8a841697bd0a211450142524485240ae2b884210a0287dd217dd214a48fdea2ade42,0x3e240ae2b8be2f884290a5f741d2833ec733cc83a1f8421087d8c83bff743de87d8cfc3ff849d267e528320c6318c8320c9324cfc9d2849928499f6559564996,0xf8948f2932523fffd448fd3fff247d073fff5bfcf53fef739ff7423ff158ff3d84239fe240be2b8bf8ffcf83ffff39fff423ffbdfff10bfff8be291ff290be8,0x20c39fec9321f39e108421f6321f39ff094a1f633f0ffe1f94a479321264a0c6318c8499f8324c933f23fe52848ff94a123fff2654ffac9923da123fe163fe52,0x2ffbbae84385f138481385717ddffb9c843bf7bffe217ff297c527090240ae2b884210a4294a4e923a2ea242fdea2adfe2b0be2f8ac2fff02c7fe2ffc5ff9cf2,0xa5294b62d8bf8fe3ff975a2fe3f8fff62dad6c5bf6b17f6b17f2b16c5ff6c5b17f6b16b6b16d62fed6fc3f02eb45fc3f0b16dfb17f08c2c595bf6b17e8723ee,0x3f890b13c0a53c0ab8a8bf81585614c5315856c7c51c47138c671c4716b5ad6c0ad8b0be2f8b0298be2ffc521605210be217c4288b1fd175f2fffff975a2d8b6,0x2c2b47f1fce319c7f1fdb16c0ad617c5f17c5317c5ff885f1085117ffff8bfff8a53e8bb390bffa8abff8b1815ad690be2f8a42fe278c4fffffe78c4f02fe302,0x311fe2d8b5ad62fe1f8175a2fe1f817f6b58b88461fb58bfb58b22d8b82d8bffdad62feb6b58b6b1716b7e56b58bffdad62fff3ffe7fffff3ffe62b0ac298a62,0x3fffd3fffd3f2fd3b4ff7f495318a5bffa7ff6a56b5fffffa77b4fd2bfad3ffffff8c7ff497fff953fa2eb05fffff2eb45b16c5294a5b16c5c4711fe0bad1711,0x2b1c47118c635c56b5ab2b8ac6318dd9765d9767d95655926318c65d9765d9767fb4efe95fd3f5a5695a7ffffd3bda7e95fd698fe3f4c6298a56b5c57f8fe3ff,0x195632ecbb2ecbb3f5ab3f5ab255ab3b5ab2b565ab567eb667eb5932acfb2acee238c46acfd6acfd6acc56ac9559565595656b5647f1fc6318feb665596ad58c,0x3f88c71fc629fc6292a6298a4a9fc52d1c53f1b52b5acb18a7f12a77bfeffecfd6acab2acafffffffbfffeacab2b8fe3ffc63f5c56acad71fc7eecbb2ecbb3ec,0xb62c8bf2d8b8945d0fc0b081690fc0b3996508c24594250917f8a6314ad2b4ad2b48fe3fa4634a56b48e238a4634ae2b5ae2988c63f8fffffd318a52b5a7e31,0x231c471a8c748923df4491844908ea1184224892228d222897dc5748aea7dc5a50b32cca5294b32ccaefc5d22ca32c469f8d0b3997ee917ee916522fe952d692,0x3a8c61188d5158f516d7518d591294648ea30892308ffb08ffba8f231ec611eef7d5c6115477188a3a88fb51d7f5646116d6348ea351d475ec47d294651c2258,0xb2917f4a96b4916c5917e5b17128ca122ca122f51e463deef7d14223ed475a42351d475ec47d2c4708946388e3518e9124790842112449114691144b1eea31e,0x1def3bfffffffffff8c7fee97fff93bee2ba45753ee9169fa1665996452fca59966577e2e962328c8b4fc6859ccae87e05942122d21f816732ca1187dd22fdd2,0x31f39ff1c623ffffff8c7f88c71f739df73bff73bde73bff73bde77ffffe1dffff1877bcec7f1ffe3f8fff18749dd775d277ff5757ff75bff77ff677fff77fee,0xfffd8ffffe5ff9fff91f1f3ff188c8f83ff128ffe73e235c60f53ff1f39ff1c623f8d8f83da3139ff18c631fc7f8c4711c1ff8c46318c711c46318ff123e0f2,0x3188cb1877f1277fe73ffff39ffffffff39fffffffffffffc6307ffff8c7f1fc7f1fc7fe73ffffffffffffffffff8c7f183fe5fff4ffefff23fff53d7ff3dbff,0x3f0fc3ee73b0e77fee77bce77e2e77bce8fe3ffe3188e1cef79d1c47188c63f8bbff73bde77fffffe31fe231c7f0e93b0ec3a4efff18abbf5c630eb470efc6ce,0x345d7cb5a5685d68b62d8a5294b6b58b5b5bf6b17f6b1645b17a5b17f6b5ac5fffff2eb45a56b42dac5b17f6c5ac5fc3f02eb45a42b02dac5b17f695bf6fdac5,0x3f5a8bf5a8bb3a8a53655959d593b5ac2b0ac298a75f8aa2b5ab6b47f1fce319feb8ad45517ebfad6ac67eb610ac26098260a7f154551484260982108426099f,0x2a5d30b62d8a5294b5b5ad6b17ffffcbad16ac654b6b16ecbb0acb958c630b6b16ecbb3f6b17f6b1645b17a5b16b6b5ac5fdac5c5ac595ac5fdac5ef67dfcea2,0x2b31585614c53adad515ad1fc7f38c674fd6bfa5842b0be2f8be298aa2a084210a22fffff17fff14a7d1767215ad6ad45f8e0588fc5217c5f1485dd175f2b2ac,0xb32d8b62cac599665fdac5fdac5958bfb58b5b58b6b15df8b8bad169f8d0b3996c5c5b16b15d0fc0b2d6a45a43f02ce65b165695ac594230ff67dfceb4ad274,0x3d52f455174a5420a2f97e22ca4290ac8958a2288befc7d82f45817cbf2a3a82c7f1e944228a0287c52174521090240a028084210a0287f45d48aea7dc5d68b3,0x2c599665f7e3e2a1058f63d2ce654411047508fa1104411341510443f3b23f3b23b6476764567645ac5fcec8c4ec8922c8fa2c8e8be5e8be5ea0a8f96d647bbf,0xaefc5d22eb1a2d3f1a144228a0280b4228a028084210a0287f5217f5215ac5feaa2aea42ec858d4858d4852148521485d4151f2fbbdf15082cec5fccb2b16c8,0xb62f4b62fed62d6d62dac577fee2eb45fffff2dac5b17f6c5ac5743f02eb45fc3f02dac5b17f695bf6fdac5fc3f0fe8ba915d4fb8bad1445116562c856288a2,0x3f6b0bf3f8a62b0adffe23f3e0ffffe3139ff38c671fc7f610adf148ff3c84239fe2f8a62f8be21084288bffd175f2bbff7175a2dad62fed6294a5b16c5fdad2,0xbad17f0fc0b6b17f0fc3f63fe562d8ffed8b63fed63d6d63dac5fdac7c5ac795ac7fdac7b58ffff6723f4fffca7ff9cff9d7ff3d4ffffce7fcfff9ffe2f8ac7,0x262f8be21084288bf6b5a53e8bb390bffa8abff8bff17e381623f1485f17c5217f473fcbf39fe5d68bfb5ac7b14b62fca5b16c5f9cff2eb45fffff2dac5f9cf0,0x22e2c625a56b491711c46452ce65743f02c205a42b091650942452ce6594230fba6efcddffba7ef4ff6b7c56b0a6298ac2b3bf174fde9c7f1fd842b0be270bc2,0x2b54551fafe88ea295632bafe3486219f45515449084210862188621886219d715d22d695754b2a4ab5eba45eba45ad4bd95265994a52966599645b17a5b15df,0x1124691244bfeea3feea2b544a54b6ba8feac8fff08c7fa8923a8fa248aa3f5aa3f5ea288fd2bd432acad6acab2a8956bed7f5fd591545b5a423556335efe3d8,0x2732dd9767eb52feb52caa5ad5962d4bf2d8b8ad4b8ad4b2654b2654bd4511fa5695a4ab5aa254f6bfad211aa6abaf7f1ea2114a56b4d7f1a4491e4210845514,0x30efff1ffbbffffddffb9def3bf4afeb4fba5fffe4effffffffffeb8ae9159565655ad5952ccb3294a52ccb32bbf1748b1c44b5632a59ccb765d8565cac63185,0x3f5ab19faffffffd953d4f265ce765d976318c65d9765d9767dce77dd5afe9fad6b4abab5ac9dd775d277ff477fee77bcea56b4fbadfffece77fee77bcea56b4,0x3bfa48fffd2dff9fffb1fffc1f1ff9e5ff9fff91ebf3febdad4f53feb2af7e73fff5ab2aca9ff5ab2acafeb63d4f6afce7fffbffd58cae2b53d4ffafce7fffbd,0x196ad59fad99fad598ad5926559f6559ff9cffa7eb5a9ff4ad2b4f9cffa77b4a56b4f9cffa77b4a7eb5fd3fffffe73fe9ded295ad3fffffffffeb53fe5fa74ff,0x3f2943f294245a43f02ce6594230eb9cefbbf5ad595ab2acabbff73bde7558cabbff73bde7558cafffffdd9765d9767d8cab19765d9765d9fad655ab3b5ab2b5,0x1d22fe4eec9d2915d4fba45fd3f4916a5fd2b49166599645f97e591645fcac5fcbe5b1665995df8ba45c7b1e91645c47119169f8d0b3995d0fc2459425091645,0x31dc775fc6be891fa7921073b90842112449124691244bffffffffcbff97ffffcbffffe5fffff8fe3f2c6258fe3f8fe3ff97e52fcbf297e5f97e5f97e5897ff2,0x3f2917f4a9eb491ec591fe5b1f1e91f1e91e5091e5091e523ffbd475123fe4eabba7a9fae71cee7210efeac7e9eda71cfad211aeebbac3ba7c1fee71cee7210e,0x1ddea3bfaa2bfea2daea3fab23ffc231fea248ea3e8923f2748f22b8e7716942cce7294a52ccb32b8e7717de2d3f1a16732b8e7816102d21f816732ca1187647,0x3ffff7bdeffbfeffbfeffbfefe4eea3ff939dffbbaeea3a8eb9dafebfaea3a8febbaee9dffbbeeea3a8fbb1dc775fc691f43be8ea3a8fa112449124691244a52,0xeffbffffffff7bffffffff7bfffffffffffff7bfffffffffff]) (hintWords 1024 51 [0xff3f8fd3f0fb05c173e8f9044f8044f7098f63d4f43ccf205cf13c0ef044263b8ed0c4310c4ec3ac17044dd0c0ea3a4280a0283a0e739828044e539017044dd,0x11a045190441105d1845d1604515045140451304512414110c111440310c4310c4310c41143d0e05c314350c42d0a0c4310c509421070c5064150440d0240500,0x1354d1334c8280a1314c0170452f4b92d4b12b0c4310c4310c4310441104411044110c12a4a52849d2649411491234192248417045200e51f4791d0451c0451b,0x15005d4f5394d05d4c05c110454b05c280a14a5254851c280a01151945045442054320542505404fd3e204114f53c4ed3a204814e5384dd3605d23448300a028,0x12444c30598280a16559163588280a16137c17045600c0220c0300c0110a0280982857d5e5741109826570300442256d5a05c115655855c17559555515354951,0x2860d82605800a0285fc113797e5f57c05d7b0457a5e5785dd765d5740881705d730881104572089715c1025bd6e5b56c088225ad6a5a56859cdf59d6157d5c,0x19c66d9a0c431664310c4316603165d966559405c1162168539364503164d926459063d8e6358c62d8a625885fd6705c170441161d86614ff379670c02261028,0x266982869428690260a0310c4280c4280a0280a028044110a031044110c411044310a02804411044260a1a30a1a2685a005c110a0280a028044110459f6799d,0x1705db705c176d8176d4170c41104417629805a96205d380c5264583141ce605c176d017099b36c9b16c1af6b9895a54f4dd256b5ac6ac176a9a96a1a70e426,0x1cd05c117308172c81728280c4280c4810a081725c871c81204280c550719c504417711c3708310c411705c06fc176f9bd0c5bc0c4176edba6e5ae0c5980c5b8,0x15151d3a4c83149d170c50839cff755d474c26204260982220422205d274417045d073c110c02620422204260982609822204260c4310c58b6056b58c310c5ce,0x2608817795e4044310c43176de363164549484ed330c431789e1781df0c5de774317703175dd676dc76e5af0c5990c417769d905c3104411760e175dd66096c,0x1f30c5f275dd608822721ba0c43163565088260982254d494f1340c52846031424e87c5f0089ef7b82205ded7b0170c411045eb381d7759ea409e97a0e179de6,0x310c4310c58e5c601801ff0c431099fe7f4310c4317c83160d6d5514a4f5350c431381fc05dfb045fa7e4227e0227ddf608826098227d43108826098227d031,0x3908881088810e6137d1dd724170a0280a028848110461104411840110441183c310c4310c60e834318320b82a09045f37720881e066ec118160480e0204431,0x22388a218801105c310c4310c4310c4315c9554fa1f87a1d0c4310e481088818721b05e1a0e42604619860260c21785a150a21404426098260a0110e4810e439,0x310c58f5593f0c4310462e8b4170c62c8ac118a8110e4228a428044170a0288a0390a0110441188039046270441189811895de0a1bc044110a0280a0280a224,0x23904426204810c2388de360a01109826098280c022088398d6340a0d8045f50a1bd0a0280a02805c280a011044118cc11044118ca318c22f362140c4310c431,0x280a19b90e42904179001705e2f8a01105c1105df67923f05c1705db0691a2669845cc175001705e3e05d2b4a51d4410a3d4ed3a4228f63c0463b0e42609a3a,0x1a568d9c641664b12a4791142cf63b8ea92c179281705c1705c11044179241705c1705c179201705e479182291481900110a22120428206447f5df204816f9b1,0x259561434b51f4325895e562063b8d81786a1595654044222042294e5220651932300a1f7795b30a0286755705c119424f938229364c05e34889fe781ca05db2,0x300c02208811098220883098481204e205c1138e56044260983038e5895e51936459066097e358c62988e5e9765c96e1383e0b811f8785cb6fda6679915d25a,0x3989039814267e42678826700260e42667d920c1750c1590c12e0c0390c10d098260c0e2962570e439098260c0309865895c22088220e439088220982609822,0x93a420e632])) n43_cfg n43_l8 n43_len8 rfl (by decide +kernel)
def n43_x9 := toC16 n43_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len9 : 62 = n43_d9.length := by decide +kernel
def n43_d10 := [[ES,GY,II,JK,KZ,ME]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l10 : LevelN true n43_T 10 n43_d10 :=
  levelStep_fast (nl := 62) (nx := n43_x9) (hintWords 512 56 [0x8a44e25118843e1d0d8642e15098441e0d058240e0501803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd,0x235198c45e2d15]) n43_cfg n43_l9 n43_len9 rfl (by decide +kernel)
def n43_x10 := toC16 n43_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len10 : 1 = n43_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 11 :=
  lowSearch n43_B n43_l10 (by decide +kernel)

def raw : Nat := 3746715363929277824
def wit : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n43_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 15) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n43_B n43_L h hlt
end PEqualNP.Outside.V_meta_127743__k13
theorem PEqualNP.Outside.V_meta_127743__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746715363929277824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746715363929277824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127743__k13.upper, PEqualNP.Outside.V_meta_127743__k13.lower⟩
