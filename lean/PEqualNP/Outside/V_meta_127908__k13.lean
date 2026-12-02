import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127908__k13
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

def A : Nat := 0x30303030
def B : Nat := 0x33003300
def C : Nat := 0xaaaaaaaa
def D : Nat := 0xcccccccc
def E : Nat := 0xeeeeeeee
def F : Nat := 0xf000f000
def G : Nat := 0xf0f0f0f0
def H : Nat := 0xfcfcfcfc
def I : Nat := 0xff000000
def J : Nat := 0xff00ff00
def K : Nat := 0xffcccccc
def L : Nat := 0xf0f00000f0f0
def M : Nat := 0xfccc0000fccc
def N : Nat := 0xfcfc0000fcfc
def O : Nat := 0xff000000ff00
def P : Nat := 0xfff00000fff0
def Q : Nat := 0x30003000300030
def R : Nat := 0x30303000303030
def S : Nat := 0x33003300000000
def T : Nat := 0xaa00aa00aa00aa
def U : Nat := 0xcc00cc00cc00cc
def V : Nat := 0xcc00cc54fc54fc
def X : Nat := 0xcccccc00cccccc
def Y : Nat := 0xccccccf0fcfcfc
def Z : Nat := 0xf000f000f000f0
def AA : Nat := 0xf0f0f000f0f0f0
def AB : Nat := 0xfcfcfc00a8a8a8
def AC : Nat := 0xfcfcfc00fcfcfc
def AD : Nat := 0xff000000ff0000
def AE : Nat := 0xff00cc00ff00cc
def AF : Nat := 0xff00ff00aa00aa
def AG : Nat := 0xff00ff44cc44cc
def AH : Nat := 0xffffff00aaaaaa
def AI : Nat := 0xffffff00cceecc
def AJ : Nat := 0xffffff44cccccc
def AK : Nat := 0xffffff44cceecc
def AL : Nat := 0xa0a0a0a0a0a0a0a
def AM : Nat := 0xc0c0c0c0c0c0c0c
def AN : Nat := 0xcae0cae0cae0cae
def AO : Nat := 0xccc0ccc0ccc0ccc
def AP : Nat := 0xf0000000f000000
def AQ : Nat := 0xf000f000a000a00
def AR : Nat := 0xf000f000f000f00
def AS : Nat := 0xf000f005f005f00
def AT : Nat := 0xf000f00cf00cf00
def AU : Nat := 0xf0a0f0a0f0a0f0a
def AV : Nat := 0xf0f00000f0f0000
def AW : Nat := 0xf0f0f0f0a0a0a0a
def AX : Nat := 0xfccffcc0fccffcc
def AY : Nat := 0xfff00000fff0000
def AZ : Nat := 0x1010101010101010
def BA : Nat := 0x2222222222222222
def BB : Nat := 0x3000000030000000
def BC : Nat := 0x3000300030003000
def BD : Nat := 0x3030000030300000
def BE : Nat := 0x3030303030303030
def BF : Nat := 0x3030303070707070
def BG : Nat := 0x3030f0f03030f0f0
def BH : Nat := 0x30f030f030f030f0
def BI : Nat := 0x30f0f0f030f0f0f0
def BJ : Nat := 0x30ff000030ff0000
def BK : Nat := 0x30ff303030ff3030
def BL : Nat := 0x3232323232323232
def BM : Nat := 0x3300000033000000
def BN : Nat := 0x3300330022002200
def BO : Nat := 0x3300330032303230
def BP : Nat := 0x3300330033003300
def BQ : Nat := 0x3300330066446644
def BR : Nat := 0x3300330077007700
def BS : Nat := 0x3300ff003300ff00
def BT : Nat := 0x3322332233223322
def BU : Nat := 0x3330333032303230
def BV : Nat := 0x3330333033303330
def BW : Nat := 0x3333000033330000
def BX : Nat := 0x3333333322002200
def BY : Nat := 0x3333333322222222
def BZ : Nat := 0x3333333333000000
def CA : Nat := 0x3333333333003300
def CB : Nat := 0x3333333366446644
def CC : Nat := 0x33ffffff22aaaaaa
def CD : Nat := 0x3f003f003f003f00
def CE : Nat := 0x4444444444444444
def CF : Nat := 0x4c4c4c4c4c4c4c4c
def CG : Nat := 0x4f004f004f004f00
def CH : Nat := 0x5050505050505050
def CI : Nat := 0x5454545454545454
def CJ : Nat := 0x5500000055000000
def CK : Nat := 0x5500550055005500
def CL : Nat := 0x5544554455445544
def CM : Nat := 0x5555550055555500
def CN : Nat := 0x7770777077707770
def CO : Nat := 0x8888888888888888
def CP : Nat := 0x888a888a888a888a
def CQ : Nat := 0x88aa88aa88aa88aa
def CR : Nat := 0xa0a0a0a0a0a0a0a0
def CS : Nat := 0xa0aaa0aaa0aaa0aa
def CT : Nat := 0xa2a2a2a2a2a2a2a2
def CU : Nat := 0xa8a8a8a8a8a8a8a8
def CV : Nat := 0xaa00aa00aa00aa00
def CW : Nat := 0xaaa0aaa0aaa0aaa0
def CX : Nat := 0xaaaaaaaaaaaaaaaa
def CY : Nat := 0xaabaaabaaabaaaba
def CZ : Nat := 0xaabababaaabababa
def DA : Nat := 0xb0b0b0b0b0b0b0b0
def DB : Nat := 0xbabababababababa
def DC : Nat := 0xbb00bb00bb00bb00
def DD : Nat := 0xc0c0c0c0c0c0c0c0
def DE : Nat := 0xc0f0c0f0c0f0c0f0
def DF : Nat := 0xcc000000cc000000
def DG : Nat := 0xcc00cc00cc00cc00
def DH : Nat := 0xcc00cc00fc00fc00
def DI : Nat := 0xcc00cc00fcf0fcf0
def DJ : Nat := 0xccc0ccc0ccc0ccc0
def DK : Nat := 0xcccc0000cccc0000
def DL : Nat := 0xcccccccc0c0c0c0c
def DM : Nat := 0xcccccccc88888888
def DN : Nat := 0xcccccccca8a8a8a8
def DO : Nat := 0xcccccccccccccccc
def DP : Nat := 0xccccccccf8f8f8f8
def DQ : Nat := 0xccccccccfcccfccc
def DR : Nat := 0xccccccccfcfcfcfc
def DS : Nat := 0xccccccccffcccccc
def DT : Nat := 0xccfcccfcccfcccfc
def DU : Nat := 0xccff0000ccff0000
def DV : Nat := 0xccffccccccffcccc
def DW : Nat := 0xccffccff88aa88aa
def DX : Nat := 0xccffffff88aaaaaa
def DY : Nat := 0xccffffffcceeeeee
def DZ : Nat := 0xcf000000cf000000
def EA : Nat := 0xcf00cf00cf00cf00
def EB : Nat := 0xcf00ff00cf00ff00
def EC : Nat := 0xcfc0cfc0cfc0cfc0
def ED : Nat := 0xcfcccccccfcccccc
def EE : Nat := 0xcfcccfcc8a888a88
def EF : Nat := 0xcfcccfcccecccecc
def EG : Nat := 0xcfcccfcccfcccfcc
def EH : Nat := 0xcfcccfccdfccdfcc
def EI : Nat := 0xcfcf0000cfcf0000
def EJ : Nat := 0xdcdcdcdcdcdcdcdc
def EK : Nat := 0xddccccccddcccccc
def EL : Nat := 0xe0e0e0e0e0e0e0e0
def EM : Nat := 0xeaeaeaeaeaeaeaea
def EN : Nat := 0xee00ee00ee00ee00
def EO : Nat := 0xeeaaaaaaeeaaaaaa
def EP : Nat := 0xeecceecceecceecc
def EQ : Nat := 0xeeeeeeeeeeeeeeee
def ER : Nat := 0xef00ef00ef00ef00
def ES : Nat := 0xf0000000f0000000
def ET : Nat := 0xf000f000f000f000
def EU : Nat := 0xf000f0f0f000f0f0
def EV : Nat := 0xf0303030f0303030
def EW : Nat := 0xf030f030f030f030
def EX : Nat := 0xf0a0f0a0f0a0f0a0
def EY : Nat := 0xf0c0c0c0f0c0c0c0
def EZ : Nat := 0xf0c0f0c0f0c0f0c0
def FA : Nat := 0xf0f00000f0f00000
def FB : Nat := 0xf0f0f0f030303030
def FC : Nat := 0xf0f0f0f0a0a0a0a0
def FD : Nat := 0xf0f0f0f0c0c0c0c0
def FE : Nat := 0xf0f0f0f0f0000000
def FF : Nat := 0xf0f0f0f0f000f000
def FG : Nat := 0xf0f0f0f0f0f0f0f0
def FH : Nat := 0xf0fff0ffa0aaa0aa
def FI : Nat := 0xf0fffffff0fafafa
def FJ : Nat := 0xf2f2f2f2f2f2f2f2
def FK : Nat := 0xf3f0f3f0f3f0f3f0
def FL : Nat := 0xf8f8f8f8f8f8f8f8
def FM : Nat := 0xfaf0faf0faf0faf0
def FN : Nat := 0xfafafafafafafafa
def FO : Nat := 0xfc000000b8301030
def FP : Nat := 0xfc000000fc000000
def FQ : Nat := 0xfc000000fc301030
def FR : Nat := 0xfc000000fc545454
def FS : Nat := 0xfc00fc00fc00fc00
def FT : Nat := 0xfccc0000fccc0000
def FU : Nat := 0xfcccccccfccccccc
def FV : Nat := 0xfcccfcccfcccfccc
def FW : Nat := 0xfcccfcccfcfcfcfc
def FX : Nat := 0xfcecfcecfcecfcec
def FY : Nat := 0xfcf0fcf0fcf0fcf0
def FZ : Nat := 0xfcfcfcfcecececec
def GA : Nat := 0xfcfcfcfcfccccccc
def GB : Nat := 0xfcfcfcfcfcccfccc
def GC : Nat := 0xfcfcfcfcfcfcfcfc
def GD : Nat := 0xff000000aa000000
def GE : Nat := 0xff000000ff000000
def GF : Nat := 0xff000000fff0f0f0
def GG : Nat := 0xff00ff000f000f00
def GH : Nat := 0xff00ff0033003300
def GI : Nat := 0xff00ff00aa00aa00
def GJ : Nat := 0xff00ff00cc00cc00
def GK : Nat := 0xff00ff00cf00cf00
def GM : Nat := 0xff00ff00faf0faf0
def GN : Nat := 0xff00ff00ff00ff00
def GO : Nat := 0xff00fff0ff00fff0
def GP : Nat := 0xff0f0000ff0f0000
def GQ : Nat := 0xff300000ff300000
def GR : Nat := 0xff303030ff303030
def GS : Nat := 0xff30ff30ff30ff30
def GT : Nat := 0xff330000ff330000
def GU : Nat := 0xff330033aa000000
def GV : Nat := 0xffaa0000ffaa0000
def GW : Nat := 0xffaaaaaaffaaaaaa
def GX : Nat := 0xffaaffaaffaaffaa
def GY : Nat := 0xffb0b0b0ffb0b0b0
def GZ : Nat := 0xffcc0000eecc0000
def HA : Nat := 0xffcc0000ffcc0000
def HB : Nat := 0xffccccccaa888888
def HC : Nat := 0xffcccccceecccccc
def HD : Nat := 0xffccccccffcccccc
def HE : Nat := 0xffccffccaa88aa88
def HF : Nat := 0xffccffcccfcccfcc
def HG : Nat := 0xffccffcceecceecc
def HH : Nat := 0xffccffccfefcfefc
def HI : Nat := 0xffccffccffccffcc
def HJ : Nat := 0xffcf0000ffcf0000
def HK : Nat := 0xfff00000faf00000
def HL : Nat := 0xfff00000fff00000
def HM : Nat := 0xfff0ccc0fff0ccc0
def HN : Nat := 0xfff0f0f0ff303030
def HO : Nat := 0xfff0f0f0fff0f0f0
def HP : Nat := 0xfff0ff00fff0ff00
def HQ : Nat := 0xfff0fff0faf0faf0
def HR : Nat := 0xfff0fff0fff0fff0
def HS : Nat := 0xffff0000aaaa0000
def HT : Nat := 0xffff0000ff000000
def HU : Nat := 0xffff0000ffff0000
def HV : Nat := 0xffff3030ffff3030
def HW : Nat := 0xffffccccffffcccc
def HX : Nat := 0xffffcfc0ffffcfc0
def HY : Nat := 0xfffff0f0fffff0f0
def HZ : Nat := 0xffffff00ffffff00
def IA : Nat := 0xffffffff00000000
def IB : Nat := 0xffffffff00cccccc
def IC : Nat := 0xffffffff30303030
def ID : Nat := 0xffffffff33000000
def IE : Nat := 0xffffffff33003300
def IF : Nat := 0xffffffff44444444
def IG : Nat := 0xffffffff55000000
def IH : Nat := 0xffffffffaa000000
def II : Nat := 0xffffffffaa00aa00
def IJ : Nat := 0xffffffffaaaaaaaa
def IK : Nat := 0xffffffffc0c0c0c0
def IL : Nat := 0xffffffffcc000000
def IM : Nat := 0xffffffffcc00cc00
def IN : Nat := 0xffffffffcccccccc
def IO : Nat := 0xffffffffeeaaaaaa
def IP : Nat := 0xffffffffeecceecc
def IQ : Nat := 0xfffffffff0000000
def IR : Nat := 0xfffffffff000f000
def IS : Nat := 0xffffffffff000000
def IT : Nat := 0xffffffffff00ff00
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
def n0_d1 := [[CT,DO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[CR,CX,DO],[AL,CX,DO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [1]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[CX,DO,FG]]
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
def n1_T : Nat := 0x2e2e2e2e2e2e2e2e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,32]
def n1_QM : List Nat := [1,16,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d2 := [[CX,DO,FG]]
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
def n2_d1 := [[CX,DA],[EM,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 2 = n2_d1.length := by decide +kernel
def n2_d2 := [[CX,EQ,FG],[CE,CX,FG],[CX,DD,FG],[BE,CX,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 2) (nx := n2_x1) (hintWords 2 512 [2]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 4 = n2_d2.length := by decide +kernel
def n2_d3 := [[CX,DO,FG]]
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
def n3_T : Nat := 0x1afa1afa1afa1afa
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n3_s0
  · exact n3_s1
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n3_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,1,2,3]
def n3_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0x2828282828282828
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,32]
def n4_QM : List Nat := [1,2,4,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 63 2 6 64 65 0xfff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[CO,CR],[AL,BA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2 := [[CO,CX,FG],[AL,CX,DO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 512 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 2 = n4_d2.length := by decide +kernel
def n4_d3 := [[CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 2) (nx := n4_x2) (hintWords 4 256 [0x6c]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x28a828a828a828a8
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n5_B n0_B n0_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,32,0x80,0x800,0x2000]
def n5_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3,4]
def n5_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0xbcbcbcbcbcbcbcbc
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,16,32,0x80]
def n6_QM : List Nat := [1,2,64]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d1 := [[CF,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1 : LevelN true n6_T 1 n6_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2 := [[CO,DO,FG],[CE,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 512 [1]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3 := [[CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 256 [0xe4]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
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
def n7_d2 := [[CX,DO,FG]]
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
def n8_T : Nat := 0x8bf08bf08bf08bf0
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n8_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n8_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s2 : SliceProp true n8_R n8_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n8_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s3 : SliceProp true n8_R n8_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n8_B n1_B n1_L (by decide +kernel)
def n8_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n8_s0
  · exact n8_s1
  · exact n8_s2
  · exact n8_s3
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n8_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,2,1,3,8,9,6,7,4,5]
def n8_d3 := [[CX,DO,FY,GN],[BH,CX,DO,GN],[CX,DG,FY,GN],[BH,CX,DG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x9898]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 4 = n8_d3.length := by decide +kernel
def n8_d4 := [[CX,DD,DO,FG,GN],[AM,CX,DO,FG,GN],[CX,DG,DO,FG,GN],[CX,DG,FG,GN],[BP,CX,FG,GN],[CX,DO,ET,FG,GN],[AR,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 4) (nx := n8_x3) (hintWords 16 128 [0x11100000dc11760ba763254]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 7 = n8_d4.length := by decide +kernel
def n8_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l5 : LevelN true n8_T 5 n8_d5 :=
  levelStep_fast (nl := 7) (nx := n8_x4) (hintWords 32 102 [0x2010bdc0081ac02c0a18821108421086200042]) n8_cfg n8_l4 n8_len4 rfl (by decide +kernel)
def n8_x5 := toC16 n8_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len5 : 1 = n8_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 6 :=
  lowSearch n8_B n8_l5 (by decide +kernel)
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
def n9_d1 := [[DO,EL],[EJ,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1 : LevelN true n9_T 1 n9_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 2 = n9_d1.length := by decide +kernel
def n9_d2 := [[DO,EQ,FG],[BA,DO,FG],[CR,DO,FG],[CH,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2 : LevelN true n9_T 2 n9_d2 :=
  levelStep_fast (nl := 2) (nx := n9_x1) (hintWords 2 512 [2]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 4 = n9_d2.length := by decide +kernel
def n9_d3 := [[CX,DO,FG]]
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
def n10_T : Nat := 0x2acc2acc2acc2acc
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n10_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n10_B n7_B n7_L (by decide +kernel)
def n10_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n10_s0
  · exact n10_s1
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,64,0x80,0x200,0x800,0x2000]
def n10_QM : List Nat := [1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,1,2,3]
def n10_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xc854]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)
def n11_T : Nat := 0x9898989898989898
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,16,0x80]
def n11_QM : List Nat := [1,2,4,32,64]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 31 3 5 32 0x421 0x7fff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[BL,CX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 1 = n11_d1.length := by decide +kernel
def n11_d2 := [[CX,DO,FN],[BE,CX,DO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 512 [0]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 2 = n11_d2.length := by decide +kernel
def n11_d3 := [[CX,DO,FG]]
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
def n12_T : Nat := 0x606060606060606
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4]
def n12_QM : List Nat := [1,8,16,32,64,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 63 2 6 64 65 0xfff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[FN,GC],[AL,AM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 2 = n12_d1.length := by decide +kernel
def n12_d2 := [[CX,FG,GC],[AL,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 2) (nx := n12_x1) (hintWords 2 512 [2]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3 := [[CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 2) (nx := n12_x2) (hintWords 4 256 [0xc6]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x6ae06ae06ae06ae
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n13_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n13_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s2 : SliceProp true n13_R n13_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n13_B n12_B n12_L (by decide +kernel)
def n13_Z : List SliceD := [(0xcccc,3,[3,2,0],true),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n13_s0
  · exact n13_s1
  · exact n13_s2
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[]),(1,[]),(2,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,32,0x80,0x200,0x400]
def n13_QM : List Nat := [1,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [3,4,2,0,1]
def n13_d3 := [[CX,DO,FL,GN],[CX,DC,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 2 = n13_d3.length := by decide +kernel
def n13_d4 := [[CO,CX,DO,FG,GN],[CE,CX,DO,FG,GN],[CV,CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4 : LevelN true n13_T 4 n13_d4 :=
  levelStep_fast (nl := 2) (nx := n13_x3) (hintWords 8 170 [0xcd1d]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 3 = n13_d4.length := by decide +kernel
def n13_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5 : LevelN true n13_T 5 n13_d5 :=
  levelStep_fast (nl := 3) (nx := n13_x4) (hintWords 8 170 [0x6db5144db4e493c6dbc95]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_x5 := toC16 n13_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len5 : 1 = n13_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 :=
  lowSearch n13_B n13_l5 (by decide +kernel)
def n14_T : Nat := 0xaad8aad8aad8aad8
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n14_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n14_B n7_B n7_L (by decide +kernel)
def n14_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xff,3,[1,2,0],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n14_s0
  · exact n14_s1
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(1,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n14_QM : List Nat := [1,2,4,32,0x100,0x400,0x1000,0x4000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [3,0,1,2]
def n14_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 1 = n14_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 :=
  lowSearch n14_B n14_l4 (by decide +kernel)
def n15_T : Nat := 0x6a406a406a406a4
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n15_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n15_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xcccc,4,[3,0,2],true) :=
  mkSlice (w := 2) n15_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xf0f,4,[3,1,0],false) :=
  mkSlice (w := 0) n15_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s4 : SliceProp true n15_R n15_T (0xff,4,[0,2,1],false) :=
  mkSlice (w := 0) n15_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s5 : SliceProp true n15_R n15_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n12_B n12_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[3,0,2],true),(0xf0f,4,[3,1,0],false),(0xff,4,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
  · exact n15_s4
  · exact n15_s5
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(5,[(1,1,2)]),(5,[(2,1,2)]),(0,[]),(4,[]),(2,[]),(3,[]),(1,[]),(5,[(2,0,2)]),(5,[(1,0,2)]),(3,[(3,0,2)]),(1,[(2,0,2),(2,0,1)]),(5,[(2,0,2),(2,1,2)]),(1,[(2,0,1),(2,0,2)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(3,[(0,0,2)]),(2,[(0,0,1)]),(4,[(1,1,2)]),(0,[(1,0,1)]),(4,[(3,1,2)]),(1,[(0,0,2)]),(2,[(3,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1),(2,2,3)]),(3,[(3,0,2),(1,1,3)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[2,5,7,9,10],[0,1,3,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,32,0x80,0x200,0x400]
def n15_QM : List Nat := [1,2,8,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 26 26 2047 5 11 2048 0x100200400801 0x7fffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [3,0,4,15,6,5,2,1,18,20,8,7,10,19,12,17,14,22,24,21,23,13,25,9,11,16]
def n15_d2 := [[AL,AN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 1 = n15_d2.length := by decide +kernel
def n15_d3 := [[T,AL,AM],[AN,CX,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 1) (nx := n15_x2) (hintWords 32 102 [0x359c630c669ac]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 2 = n15_d3.length := by decide +kernel
def n15_d4 := [[T,AL,DO,FG],[AL,AM,CX,GN],[CV,CX,FG,GC],[AM,CV,CX,FG],[T,CX,FG,GC],[T,AM,CX,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 2) (nx := n15_x3) (hintWords 32 102 [0xd29ef786d41085bb8ac254c21905ef10a51a56349c6520874c7b1ee739ef315fa52d4a48d0842108]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 6 = n15_d4.length := by decide +kernel
def n15_d5 := [[AL,CX,DO,FG,GN],[CV,CX,DO,FG],[T,CX,DO,FG],[CX,FG,GC,GN],[AM,CX,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 6) (nx := n15_x4) (hintWords 32 102 [0x252086453165e087929966599a66b7efeb287a18c6318c63000000000000080047b5e460318c6318c64210842108000366718da40d0318c662000418ce529c66,0xa0854a7c42ed1fb33cc63d047150a529def3c821]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 5 = n15_d5.length := by decide +kernel
def n15_d6 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6 : LevelN true n15_T 6 n15_d6 :=
  levelStep_fast (nl := 5) (nx := n15_x5) (hintWords 32 102 [0x20004200042f8fd2989c003641e86619467]) n15_cfg n15_l5 n15_len5 rfl (by decide +kernel)
def n15_x6 := toC16 n15_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len6 : 1 = n15_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 :=
  lowSearch n15_B n15_l6 (by decide +kernel)
def n16_T : Nat := 0x1e1e1e1e1e1e1e1e
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,16]
def n16_QM : List Nat := [1,32,64,0x80]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 15 4 4 16 0x1111 0xffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := []
def n16_d1 := [[EQ,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1 : LevelN true n16_T 1 n16_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 1 = n16_d1.length := by decide +kernel
def n16_d2 := [[CX,EQ,FG],[EQ,FG],[BA,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2 : LevelN true n16_T 2 n16_d2 :=
  levelStep_fast (nl := 1) (nx := n16_x1) (hintWords 2 512 [0]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 3 = n16_d2.length := by decide +kernel
def n16_d3 := [[CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 3) (nx := n16_x2) (hintWords 8 170 [0x5458]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0x1efe1efe1efe1efe
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n0_B n0_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n17_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,1,2]
def n17_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)
def n18_T : Nat := 0x1aba1aba1aba1aba
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n18_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n18_B n7_B n7_L (by decide +kernel)
def n18_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n18_s0
  · exact n18_s1
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n18_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [3,0,1,2]
def n18_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0x88b888b888b888b8
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n19_B n1_B n1_L (by decide +kernel)
def n19_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n19_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0]
def n19_d3 := [[CX,DO,FG,GN]]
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
def n20_T : Nat := 0x3dc03dc03dc03dc
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n20_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n20_B n2_B n2_L (by decide +kernel)
def n20_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,1,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,16,64,0x80,0x100,0x200]
def n20_QM : List Nat := [1,2,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,1,2,4,3,5]
def n20_d3 := [[CX,FG,FV,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
def n20_d4 := [[CX,DO,ET,FG,GN],[CX,DO,FG,GN,HR],[Z,CX,DO,FG,GN],[AR,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 1) (nx := n20_x3) (hintWords 8 170 [0xa80411cd0]) n20_cfg n20_l3 n20_len3 rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 4 = n20_d4.length := by decide +kernel
def n20_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5 : LevelN true n20_T 5 n20_d5 :=
  levelStep_fast (nl := 4) (nx := n20_x4) (hintWords 16 128 [0x98761111111111020000000020010000]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)
def n21_T : Nat := 0x3dcffdc03dcffdc
def n21_R : List Nat := [0,1,2,3,4]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n21_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n21_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0x33333333,5,[3,0,2,4],false) :=
  mkSlice (w := 0) n21_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n21_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s4 : SliceProp true n21_R n21_T (0xf0f0f0f0,4,[4,3,0,1],true) :=
  mkSlice (w := 4) n21_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s5 : SliceProp true n21_R n21_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n21_B n20_B n20_L (by decide +kernel)
def n21_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[3,0,2,4],false),(0x5050505,4,[1,3,4],false),(0xf0f0f0f0,4,[4,3,0,1],true),(0xffff0000,6,[0,1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
  · exact n21_s4
  · exact n21_s5
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(3,[]),(5,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,4,6,7,8,9,10,11,12,13,14,15,18,19,20,22,23,24,25],[0,1,5,16,17,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000]
def n21_QM : List Nat := [1,2,32,0x10000,0x20000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 6 6 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,3,1,5,4,2]
def n21_d6 := [[CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l6 : LevelN true n21_T 6 n21_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2db6d30c30c6db6db6cb2c0000080409000080]) n21_cfg (LevelN_nil true n21_T 5) rfl rfl (by decide +kernel)
def n21_x6 := toC16 n21_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len6 : 1 = n21_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 7 :=
  lowSearch n21_B n21_l6 (by decide +kernel)
def n22_T : Nat := 0x6a6a6a6a6a6a6a6a
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,32,64]
def n22_QM : List Nat := [1,4,16,0x80]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 15 4 4 16 0x1111 0xffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := []
def n22_d1 := [[CX,DD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l1 : LevelN true n22_T 1 n22_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n22_cfg (LevelN_nil true n22_T 0) rfl rfl (by decide +kernel)
def n22_x1 := toC16 n22_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len1 : 1 = n22_d1.length := by decide +kernel
def n22_d2 := [[CX,DD,DO],[CX,DD],[AM,CX,DO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2 : LevelN true n22_T 2 n22_d2 :=
  levelStep_fast (nl := 1) (nx := n22_x1) (hintWords 2 512 [0]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 3 = n22_d2.length := by decide +kernel
def n22_d3 := [[CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 3) (nx := n22_x2) (hintWords 8 170 [0x5458]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)
def n23_T : Nat := 0x6aea6aea6aea6aea
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n0_B n0_L (by decide +kernel)
def n23_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n23_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3,4]
def n23_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0xa8cca8cca8cca8cc
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := []
def n24_d3 := [[CX,DO,FG,GN]]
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
def n25_T : Nat := 0xaaecaaecaaecaaec
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n25_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := []
def n25_d3 := [[CX,DO,FG,GN]]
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
def n26_T : Nat := 0x7a807a807a807a8
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n26_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n26_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s3 : SliceProp true n26_R n26_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n26_B n22_B n22_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n26_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1,3,2]
def n26_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5 : LevelN true n26_T 5 n26_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff002005555004]) n26_cfg (LevelN_nil true n26_T 4) rfl rfl (by decide +kernel)
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)
def n27_T : Nat := 0xee00ee00ee00ee0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n27_B n4_B n4_L (by decide +kernel)
def n27_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [32,64,0x80,0x200,0x400,0x800]
def n27_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0]
def n27_d4 := [[CX,DO,FG,GN]]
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
def n28_T : Nat := 0xee0eee00ee0eee0
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,13,29)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n28_B n5_B n5_L (by decide +kernel)
def n28_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[5,6,7,9,10,11,13,14,15,21,22,23,25,26,27],[0,1,2,3,4,8,12,16,17,18,19,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n28_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 5 5 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,3,4]
def n28_d5 := [[CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x246024602460246
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n29_B n2_B n2_L (by decide +kernel)
def n29_Z : List SliceD := [(0xf0f,4,[0,3,1],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,64,0x200]
def n29_QM : List Nat := [1,8,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,3,4]
def n29_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0xabecabecabecabec
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n30_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n30_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n30_B n6_B n6_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,3,5,6,7,8,9,11,13,15],[0,1,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n30_QM : List Nat := [1,2,16,0x400,0x1000,0x4000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [1,0,2,3]
def n30_d3 := [[CI,DO,GC,GN],[CX,GC,GN,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 2 = n30_d3.length := by decide +kernel
def n30_d4 := [[CX,DO,GC,GN],[CX,DO,FG,GN,HI],[BP,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 2) (nx := n30_x3) (hintWords 8 170 [0x51508c3]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 3 = n30_d4.length := by decide +kernel
def n30_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 3) (nx := n30_x4) (hintWords 8 170 [0x124b0a12110249249048]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 1 = n30_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 :=
  lowSearch n30_B n30_l5 (by decide +kernel)
def n31_T : Nat := 0xaaacaaacaaacaaac
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n31_B n7_B n7_L (by decide +kernel)
def n31_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def n31_QM : List Nat := [1,2,16,64,0x100,0x400,0x1000,0x4000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0]
def n31_d3 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)
def n32_T : Nat := 0x88f088f088f088f0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n7_B n7_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n32_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0]
def n32_d3 := [[CX,DO,FG,GN]]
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
def n33_T : Nat := 0x888fb8b0888fb8b0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x55555555,5,[2,4,1,3],false) :=
  mkSlice (w := 0) n33_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n33_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n33_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xcccccccc,4,[0,4,2,3],false) :=
  mkSlice (w := 2) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s5 : SliceProp true n33_R n33_T (0xf000f0,3,[4,1,0],true) :=
  mkSlice (w := 4) n33_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s6 : SliceProp true n33_R n33_T (0xff00ff,6,[0,1,4,2],false) :=
  mkSlice (w := 0) n33_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s7 : SliceProp true n33_R n33_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n33_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s8 : SliceProp true n33_R n33_T (0xffff,4,[0,2,3,1],false) :=
  mkSlice (w := 0) n33_B n24_B n24_L (by decide +kernel)
def n33_Z : List SliceD := [(0x55555555,5,[2,4,1,3],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,4,[0,4,2,3],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xf000f0,3,[4,1,0],true),(0xff00ff,6,[0,1,4,2],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[0,2,3,1],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
  · exact n33_s5
  · exact n33_s6
  · exact n33_s7
  · exact n33_s8
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(0,[]),(2,[]),(5,[]),(7,[]),(8,[]),(6,[]),(0,[(2,0,2)]),(4,[(0,0,1)]),(6,[(3,1,3),(0,0,1)]),(3,[(1,2,3)]),(0,[(1,0,3),(2,0,2)]),(6,[(0,0,1),(0,1,3)]),(0,[(2,0,2),(1,0,3)]),(0,[(1,1,2)]),(6,[(0,0,1),(1,1,2)]),(0,[(3,1,2)]),(6,[(0,0,1)]),(0,[(1,0,3)]),(2,[(1,0,1)]),(0,[(3,0,3)]),(1,[]),(6,[(3,1,3)]),(6,[(0,1,3)]),(1,[(3,0,1),(1,1,2)]),(1,[(1,1,2)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(7,[(2,2,3)]),(1,[(1,1,2),(3,0,4)]),(1,[(1,1,2),(1,1,3)]),(6,[(0,2,3)]),(1,[(2,1,3),(1,1,2)]),(1,[(0,1,3)]),(1,[(0,1,3),(1,2,4)]),(1,[(1,1,3)]),(1,[(2,1,3),(1,2,4)]),(1,[(2,1,3)]),(6,[(3,2,3)]),(1,[(3,1,3)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[4,5,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,2,3,6,8,9,10,14,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [16,32,0x80,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n33_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x4000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 41 41 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,4,1,11,2,5,3,20,7,19,6,22,18,9,26,29,16,27,39,14,8,15,30,32,33,28,12,13,10,17,21]
def n33_d1 := [[CN,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l1 : LevelN true n33_T 1 n33_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n33_cfg (LevelN_nil true n33_T 0) rfl rfl (by decide +kernel)
def n33_x1 := toC16 n33_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len1 : 1 = n33_d1.length := by decide +kernel
def n33_d2 := [[CN,EC,HU],[CO,HM,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2 : LevelN true n33_T 2 n33_d2 :=
  levelStep_fast (nl := 1) (nx := n33_x1) (hintWords 64 85 [41]) n33_cfg n33_l1 n33_len1 rfl (by decide +kernel)
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 2 = n33_d2.length := by decide +kernel
def n33_d3 := [[CO,HR,HU,HV],[BE,CN,HR,HU],[CO,HR,HW,HY],[CO,FG,HM,HU],[CX,DO,HM,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 2) (nx := n33_x2) (hintWords 64 85 [0xaaaaa9]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 5 = n33_d3.length := by decide +kernel
def n33_d4 := [[CO,FG,GN,HU,HV],[BE,CO,HR,HU],[CO,FG,HR,HU,HW],[CO,FG,GN,HW,HY],[AV,CO,FG,GN,HW],[CN,DO,FG,HR,HU],[BV,CO,FG,HR,HU],[CO,DO,HR,HU,HY],[L,CO,DO,HR,HU],[CO,DO,FG,HP,HU],[CO,DO,FG,GO,HU],[N,CX,DO,HR,HU],[CX,DO,HR,HU,HV],[CX,DO,HR,HW,HY],[CX,DO,FG,HM,HU],[BW,CX,DO,HR,HY],[L,CW,DO,HR,HU],[CW,DO,FG,HL,HU],[L,CX,DJ,HR,HU],[CX,DJ,FG,HL,HU],[BV,CP,FG,HR,HU],[L,BV,CX,HR,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 5) (nx := n33_x3) (hintWords 64 85 [0x2c411d11db4bb2dae92cbacb52a26bb0baea38ba4d2cc2e9]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 22 = n33_d4.length := by decide +kernel
def n33_d5 := [[BE,CO,FG,GN,HU],[CO,FG,GN,HU,HW],[CO,DO,FG,HR,HU],[CO,DO,FA,FG,GN,HU],[CO,DO,FG,GN,HU,HY],[L,CO,DO,FG,GN,HU],[AV,CO,DO,FG,GN,HU],[CX,DO,GC,HR,HU],[N,CX,DO,FG,GN,HU],[CX,DO,FG,GS,HU],[CX,DO,FG,GN,HU,HV],[BE,CX,DO,HR,HU],[CX,DO,FG,HR,HU,HW],[CX,DO,FG,GN,HW,HY],[AV,CX,DO,FG,GN,HW],[AE,CX,DO,FG,HU],[BW,CX,DO,FG,HR,HU],[BW,CX,DO,FG,GN,HY],[CW,DO,FG,HR,HU],[CX,DJ,FG,HR,HU],[BV,CX,DO,FG,HR,HU],[BV,CX,FG,HR,HU],[CX,DO,HR,HU,HY],[L,CX,DO,HR,HU],[CX,DO,FG,HL,HR,HU],[P,CX,DO,FG,HR,HU],[CX,DO,FG,HP,HU],[CX,DO,FG,GO,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5 : LevelN true n33_T 5 n33_d5 :=
  levelStep_fast (nl := 22) (nx := n33_x4) (hintWords 64 85 [0x35a41040140034d0b2c42c42cb1042cb2cbb430314b3009c000ec4b20c0c7049552bbd4a892cb26e4d34d44c044001040026db10ac03c926a289029000240200,0x51542cbf5e50b2debcb2d3685f3b105114505514105154505eb91051051541054d44f8e0111368000512d076b05dcb2f6693acb51950b2ea2ce2f560b2cb2cb,0x1065cc1181063c8410110113ce9d77eee1e61c4406004b2c104410410b2f8d8410411fc3e105105]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 28 = n33_d5.length := by decide +kernel
def n33_d6 := [[CO,DO,FG,GN,HU],[CX,DO,FG,GC,GN,HU],[BE,CX,DO,FG,GN,HU],[CX,DO,FG,GN,HU,HW],[BW,CX,DO,FG,GN,HU],[CX,DO,FG,HR,HU],[CX,DO,FA,FG,GN,HU],[CX,DO,FG,GN,HU,HY],[L,CX,DO,FG,GN,HU],[AV,CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6 : LevelN true n33_T 6 n33_d6 :=
  levelStep_fast (nl := 28) (nx := n33_x5) (hintZip n33_h 354 (hintWords 32 102 [0x14503e040400f940010000210005980007c0a01401087e1080200000202c06000802000c6319ffffec633ec600c6f80c0300df0180631084210842108421884,0x12e714bf48821138e93fd2acabf9fa8000000a0040500801000042000b3000037c05001000c6210005ffc7e00000a02c06000802001f05442ffc40088000001f,0x42118001104b10845094210844a1043f0840101bff58424ffd57109421082240442f9442108060084458bff2fcbf0fc5f089080fcff3ffe52fcff107e11392e,0x508220855fffc42094a1084c000481586525084210bf217fe11202217ca2]) (hintWords 128 73 [0x3750be0265d11fba6c916c344b214180fdcb57cf5e3460ed5ba72e1bb66aa9a1752cd93160bd72d58ad529])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 10 = n33_d6.length := by decide +kernel
def n33_d7 := [[CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7 : LevelN true n33_T 7 n33_d7 :=
  levelStep_fast (nl := 10) (nx := n33_x6) (hintWords 64 85 [0x1c71c7cb1c2f1c71ee1c7b43b031c31c3ac3a835825821c21c2582582583083a42]) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_x7 := toC16 n33_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len7 : 1 = n33_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 :=
  lowSearch n33_B n33_l7 (by decide +kernel)
def n34_T : Nat := 0x1e001e001e001e
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n12_B n12_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16]
def n34_QM : List Nat := [1,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,1,2,3,4]
def n34_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x11a200000]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x1eeefe001eeefe
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n35_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xf0f0f0f0,4,[4,3,0,1],true) :=
  mkSlice (w := 4) n35_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n35_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n35_B n34_B n34_L (by decide +kernel)
def n35_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xf0f0f0f0,4,[4,3,0,1],true),(0xff00ff,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,14,15,17,18,19,20],[0,8,12,16,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000]
def n35_QM : List Nat := [1,0x100,0x1000,0x10000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 6 6 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [1,2,3,0,4,5]
def n35_d6 := [[CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6 : LevelN true n35_T 6 n35_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4921860920b6d924d0236d924a012492492]) n35_cfg (LevelN_nil true n35_T 5) rfl rfl (by decide +kernel)
def n35_x6 := toC16 n35_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len6 : 1 = n35_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 7 :=
  lowSearch n35_B n35_l6 (by decide +kernel)
def n36_T : Nat := 0xeeeef3e0eeeef3e0
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n36_B n14_B n14_L (by decide +kernel)
def n36_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[5,6,7,8,9,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,10,11,16,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [32,64,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n36_QM : List Nat := [1,2,4,8,16,0x400,0x800,0x10000,0x100000,0x1000000,0x10000000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 7 7 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,1,2,3,4,5,6]
def n36_d5 := [[CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xd63440]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)
def n37_T : Nat := 0x6ac06ac06ac06ac
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n37_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n37_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n37_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n37_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s5 : SliceProp true n37_R n37_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n37_B n12_B n12_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false),(0xff00,4,[0,1,2],false)]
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
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(5,[(2,1,2)]),(0,[]),(3,[]),(1,[]),(5,[(2,0,2)]),(5,[(1,0,2)]),(3,[(2,1,2)]),(1,[(2,0,2),(2,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(5,[(2,0,2),(2,1,2)]),(5,[(1,0,2),(1,1,2)]),(3,[(0,1,2)]),(0,[(1,0,1)]),(5,[(1,1,2)]),(1,[(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(2,0,2)]),(1,[(0,0,1)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[2,3,5,7,9,10],[0,1,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,32,0x80,0x200,0x400]
def n37_QM : List Nat := [1,2,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 22 22 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [2,4,1,0,5,16,12,6,3,17,15,9,18,7,20,8,14,19,11,13,21,10]
def n37_d3 := [[T,AL,AM],[CX,FM,GC,GN],[CV,CX,FM,GC],[CU,CV,DO,FG],[CU,CV,FG,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x2709c1ce]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 5 = n37_d3.length := by decide +kernel
def n37_d4 := [[CX,DO,FG,FJ,GN],[T,AL,DO,FG],[AL,AM,CX,GN],[CX,DO,FG,FM,GN],[CV,CX,FG,GC,GN],[AM,CV,CX,FG,GN],[CV,CX,DO,EP,FG],[CV,CX,DO,FG,FM],[CV,CX,DO,FG,GC],[CV,CX,FG,GC],[AM,CV,CX,FG],[T,CX,DO,FG,GC],[T,CX,FG,GC],[T,AM,CX,FG],[CU,CX,DO,FG,GN],[CU,CX,FG,GC,GN],[CX,FG,FS,GC,GN],[CQ,CX,DO,FG,GN],[CX,DO,FG,FK,GN],[CS,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 5) (nx := n37_x3) (hintWords 32 102 [0x62006ba84215cc0564b18c8d183a0e09842118c2348318f7b06384a4c9321a842107bf118c899860817a06f8c0b705d01b358d62d8c289964a929410e701c62,1]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 20 = n37_d4.length := by decide +kernel
def n37_d5 := [[BA,CX,DO,FG,GN],[AL,CX,DO,FG,GN],[CV,CX,DO,FG,GN],[CV,CX,DO,FG],[T,CX,DO,FG],[CX,DO,FG,GC,GN],[CX,FG,GC,GN],[AM,CX,FG,GN],[BP,CX,DO,FG,GN],[AR,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5 : LevelN true n37_T 5 n37_d5 :=
  levelStep_fast (nl := 20) (nx := n37_x4) (hintWords 64 85 [0x1d01201c0010410010400010406da00100100110f0001406401820800406052c51571c41c4104105001040104182086105182104084082002042142582082102,0x100829504054101420420021424421820821850850a17840829104100821898d48a12445c41041041041010410410410440413e049f78f1041043c41041043c0,0x1000145040000040182080a40100002082182040002142a020829c21021430c53230c381b31814c1451830c614614630c1824429854511461454224517da]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 10 = n37_d5.length := by decide +kernel
def n37_d6 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 10) (nx := n37_x5) (hintWords 32 102 [0xf8425f04262f4dcd949a0873825c8525886]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)
def n38_T : Nat := 0x2cec2cec2cec2cec
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n38_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n38_B n1_B n1_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n38_s0
  · exact n38_s1
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n38_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [1,0,2,3]
def n38_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x5e50]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)
def n39_T : Nat := 0xeefaeefaeefaeefa
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n39_QM : List Nat := [1,4,0x100,0x1000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := []
def n39_d3 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)
def n40_T : Nat := 0x3e3e3e3e3e3e3e3e
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,4,8,16,32]
def n40_QM : List Nat := [1,64,0x80]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 7 5 3 8 0x1249 0x7fff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := []
def n40_d1 := [[DO,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l1 : LevelN true n40_T 1 n40_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n40_cfg (LevelN_nil true n40_T 0) rfl rfl (by decide +kernel)
def n40_x1 := toC16 n40_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len1 : 1 = n40_d1.length := by decide +kernel
def n40_d2 := [[DO,EQ,FG],[AL,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2 : LevelN true n40_T 2 n40_d2 :=
  levelStep_fast (nl := 1) (nx := n40_x1) (hintWords 2 512 [1]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 2 = n40_d2.length := by decide +kernel
def n40_d3 := [[CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3 : LevelN true n40_T 3 n40_d3 :=
  levelStep_fast (nl := 2) (nx := n40_x2) (hintWords 4 256 [0x6c]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)
def n41_T : Nat := 0x9a9a9a9a9a9a9a9a
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,16,0x80]
def n41_QM : List Nat := [1,4,32,64]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 15 4 4 16 0x1111 0xffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := []
def n41_d1 := [[BE,CX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1 : LevelN true n41_T 1 n41_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2 := [[CX,DD,FG],[CX,DO,GC],[BE,CX,DO],[BE,CX,FG],[BE,CX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2 : LevelN true n41_T 2 n41_d2 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 512 [0]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 5 = n41_d2.length := by decide +kernel
def n41_d3 := [[CX,DO,FG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 5) (nx := n41_x2) (hintWords 8 170 [0x4688]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)
def n42_T : Nat := 0xae40ae40ae40ae4
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xcccc,4,[3,2,0],true) :=
  mkSlice (w := 2) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n42_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n42_B n7_B n7_L (by decide +kernel)
def n42_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[3,2,0],true),(0xf0f,4,[0,3,1],false),(0xff,3,[2,1,0],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(3,1,2)]),(0,[(2,0,1)]),(0,[(2,0,2),(2,0,1)]),(0,[(2,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[2,5,6,7,9,11],[0,1,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,32,64,0x80,0x200,0x800]
def n42_QM : List Nat := [1,2,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,2,4,1,5,3,6,7]
def n42_d3 := [[AL,DO,GN,GX],[T,AL,DO,GN],[AU,CX,DO,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1a4]) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 3 = n42_d3.length := by decide +kernel
def n42_d4 := [[AL,CX,DO,GN],[CX,DO,FG,GN,GX],[T,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 3) (nx := n42_x3) (hintWords 16 128 [0x7923a02385498554545400]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 3 = n42_d4.length := by decide +kernel
def n42_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 3) (nx := n42_x4) (hintWords 16 128 [0x100112232100001a91080000222322]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)
def n43_T : Nat := 0xff20ff20ff20ff2
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n43_B n11_B n11_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n43_QM : List Nat := [1,4,8,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1,2,3,4]
def n43_d4 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)
def n44_T : Nat := 0xaec0aec0aec0aec
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n44_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n44_B n7_B n7_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,8,32,64,0x80,0x200,0x800]
def n44_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [1,4,0,2,3]
def n44_d3 := [[CW,DO,FG,GN],[CX,EG,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 2 = n44_d3.length := by decide +kernel
def n44_d4 := [[CX,FG,GN,HI],[CX,DO,FG,GN,HR],[AR,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 2) (nx := n44_x3) (hintWords 8 170 [0x98d8d2]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 3 = n44_d4.length := by decide +kernel
def n44_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5 : LevelN true n44_T 5 n44_d5 :=
  levelStep_fast (nl := 3) (nx := n44_x4) (hintWords 8 170 [0xe30925904809241248249]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)
def n45_T : Nat := 0x989a989a989a989a
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n45_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n45_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n11_B n11_L (by decide +kernel)
def n45_Z : List SliceD := [(0x3333,4,[2,3,0],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(2,[(1,0,2),(3,1,3)]),(2,[(1,0,2)]),(2,[(3,0,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,3,4,7,11,12,15],[0,2,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,16,0x80,0x800,0x1000,0x8000]
def n45_QM : List Nat := [1,4,32,64,0x100,0x200,0x400,0x2000,0x4000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,2,3,4,5]
def n45_d3 := [[BL,CX,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [3]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
def n45_d4 := [[CR,CX,DO,FG,GN],[CX,DO,FG,FN,GN],[AL,CX,DO,FG,GN],[CH,CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 1) (nx := n45_x3) (hintWords 8 170 [0xa80414c50]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 4 = n45_d4.length := by decide +kernel
def n45_d5 := [[CX,DO,FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 4) (nx := n45_x4) (hintWords 16 128 [0x20000010000011111100002098761111]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)
def n46_T : Nat := 0xeefe3000eefe30
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n46_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xaaaaaaaa,5,[2,1,3,4],false) :=
  mkSlice (w := 1) n46_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n46_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n46_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xf0f0f0f0,6,[4,3,1,0],true) :=
  mkSlice (w := 4) n46_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s5 : SliceProp true n46_R n46_T (0xff00ff,5,[4,0,2,1],false) :=
  mkSlice (w := 0) n46_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s6 : SliceProp true n46_R n46_T (0xffff,4,[3,2,0,1],false) :=
  mkSlice (w := 0) n46_B n25_B n25_L (by decide +kernel)
def n46_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[2,1,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,6,[4,3,1,0],true),(0xff00ff,5,[4,0,2,1],false),(0xffff,4,[3,2,0,1],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
  · exact n46_s5
  · exact n46_s6
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[(3,0,2)]),(1,[]),(5,[]),(6,[]),(4,[]),(2,[]),(0,[]),(3,[]),(1,[(2,0,3)]),(2,[(2,1,3)]),(0,[(2,1,3)]),(2,[(1,2,3)]),(0,[(1,2,3)]),(5,[(0,0,1)]),(4,[(1,0,1)]),(2,[(3,2,3)]),(4,[(2,0,1)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[4,5,9,10,11,12,13,14,15,17,18,19,21,22,23],[0,1,2,3,6,7,8,16,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [16,32,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def n46_QM : List Nat := [1,2,4,8,64,0x80,0x100,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 17 17 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [4,2,3,5,7,1,0,9,8,6,11,14,15,10,16,13,12]
def n46_d5 := [[L,CX,DO,GN,HU,HZ],[CM,DO,FG,GN,HU,HZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5 : LevelN true n46_T 5 n46_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xd08a]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 2 = n46_d5.length := by decide +kernel
def n46_d6 := [[L,CX,DO,GN,HU],[CX,DO,FG,GN,HU,HZ],[AD,CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6 : LevelN true n46_T 6 n46_d6 :=
  levelStep_fast (nl := 2) (nx := n46_x5) (hintWords 32 102 [0x431be0f7884219e03190831946f198611884310c42111c4745cb2acab70641304cc32d63044034a4604a40352060520084a5284908401ce039ce939ce741d07,0x843]) n46_cfg n46_l5 n46_len5 rfl (by decide +kernel)
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 3 = n46_d6.length := by decide +kernel
def n46_d7 := [[CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l7 : LevelN true n46_T 7 n46_d7 :=
  levelStep_fast (nl := 3) (nx := n46_x6) (hintWords 32 102 [0x262908912108411082294a5114a2290842102609846088240902529425]) n46_cfg n46_l6 n46_len6 rfl (by decide +kernel)
def n46_x7 := toC16 n46_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len7 : 1 = n46_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 8 :=
  lowSearch n46_B n46_l7 (by decide +kernel)
def n47_T : Nat := 0x3acffac03acffac
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x55555555,6,[3,1,2,4],false) :=
  mkSlice (w := 0) n47_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n47_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n47_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xcccccccc,4,[4,3,2,0],true) :=
  mkSlice (w := 2) n47_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n47_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s5 : SliceProp true n47_R n47_T (0x30303030,3,[0,3,4],false) :=
  mkSlice (w := 4) n47_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s6 : SliceProp true n47_R n47_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n47_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s7 : SliceProp true n47_R n47_T (0xffff,4,[3,0,1,2],false) :=
  mkSlice (w := 0) n47_B n39_B n39_L (by decide +kernel)
def n47_Z : List SliceD := [(0x55555555,6,[3,1,2,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,4,[4,3,2,0],true),(0x5050505,4,[1,3,4],false),(0x30303030,3,[0,3,4],false),(0xff,3,[0,1,2],false),(0xffff,4,[3,0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
  · exact n47_s5
  · exact n47_s6
  · exact n47_s7
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(6,[]),(3,[]),(7,[]),(1,[]),(4,[]),(2,[]),(0,[(0,0,3)]),(0,[(2,0,3)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[2,3,5,7,8,9,10,11,12,13,14,15,18,19,21,23,24,25],[0,1,4,6,16,17,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n47_QM : List Nat := [1,2,16,64,0x10000,0x20000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 9 9 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,2,4,3,5,1,6,7,8]
def n47_d6 := [[CX,DO,FG,GN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6 : LevelN true n47_T 6 n47_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x381173350305012023202026052034431544414400540220]) n47_cfg (LevelN_nil true n47_T 5) rfl rfl (by decide +kernel)
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)
def n48_T : Nat := 0x3ccffcc12b8bab8
def n48_R : List Nat := [0,1,2,3,4,5]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,11,27),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaaaaaaaaaaaaaa,7,[5,1,2,3,4],false) :=
  mkSlice (w := 1) n48_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xf0f0f0f0f0f0f0f,6,[0,5,1,3,4],false) :=
  mkSlice (w := 0) n48_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xf0f0f0f0f0f0f0f0,8,[4,3,5,0,1],true) :=
  mkSlice (w := 4) n48_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xff000000ff,5,[1,0,2,5],false) :=
  mkSlice (w := 0) n48_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xff00ff00ff00ff00,7,[0,5,2,1,4],false) :=
  mkSlice (w := 8) n48_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0xffff0000ffff,6,[0,5,3,2,1],false) :=
  mkSlice (w := 0) n48_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s6 : SliceProp true n48_R n48_T (0x5555555500000000,5,[1,2,3,4],false) :=
  mkSlice (w := 32) n48_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s7 : SliceProp true n48_R n48_T (0x1111111111111111,5,[3,2,4,5],false) :=
  mkSlice (w := 0) n48_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s8 : SliceProp true n48_R n48_T (0x2222222222222222,5,[3,5,2,4],false) :=
  mkSlice (w := 1) n48_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s9 : SliceProp true n48_R n48_T (0x505050505050505,5,[5,1,3,4],false) :=
  mkSlice (w := 0) n48_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s10 : SliceProp true n48_R n48_T (0xa0a0a0a,4,[1,3,4],false) :=
  mkSlice (w := 1) n48_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s11 : SliceProp true n48_R n48_T (0x5050505050505050,6,[4,3,1,5],true) :=
  mkSlice (w := 4) n48_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s12 : SliceProp true n48_R n48_T (0xa0a0a0a0a0a0a0a0,4,[4,3,5,1],true) :=
  mkSlice (w := 5) n48_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s13 : SliceProp true n48_R n48_T (0x5500000055,4,[1,5,2],false) :=
  mkSlice (w := 0) n48_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s14 : SliceProp true n48_R n48_T (0x5500550055005500,6,[5,2,1,4],false) :=
  mkSlice (w := 8) n48_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s15 : SliceProp true n48_R n48_T (0x555500005555,5,[5,3,2,1],false) :=
  mkSlice (w := 0) n48_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s16 : SliceProp true n48_R n48_T (0x5555000055550000,7,[5,2,1,3],false) :=
  mkSlice (w := 16) n48_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s17 : SliceProp true n48_R n48_T (0xaaaa0000aaaa0000,6,[5,1,2,3],false) :=
  mkSlice (w := 17) n48_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s18 : SliceProp true n48_R n48_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n48_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s19 : SliceProp true n48_R n48_T (0xaaaaaaaa00000000,5,[1,2,3,4],false) :=
  mkSlice (w := 33) n48_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s20 : SliceProp true n48_R n48_T (0xc3c3c3c3c3c3c3c3,6,[0,5,1,3,4],false) :=
  mkEqSlice (src := 1) (dst := 2) n48_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s21 : SliceProp true n48_R n48_T (0x3030303030303030,4,[4,5,0,3],true) :=
  mkSlice (w := 4) n48_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s22 : SliceProp true n48_R n48_T (0x3300330033003300,5,[0,5,2,4],false) :=
  mkSlice (w := 8) n48_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s23 : SliceProp true n48_R n48_T (0xcccc3333cccc3333,8,[0,5,2,3,1],false) :=
  mkEqSlice (src := 1) (dst := 4) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s24 : SliceProp true n48_R n48_T (0x333300003333,4,[3,2,0,5],false) :=
  mkSlice (w := 0) n48_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s25 : SliceProp true n48_R n48_T (0x3333000033330000,6,[3,0,5,2],false) :=
  mkSlice (w := 16) n48_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s26 : SliceProp true n48_R n48_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n48_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s27 : SliceProp true n48_R n48_T (0xf0000000f0,4,[5,0,1],true) :=
  mkSlice (w := 4) n48_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s28 : SliceProp true n48_R n48_T (0xf000f000f000f000,4,[4,1,0,5],true) :=
  mkSlice (w := 12) n48_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s29 : SliceProp true n48_R n48_T (0xf0f00000f0f0,5,[1,5,0,3],true) :=
  mkSlice (w := 4) n48_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s30 : SliceProp true n48_R n48_T (0xf0f00000f0f0000,5,[0,5,1,3],false) :=
  mkSlice (w := 16) n48_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s31 : SliceProp true n48_R n48_T (0xf0f00000f0f00000,6,[3,5,0,1],true) :=
  mkSlice (w := 20) n48_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s32 : SliceProp true n48_R n48_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n48_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s33 : SliceProp true n48_R n48_T (0xf0f0f0f0,4,[3,4,1,0],true) :=
  mkSlice (w := 4) n48_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s34 : SliceProp true n48_R n48_T (0x505050500000000,4,[1,3,4],false) :=
  mkSlice (w := 32) n48_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s35 : SliceProp true n48_R n48_T (0x5050505000000000,3,[1,3,4],false) :=
  mkSlice (w := 36) n48_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s36 : SliceProp true n48_R n48_T (0xff000000ff0000,5,[1,0,2,5],false) :=
  mkSlice (w := 16) n48_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s37 : SliceProp true n48_R n48_T (0xff000000ff000000,5,[0,5,2,1],false) :=
  mkSlice (w := 24) n48_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s38 : SliceProp true n48_R n48_T (0xff00ff0000ff00ff,7,[0,2,1,3,4],false) :=
  mkEqSlice (src := 3) (dst := 5) n48_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s39 : SliceProp true n48_R n48_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n48_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s40 : SliceProp true n48_R n48_T (0xff00ff00,6,[0,2,1,4],false) :=
  mkSlice (w := 8) n48_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s41 : SliceProp true n48_R n48_T (0xffff0000,7,[0,2,1,3],false) :=
  mkSlice (w := 16) n48_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s42 : SliceProp true n48_R n48_T (0x5555000000000000,4,[1,2,3],false) :=
  mkSlice (w := 48) n48_B n2_B n2_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[5,1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,5,1,3,4],false),(0xf0f0f0f0f0f0f0f0,8,[4,3,5,0,1],true),(0xff000000ff,5,[1,0,2,5],false),(0xff00ff00ff00ff00,7,[0,5,2,1,4],false),(0xffff0000ffff,6,[0,5,3,2,1],false),(0x5555555500000000,5,[1,2,3,4],false),(0x1111111111111111,5,[3,2,4,5],false),(0x2222222222222222,5,[3,5,2,4],false),(0x505050505050505,5,[5,1,3,4],false),(0xa0a0a0a,4,[1,3,4],false),(0x5050505050505050,6,[4,3,1,5],true),(0xa0a0a0a0a0a0a0a0,4,[4,3,5,1],true),(0x5500000055,4,[1,5,2],false),(0x5500550055005500,6,[5,2,1,4],false),(0x555500005555,5,[5,3,2,1],false),(0x5555000055550000,7,[5,2,1,3],false),(0xaaaa0000aaaa0000,6,[5,1,2,3],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xaaaaaaaa00000000,5,[1,2,3,4],false),(0xc3c3c3c3c3c3c3c3,6,[0,5,1,3,4],false),(0x3030303030303030,4,[4,5,0,3],true),(0x3300330033003300,5,[0,5,2,4],false),(0xcccc3333cccc3333,8,[0,5,2,3,1],false),(0x333300003333,4,[3,2,0,5],false),(0x3333000033330000,6,[3,0,5,2],false),(0x33333333,5,[2,0,3,4],false),(0xf0000000f0,4,[5,0,1],true),(0xf000f000f000f000,4,[4,1,0,5],true),(0xf0f00000f0f0,5,[1,5,0,3],true),(0xf0f00000f0f0000,5,[0,5,1,3],false),(0xf0f00000f0f00000,6,[3,5,0,1],true),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[3,4,1,0],true),(0x505050500000000,4,[1,3,4],false),(0x5050505000000000,3,[1,3,4],false),(0xff000000ff0000,5,[1,0,2,5],false),(0xff000000ff000000,5,[0,5,2,1],false),(0xff00ff0000ff00ff,7,[0,2,1,3,4],false),(0xff,3,[0,2,1],false),(0xff00ff00,6,[0,2,1,4],false),(0xffff0000,7,[0,2,1,3],false),(0x5555000000000000,4,[1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
  · exact n48_s5
  · exact n48_s6
  · exact n48_s7
  · exact n48_s8
  · exact n48_s9
  · exact n48_s10
  · exact n48_s11
  · exact n48_s12
  · exact n48_s13
  · exact n48_s14
  · exact n48_s15
  · exact n48_s16
  · exact n48_s17
  · exact n48_s18
  · exact n48_s19
  · exact n48_s20
  · exact n48_s21
  · exact n48_s22
  · exact n48_s23
  · exact n48_s24
  · exact n48_s25
  · exact n48_s26
  · exact n48_s27
  · exact n48_s28
  · exact n48_s29
  · exact n48_s30
  · exact n48_s31
  · exact n48_s32
  · exact n48_s33
  · exact n48_s34
  · exact n48_s35
  · exact n48_s36
  · exact n48_s37
  · exact n48_s38
  · exact n48_s39
  · exact n48_s40
  · exact n48_s41
  · exact n48_s42
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(33,[]),(1,[]),(28,[]),(35,[]),(6,[]),(22,[]),(39,[]),(5,[]),(18,[]),(9,[]),(40,[]),(14,[]),(29,[]),(25,[]),(37,[]),(3,[]),(4,[]),(0,[]),(11,[]),(41,[]),(2,[]),(32,[]),(6,[(3,0,1)]),(5,[(2,3,4)]),(37,[(2,2,3)]),(18,[(3,0,1)]),(26,[]),(7,[]),(8,[]),(41,[(2,1,2)]),(1,[(0,3,4)]),(9,[(0,2,3)]),(32,[(0,2,3)]),(26,[(0,2,3)]),(8,[(0,0,3)]),(40,[(2,1,2)]),(14,[(2,1,2)]),(34,[]),(13,[]),(7,[(0,0,2)]),(29,[(3,0,3)]),(31,[]),(15,[]),(2,[(0,0,1)]),(16,[]),(18,[(1,0,1)]),(10,[]),(14,[(1,1,2)]),(19,[(1,0,1)]),(10,[(0,1,2)]),(5,[(1,3,4)]),(18,[(1,0,1),(0,2,3)]),(37,[(1,2,3)]),(11,[(0,0,1)]),(19,[(3,0,1)]),(19,[]),(30,[]),(6,[(0,2,3)]),(25,[(0,1,3)]),(1,[(2,3,4)]),(14,[(0,1,2)]),(17,[]),(42,[]),(18,[(0,2,3)]),(0,[(0,3,4)]),(25,[(2,1,2)]),(6,[(2,2,3)]),(14,[(3,0,2)]),(19,[(0,2,3)]),(15,[(2,2,3)]),(16,[(2,1,2)]),(13,[(3,0,2)]),(3,[(3,0,2)]),(25,[(3,1,3)]),(4,[(3,0,2)]),(11,[(2,1,2)]),(11,[(2,1,2),(0,0,1)]),(24,[]),(13,[(1,0,2)]),(40,[(1,1,2)]),(17,[(3,1,2)]),(36,[]),(27,[]),(3,[(1,0,2)]),(36,[(1,0,2)]),(36,[(3,0,2)]),(2,[(1,2,3)]),(25,[(1,1,2)]),(17,[(1,1,2)]),(22,[(1,0,1)]),(29,[(1,1,2)]),(8,[(2,0,3)]),(37,[(1,2,3),(1,0,1)]),(11,[(0,0,1),(2,3,4)]),(14,[(2,0,3),(1,1,2)]),(26,[(0,1,2)]),(11,[(0,1,3)]),(38,[(1,1,2)]),(11,[(3,1,3)]),(11,[(0,0,3)]),(26,[(0,1,3)]),(9,[(2,0,1)]),(34,[(0,1,2)]),(14,[(2,1,2),(2,0,2)]),(21,[]),(9,[(0,0,2)]),(26,[(0,1,2),(0,3,4)]),(9,[(2,0,2)]),(9,[(0,0,3)]),(4,[(1,0,1)]),(36,[(1,1,3)]),(1,[(1,0,1)]),(37,[(1,1,3)]),(37,[(1,0,1)]),(14,[(1,0,2)]),(41,[(2,0,2)]),(14,[(2,0,2)]),(11,[(3,2,3)]),(40,[(2,0,2)]),(12,[(2,2,3)]),(8,[(3,1,2)]),(14,[(3,0,1)]),(1,[(0,3,4),(1,0,1)]),(15,[(3,0,2)]),(13,[(3,1,2)]),(14,[(0,0,1),(1,2,4)]),(14,[(0,0,1)]),(40,[(0,0,3)]),(14,[(0,0,3)]),(14,[(2,0,3)]),(40,[(2,0,3)]),(26,[(0,2,3),(0,1,2)]),(38,[]),(16,[(0,0,3)]),(41,[(0,0,3)]),(28,[(1,2,3)]),(27,[(1,0,1)]),(22,[(2,0,1)]),(2,[(1,2,3),(1,2,4)]),(40,[(1,1,2),(0,3,4)]),(40,[(1,1,2),(3,3,4)]),(40,[(2,1,2),(1,1,2)]),(41,[(1,1,2)]),(31,[(1,1,2)]),(2,[(0,0,1),(1,2,3)]),(2,[(1,2,3),(0,0,1)]),(37,[(1,0,1),(2,2,3)]),(37,[(1,0,1),(1,2,3)]),(22,[(1,0,1),(0,3,4)]),(15,[(1,2,3)]),(25,[(1,1,2),(3,0,4)]),(40,[(2,0,3),(1,1,2)]),(22,[(1,0,1),(3,3,4)]),(26,[(0,1,2),(3,3,4)]),(40,[(1,0,2),(1,1,2)]),(40,[(1,1,2),(1,0,2)]),(2,[(1,2,3),(1,1,2)]),(17,[(1,1,2),(1,1,3)]),(25,[(1,1,2),(0,0,4)]),(41,[(1,1,2),(0,0,3)]),(32,[(0,0,2)]),(6,[(0,1,2),(1,0,4)]),(8,[(1,0,1)]),(2,[(1,2,3),(0,1,5)]),(41,[(0,0,3),(1,1,2)]),(40,[(1,1,2),(0,0,3)]),(2,[(1,2,3),(3,1,5)]),(40,[(0,0,3),(1,1,2)]),(2,[(1,2,3),(0,0,5)]),(36,[(2,2,3),(1,1,3)]),(2,[(1,2,4),(1,2,3)]),(25,[(3,2,3),(1,1,2)]),(1,[(1,0,1),(0,3,4)]),(42,[(0,1,2)]),(1,[(1,0,1),(2,3,4)]),(30,[(1,0,1)]),(25,[(1,1,2),(3,2,3)]),(33,[(0,0,1)]),(37,[(2,2,3),(1,0,1)]),(32,[(2,2,3)]),(41,[(2,1,2),(2,3,4)]),(32,[(0,0,1)]),(26,[(0,1,2),(0,2,3)]),(32,[(0,0,1),(0,0,2)]),(32,[(2,0,1)]),(40,[(2,1,2),(2,0,2)]),(40,[(2,1,2),(3,2,3)]),(42,[(3,0,1)]),(40,[(2,0,3),(2,1,2)]),(40,[(2,1,2),(2,0,3)]),(40,[(2,1,2),(0,0,3)]),(32,[(2,0,2)]),(32,[(0,0,3)]),(4,[(3,1,2),(1,0,1)]),(23,[(1,0,1)]),(41,[(3,2,3)]),(37,[(1,0,1),(3,3,4)]),(40,[(0,0,2)]),(17,[(3,1,3)]),(15,[(2,1,3)]),(25,[(0,2,3),(1,1,2)]),(40,[(0,1,2)]),(40,[(3,2,3)]),(41,[(0,1,3)]),(4,[(1,0,1),(0,4,5)]),(3,[(0,0,1),(1,3,4)]),(1,[(1,0,1),(0,3,5)]),(2,[(1,2,3),(0,4,5)]),(2,[(1,2,3),(2,2,4)]),(1,[(1,0,1),(0,2,5)]),(20,[(0,3,4),(1,0,1)]),(9,[(0,0,1),(0,0,2)]),(2,[(1,2,3),(3,4,5)]),(1,[(1,0,1),(3,2,5)]),(40,[(2,0,3),(2,0,2)]),(16,[(2,0,2)]),(1,[(0,2,4),(1,0,1)]),(23,[(3,1,2),(1,0,1)]),(32,[(0,1,3)]),(34,[(0,0,2)]),(32,[(2,1,3)]),(41,[(0,1,3),(1,2,4)]),(6,[(0,1,2)]),(2,[(2,2,4),(1,2,3)]),(42,[(1,0,1)]),(31,[(2,1,3),(1,1,2)]),(1,[(1,0,1),(3,3,5)]),(1,[(1,0,1),(0,4,5)]),(40,[(0,0,1),(1,2,4)]),(40,[(0,0,1)]),(4,[(1,0,1),(3,1,2)]),(40,[(0,1,3)]),(2,[(1,2,3),(3,1,2)]),(29,[(2,1,3),(1,1,2)]),(29,[(1,1,2),(2,1,3)]),(40,[(1,2,3)]),(37,[(2,0,1)]),(37,[(1,0,1),(1,3,4)]),(17,[(0,2,3)]),(40,[(2,0,3),(1,0,2)]),(40,[(1,0,2)]),(17,[(2,0,3)]),(2,[(1,1,2),(1,2,3)]),(40,[(1,0,2),(2,0,3)]),(41,[(0,0,3),(1,2,4)]),(17,[(1,1,3)]),(40,[(1,0,2),(0,3,4)]),(1,[(2,0,1)]),(4,[(2,0,1)]),(9,[(2,2,3)]),(27,[(3,0,1)]),(29,[(3,1,2)]),(36,[(2,1,3)]),(16,[(1,1,2)]),(25,[(2,0,1)]),(2,[(1,1,4),(3,3,5)]),(2,[(1,1,4)]),(2,[(0,0,1),(1,1,4)]),(29,[(1,0,3)]),(2,[(1,1,4),(0,0,1)]),(2,[(1,2,4)]),(2,[(1,2,4),(0,0,1)]),(2,[(0,0,1),(1,2,4)]),(37,[(1,2,3),(1,1,3)]),(11,[(3,0,1)]),(2,[(1,1,2)]),(2,[(3,1,4)]),(20,[]),(20,[(0,3,4)]),(5,[(1,2,4)]),(23,[]),(2,[(3,2,4)]),(25,[(1,2,3)]),(2,[(0,0,1),(3,2,4)]),(2,[(3,2,4),(0,0,1)]),(25,[(3,2,3)]),(1,[(2,2,4)]),(23,[(2,2,4)]),(25,[(0,0,3)]),(1,[(0,2,4)]),(9,[(0,1,3)]),(22,[(0,2,3)]),(22,[(2,2,3)]),(10,[(2,1,2)]),(34,[(2,1,2)]),(0,[(2,3,4)]),(25,[(1,1,3)]),(26,[(2,2,3)]),(25,[(2,0,3)]),(5,[(1,2,4),(2,3,4)]),(5,[(2,3,4),(1,2,4)]),(15,[(2,2,3),(1,1,3)]),(1,[(2,2,4),(2,3,5)]),(41,[(2,1,2),(1,3,4)]),(4,[(3,1,2)]),(15,[(1,1,3)]),(7,[(0,1,2)]),(8,[(0,2,3)]),(26,[(0,0,3)]),(25,[(0,2,3)]),(23,[(3,1,2)]),(10,[(0,0,2)]),(10,[(2,0,2)]),(9,[(2,1,3)]),(34,[(2,0,2)]),(18,[(2,2,3)]),(36,[(2,2,3)]),(2,[(2,2,4)]),(31,[(2,1,3)]),(2,[(2,2,4),(0,0,1)]),(41,[(1,2,3)]),(14,[(1,0,3)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[3,4,5,7,9,11,12,13,15,19,20,21,23,25,28,34,35,38,39,40,41,42,43,44,45,46,47,50,51,54,55,56,57],[0,1,2,6,8,10,14,16,17,18,22,24,26,27,29,30,31,32,33,36,37,48,49,52,53,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,16,32,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x10000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000]
def n48_QM : List Nat := [1,2,4,64,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x400000,0x1000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 313 313 2147483647 33 31 2147483648 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [7,6,2,5,4,90,10,58,3,27,29,8,0,15,14,31,35,9,16,23,22,11,1,47,0x70,13,24,32,26,28,34]
def n48_d1 := [[FO,HE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l1 : LevelN true n48_T 1 n48_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n48_cfg (LevelN_nil true n48_T 0) rfl rfl (by decide +kernel)
def n48_x1 := toC16 n48_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len1 : 1 = n48_d1.length := by decide +kernel
def n48_d2 := [[A,FP,HE],[FQ,HG,IJ],[FO,HG,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2 : LevelN true n48_T 2 n48_d2 :=
  levelStep_fast (nl := 1) (nx := n48_x1) (hintWords 512 56 [0x139]) n48_cfg n48_l1 n48_len1 rfl (by decide +kernel)
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 3 = n48_d2.length := by decide +kernel
def n48_d3 := [[A,FP,HI,IJ],[AH,GC,HG,IP],[AI,GC,HG,IJ],[AK,GC,HG,IJ],[GC,GD,HE,IP],[FW,GD,HG,IJ],[GC,GU,HG,IJ],[BO,DM,FG,GD],[AH,DR,FG,HG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3 : LevelN true n48_T 3 n48_d3 :=
  levelStep_fast (nl := 3) (nx := n48_x2) (hintWords 512 56 [0x994ca65333b4cce93339]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 9 = n48_d3.length := by decide +kernel
def n48_d4 := [[A,DO,FP,GN,IJ],[H,DO,FR,GN,IJ],[AH,GC,HG,IA],[GC,GE,HG,IJ,IP],[GC,GD,HG,IJ,IP],[S,GC,GD,HG,IJ],[GC,GD,HE,HG,IA],[GC,GI,HE,HU,IP],[FW,GI,HG,HU,IJ],[BE,BP,DR,GE,IJ],[AH,AJ,DO,FG,GI],[G,DM,EG,GI,HU],[BO,DM,FG,GI,HU],[DM,DO,FG,GD,GM],[G,DO,EE,GI,HU],[G,DM,EF,GI,HU],[DM,FG,GD,HG,II],[DM,FG,GI,GZ,IP],[CB,FG,GI,HG,HU],[DR,FZ,GE,GN,IJ],[DR,ED,GE,GN,IJ],[AH,DO,DR,FG,GI],[DR,FG,GE,HG,IJ],[DR,EG,GI,HU,IJ],[DO,DR,FH,GI,HU],[DR,FG,GD,HG,IJ],[DO,FG,GD,HH,IJ],[DR,EF,GI,HU,IJ],[DR,EG,GN,HS,IJ],[Y,DO,ES,GN,IJ],[G,DO,FR,GN,IJ],[G,AH,DO,FG,HG],[BO,DO,FG,GE,IJ],[BO,DO,FG,GD,IJ],[AH,DY,FG,HG,IA],[AH,DO,FG,HG,II],[AH,DO,FG,HG,IP],[AI,DO,FG,HG,IJ],[AH,DO,FG,HG,IH],[AK,DO,FG,HG,IJ],[DO,FG,GD,HE,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 9) (nx := n48_x3) (hintWords 512 56 [0x3a25333b4c81e749903a268089a0a24bb41a0d046540a035064a29f0b8b53d9e93d349a4ccfe7c4f9ecf2745a2d4ee74999d225124f449ad348944a24bb39,0x999ea667899]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 41 = n48_d4.length := by decide +kernel
def n48_d5_0 := [[GC,GE,GN,HD,IJ,IN],[DO,FP,GC,GN,IJ,IN],[AC,DO,GC,GN,IJ,IN],[A,DO,GC,GE,GN,IJ],[BZ,DO,GC,GE,GN,IJ],[AB,DO,GC,GN,IA,IJ],[DO,FR,GC,GN,IA,IJ],[H,AH,DO,GC,GN,IJ],[AH,DO,GC,GI,IA],[GC,GE,HG,IA,IJ],[GC,GN,HG,HU,IJ,IP],[GC,GD,HG,IA,IJ],[GC,GI,HG,HU,IJ,IP],[S,GC,GI,HG,HU,IJ],[GC,GI,HE,HG,HU,IA],[DO,DR,EA,GN,HU,IJ],[A,BP,DO,FG,GE,IJ],[A,AP,DO,GE,GN,IJ],[BE,BP,DR,GN,HU,IJ],[G,BE,BP,DO,GE,IJ],[BE,DO,DR,GE,GN,IJ],[BE,DH,DR,GN,HU,IJ],[BE,DR,GE,GN,IJ],[A,BP,DO,EA,HU,IJ],[A,BE,BP,DO,GE,IJ],[A,DO,DZ,GE,GN,IJ],[BE,BP,GE,HD,IA,IJ],[BE,BP,DO,GE,IJ,IS],[BE,DM,GE,GI,IA],[BE,DM,GD,GI,GN,IA],[BE,DM,GD,GI,IA],[AH,BE,BY,GE,GN,IA],[AH,BE,BY,GN,IA],[BE,BZ,DO,GE,GN,IJ],[AH,BE,DO,GD,GN,IA],[AH,BE,DO,GE,GI,IA],[AH,BE,DO,GI,IA],[AH,BE,DO,GD,GI,IA],[AH,BN,DO,FG,IA],[G,DO,DW,FG,GE,IJ],[DO,DW,FG,GE,IJ,IS],[BP,FG,GE,HD,IJ,IN],[BP,DO,DR,FG,GE,IJ],[G,BP,DO,FC,GE,IJ],[G,AH,BP,DO,FG,IJ],[DM,FG,GE,GI,IN],[DM,FG,GD,GI,GN,IN],[DM,FG,GD,GI,IN],[AH,BY,FG,GE,GN,IN],[AH,BY,FG,GN,IN],[DO,FG,FP,GN,IJ,IN],[AC,DO,FG,GN,IJ,IN],[AH,DO,FG,GD,GN,IN],[AJ,DO,FG,GD,GN,IJ],[AH,DO,FG,GE,GI,IN],[AH,DO,FG,GI,IN],[AH,DO,FG,GD,GI,IN],[AJ,DO,FG,GD,GI,IJ],[AG,DO,FG,GD,GI,IJ],[DO,DP,FG,GE,GN,IJ],[G,DM,DO,FG,GE,GI],[G,AR,DM,DO,GI,HU],[DM,DO,FG,GI,GM,HU],[G,DM,FG,GI,HG,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 41) (nx := n48_x4) (hintWords 512 56 [0x44968b45a9e08c9e5a4e16a793b11a2446234e224b82311a25129b44a25328944a6046231188e7689118c8465d2ea2512899d265133a44ce51c8846ce5185a,0x4216864b0a11686432190c95eac190a164b22d5091d422d508e0ae2d006804f9f9685d3e51d049f402d4f4464f35cfe7d3d9d88d1289449713e2344a251289,0x1188c46321908c64b359acd66b359a6532231188c46321919c64234b8c8ce974a99cd6674d27cd66b359ac646b358c92a952e168b4b733a68d65a2d168b432,0x1908c463a4ba5d2a3a358e8869f1d1ac7440359acd66b2196874431d0e9083a20168b45a2d22533424408964890381c46231181c0e2303b140eb333a64ce23,0xd402518134517d100832610e910d34ca552a431950cd66b1950c746b4c8e874320381c46231188c7472390e908321d4e5183a]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5_1 := [[G,AQ,DM,DO,GI,HU],[G,DM,DO,FG,GD,GI],[DM,DO,FG,GE,GI,IS],[DM,FG,GE,GI,HG,IA],[DM,EG,FG,GI,HU,IA],[BQ,FG,GI,HG,HU,IA],[DM,FG,GD,GI,HG,IA],[DM,FG,GI,HG,HU,II],[DM,FG,GI,GZ,HG,IA],[DM,FG,GI,HG,HU,IP],[BU,DM,FG,GI,HU,IA],[DM,DO,FG,GI,HK,IA],[DO,EE,FG,GI,HU,IA],[DM,EF,FG,GI,HU,IA],[DO,FG,GD,GI,HB,IA],[DM,FG,GD,GI,HC,IA],[DM,DO,FG,GD,GI,IH],[DM,DO,FG,GD,GI,II],[G,AH,BY,DO,FG,GN],[AH,BY,DY,FG,GN,IA],[G,DO,FT,FV,GN,IJ],[DN,DO,DR,FG,GI,HU],[DR,FZ,GN,HU,IJ],[AS,DO,DR,GN,HU,IJ],[DO,DR,FC,GE,GN,IJ],[DO,DR,ES,GE,GN,IJ],[AP,DO,DR,GE,GN,IJ],[AW,DO,DR,GE,GN,IJ],[DO,DR,FG,GD,GN,IJ],[AH,DO,DR,FG,GN,IJ],[DO,DR,FG,GE,GI,IJ],[DR,FG,GN,HG,HU,IJ],[V,DO,FG,GN,HU,IJ],[AR,DO,DR,GI,HU,IJ],[DR,FG,GI,HG,HU,IJ],[DO,FG,GI,HH,HU,IJ],[V,DO,FG,GI,HU,IJ],[AQ,DO,DR,GI,HU,IJ],[DO,DR,FG,GD,GI,IJ],[AR,DO,DR,GN,HS,IJ],[G,DO,FG,GE,HF,IJ],[G,DO,FZ,GE,GN,IJ],[G,DO,EH,GN,HU,IJ],[Y,DO,FG,GE,GN,IJ],[G,X,DO,ES,GN,IJ],[G,DO,FU,GE,GN,IJ],[G,AH,AP,DO,GN,IJ],[G,AH,DO,FI,GN,IJ],[G,AH,DO,GC,GN,IJ],[G,AH,DO,FG,GI],[DO,FG,GE,GM,IJ],[G,DO,FG,GE,HG,IJ],[BO,DO,FG,GI,HU,IJ],[DO,FG,GD,GM,IJ],[G,DO,FG,GD,HG,IJ],[DO,FG,GE,GI,HB,IA],[DO,FG,GA,GE,GN,IJ],[DO,FG,GE,HG,IJ,IS],[AH,DO,FG,GN,HC,IA],[AH,DO,FG,GE,HG,IA],[AH,DO,DY,FG,GI,IA],[DO,FG,FR,GN,IA,IJ],[AH,DO,FG,GI,HG,IA],[AH,DO,FG,HG,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_1 : LevelN true n48_T 5 n48_d5_1 :=
  levelStep_fast (nl := 41) (nx := n48_x4) (hintWords 512 56 [0x21e110d919225323a4c8ea92671d33474671d204743a35d200817a38100832020102e3fa516a974a0252475494d51008171d168ce3a390c901461d5228e04,0x3d81c0f56ab2200ee5a62c910b2aad3aa63aa90c8f151aa54c0e78a91e2a350a7d39103aa78ca9c991d0c92a32192c29ae23908a98783c1e0f0e1a61e0f02f,0x7556a8a5a67b0ab0894453d103a1d0e9107244221103a442211007aca2064880381d13581922464891d2240e071d538e43a44d5d3289571c80eae0381c0e22,0x773b8d69a11d6c0e3a4cd700e891d26913571d01eb6ee7701d125a1d01cb6727701d127b1d169015844d4ea43a1d0e9d443758e874071901c0e3aa356aa632,0x99aed61e0231181c0e2311ced1223]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5_2 := [[AH,DO,FG,GI,II],[DO,FG,GE,HG,II,IJ],[DO,FG,GE,HG,IJ,IP],[DO,FG,GD,HG,IJ,IT],[DO,FG,GN,GZ,IJ,IP],[DO,FG,GD,HG,II,IJ],[DO,FG,GD,HG,IH,IJ],[AH,DO,FG,GD,HG,IA],[DO,FG,GD,HG,IJ,IP],[DO,FG,GD,HE,HG,IA],[DO,FG,GI,GZ,IJ,IP],[DO,FG,GI,GZ,HE,IA],[DO,FG,GI,HE,HU,IP],[AH,DO,FG,GI,HC,IA],[AH,DO,FG,GI,IH],[BE,BP,CX,DR,GE,IA],[Y,CX,DO,ES,GN,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_2 : LevelN true n48_T 5 n48_d5_2 :=
  levelStep_fast (nl := 41) (nx := n48_x4) (hintWords 512 56 [0xb089d349a9f89ec360ae81e7aeeaf81d127235a06be0744b36b94903a252a994c81d125a2d57aba079e16ab85a03a240e071d01c0e3a03d70ce891d01c7407,0x156a101c0e3a0381c7407af99d123a038e80e071d08c0e891d024b561025019c6b671ca9495]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5 : List (List Nat) := (n48_d5_0 ++ (n48_d5_1 ++ n48_d5_2))
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := (LevelN_append n48_l5_0 (LevelN_append n48_l5_1 n48_l5_2))
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 145 = n48_d5.length := by decide +kernel
def n48_d6_0 := [[CX,EQ,GC,GE,GN,HD,IA],[CX,DA,DO,GE,GN,GY,IA],[CX,DO,GC,GE,GN,IJ,IS],[AH,CX,DO,GC,GN,IA],[BE,BY,CX,GE,GN,IA],[BE,CX,DO,GD,GN,IA],[AH,BE,CX,DO,GN,IA],[BE,CX,DO,GE,GI,IA],[BE,CX,DO,GD,GI,IA],[G,BP,CX,DO,FG,GE,IJ],[BP,CX,DO,FC,FG,GE,IA],[AH,BP,CX,DO,FG,IA],[AH,CX,DO,FG,GN,IN],[BY,CX,DO,FG,GE,GN,IS],[CX,DO,DR,FG,GE,GN,IJ],[CX,DO,FG,FZ,GE,GN,IA],[BZ,CX,DO,FG,GE,GN,IJ],[CX,DO,FG,GE,HG,IA],[CX,DO,FG,GD,HG,IA],[CD,DO,FG,GE,IA,IJ],[DO,FG,GE,GN,IJ,IK],[BP,DO,GC,GE,IA,IJ],[DO,GC,GE,GN,IJ,IN],[DO,GC,GE,GN,HD,IA,IJ],[DO,GC,GE,GN,IJ,IS],[DO,GC,GD,GN,IA,IJ],[AH,DO,GC,GE,GN,IA,IJ],[AH,DO,GC,GN,IA,IJ],[DO,GC,GE,GI,IA,IJ],[DO,GC,GI,HU,IJ,IT],[DO,GC,GN,HS,IJ,IT],[GC,GN,HG,HU,IA,IJ],[GC,GI,HG,HU,IA,IJ],[DO,GC,GD,GI,IA,IJ],[DO,GC,GI,HU,II,IJ],[G,DO,EA,GN,HU,IJ],[A,BP,DO,FG,GN,HU,IJ],[A,DO,FG,GE,GN,IJ],[G,BE,BP,DO,GN,HU,IJ],[BE,BP,DO,FG,GE,IA,IJ],[BE,DO,DR,GN,HU,IJ],[BE,DR,GN,HU,IJ],[G,BE,DO,GE,GN,IJ],[A,DO,EA,GN,HU,IJ],[BE,BP,DO,EA,HU,IA,IJ],[A,BE,BP,DO,GN,HU,IJ],[A,BE,DO,GE,GN,IJ],[BE,BP,DO,GE,IA,IJ],[BE,DO,GE,GN,IJ,IN],[BE,DM,GE,GN,IA,IJ],[BE,DM,GI,GN,HU,IA],[BE,DM,GI,HU,IA],[BE,BY,GE,GN,IA,IJ],[BE,DO,GE,GN,GR,IA,IJ],[BE,DO,DZ,GE,GN,IA,IJ],[BE,DO,GE,GN,HD,IA,IJ],[BE,BM,DO,GE,GN,IA,IJ],[BE,DO,GE,GN,IJ,IS],[BE,DO,GD,GE,GN,IA,IJ],[BE,DO,GD,GN,IA,IJ],[AH,BE,DO,GE,GN,IA,IJ],[AH,BE,DO,GN,IA,IJ],[BE,DO,GE,GI,IA,IJ],[BE,DO,GD,GI,GN,IA,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_0 : LevelN true n48_T 6 n48_d6_0 :=
  levelStep_fast (nl := 145) (nx := n48_x5) (hintWords 512 56 [0xc86030490c124464611860303306918463233970b0321199c46231196846321180c46231188c6a320c97c46351a88c46351a8d46a5e1a8d46a332a1740c33,0x249249249118c8464924924926b35950643211968924924924321924924463211968924924968b454190c846231188c3232118643223118d464190c8643219,0x8168b43a0781c067e0f968403a22914ce07038e880233888c463a1d114743a228e8e23a2288c46231189c46231183c1e070381c1e0f0781c50282d1249249,0x39ec0e072d168b45a0381c0e070381cb4100817020070381c0e231194ca6231388cd62708040d66b08040b80f078400e070381c46232994c462711a104e10,0x2d16a72672d0a1142311889128911225125a2d16912892d168465a2d160b45a2d0e87488440e874221d0e874432c1ecf6071d0e8745a2d168b4200388c0e07,0x1196cb6232e96d10882ea2444222e96cba5d4a16d285b9e975125d2da4c445d2c16a72891416910882d08c445d1188cb4589e08a773a11168465a2d168a05a,0x1188e82234c26533404c08c46231188c46321188cb65d2e88c465c4bcfe7c892d974ba972e888b45811a5846234aa54465b2d96cb85b2d96cb65b1188c4623,0x2010082e44221128902010080402010b4042d22408171193cb45a2d22682234488c465044970b0231188d128928225125a2d08c462311d0912231908c465f,0x448749e1d0e969385aa1a79121d0e968b49c4e509129c300743a8944a6d128938059368902010080402174082e020112a950201008044a8100817020100804,0xa088d1289449713e2344a251289449acd6231188c47444488c46891908c3a4f0e874c147a35153c890ea71128944a26888944980c01d44a25128944a845e89,0x38bc0e07038bc0e070381c0e07120004807038040e07009c2900402010080402168085a020b9128902010080402010085a5181146890205c464f11a991289,0x9c0027000806982244d240f4c038000f4b38168743a1d0e95eac1d1ec487ba52b4743aa4890f73c1d1ecf6882d220f6ad391ecf6503dd2408702d220b4aa,0xe0bc02b100ac0028e00d38e070381c0e070381c0e070381c0e001009c0f2793c9e5594d0e070b45a3c85c2e1b5606d581ba586d1c1b381c0f270561c29070,0x190c95eac190ca9824191ec0e070381cb67b191ecf67b2d168f6ad599ecf74fa69ecf6073d9ec5e2f0b85c5e2f178bc2e17178bd1cb0562b29eb0178042e01,0x121eea4ad9e1ec647b3d9ecb45a3dab5674fa69ecf67ba8d4008702d52ce05a385405e2f178bc4824178bd60b0381c05e2fa80900824381684870a41c06432,0x2d168b423112cc46232d160445a11968b45a3d9ecb46714228462311550465a2d168b5532d08cb45a2c168b45aa8888b489190c8643257ab06432a8890647b,0x2d5553e5a2d05cb4172d27eac170b968b45a2d168b45a2d0bcc02f2d169705a178a1145a2d554465a2d16846231119cb45811968b45a2d16864222d0c8405a,0xb868b41a0b8982e1a4fa7d3e9faba7cc01a0b9802e1a30168c05a30168c05a0d0bc2e17300685eb817ae05eb817ae0c02f30168345a0b85cb41a2d27d3e5a,0x59d69666733d51667b3da50b6bb1119cb02259960b5532d088ceb0a919c44231908c465a2d56447581188c64672e160b45a1188c46231908c64322d88c3417,0x1188cb897ae56d66b34bd6040222d16046461188d2a9511d6c64672e2f046231188c46231908c64321196eb63233a7c44675e080ce5a2d2ccce22112ccceb3,0x2d168b467ae88eb823118c8ce5c2c08c46232d554465a1188c46231908c6432118c846321188eba235ea6533591188c46231188c4623190c8463211d6d66b3,0x2fc64674a99d7c5c2e5584632]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6_1 := [[BE,DO,GD,GI,IA,IJ],[DI,DO,FG,GN,HU,IJ],[BN,DO,FG,GE,IA,IJ],[G,DO,DW,FG,GN,HU,IJ],[DO,DW,FG,GE,IA,IJ],[DO,DW,FG,GI,HU,IA],[BP,DO,FG,GE,IJ,IN],[BP,DO,DR,FG,GN,HU,IJ],[G,BP,DO,FC,GN,HU,IJ],[G,BP,DO,FG,GE,IJ],[BP,DO,FC,FG,GE,IA,IJ],[BP,DO,FG,GE,HD,IA,IJ],[BP,FG,GE,HD,IA,IJ],[X,BP,FG,GE,IA,IJ],[BP,DO,FG,GE,IJ,IS],[BP,DO,FG,GD,IA,IJ],[AH,BP,DO,FG,GE,IA,IJ],[AH,BP,DO,FG,IA,IJ],[DM,FG,GE,GN,IJ,IN],[DM,FG,GI,GN,HU,IN],[DM,FG,GI,HU,IN],[BY,FG,GE,GN,IJ,IN],[DO,FD,FG,GE,GN,IJ],[DO,FG,GC,GE,GN,IJ,IN],[DO,FG,GE,GN,HD,IJ,IN],[BM,DO,FG,GE,GN,IJ,IN],[DO,FG,GE,GN,HO,IJ,IN],[AP,DO,FG,GE,GN,IJ,IN],[DO,FG,GD,GE,GN,IJ,IN],[DO,FG,GD,GN,IJ,IN],[AH,DO,FG,GE,GN,IJ,IN],[AH,DO,FG,GN,IJ,IN],[DO,FG,GE,GI,IJ,IN],[DO,FG,GD,GI,GN,IJ,IN],[DO,FG,GD,GI,IJ,IN],[AG,DO,FG,GI,HU,IJ],[BF,DO,GE,GN,IA,IJ],[BR,DO,FG,GE,IA,IJ],[G,DM,DO,FG,GE,GN,IJ],[G,DM,DO,FG,GI,GN,HU],[G,DM,DO,FG,GI,HU],[DM,DO,FG,GE,GN,IJ,IS],[DM,DO,FG,GE,GI,IA],[DM,FG,GI,GN,HG,HU,IA],[AR,DM,DO,FG,GI,HU,IA],[DM,DO,FG,GD,GI,GN,IA],[DM,FG,GI,HG,HU,IA],[DM,DO,FG,GI,HQ,HU,IA],[AQ,DM,DO,FG,GI,HU,IA],[DM,DO,FG,GD,GI,IA],[DM,DO,FG,GI,HU,II],[G,BY,DO,FG,GE,GN,IJ],[BY,DO,FG,GE,GN,IJ,IS],[AH,BY,DO,FG,GE,GN,IA],[AH,BY,DO,FG,GN,IA],[G,DO,FV,GN,HU,IJ],[DO,FG,FT,FV,GN,IA,IJ],[DO,DR,ET,GN,HU,IJ],[G,DO,DR,FG,GE,GN,IJ],[DH,DO,DR,FG,GN,HU,IJ],[DN,DO,DR,FG,GN,HU,IJ],[DO,DR,FC,GN,HU,IJ],[DO,DR,FG,GE,GN,IJ],[DO,DR,FG,GI,GN,HU,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_1 : LevelN true n48_T 6 n48_d6_1 :=
  levelStep_fast (nl := 145) (nx := n48_x5) (hintZip n48_h 1156 (hintWords 32 102 [0x3ffffc00294bf294a5294a5ffd986589007e0000000f80a5042102800000200fffffffedfb02c04daddffed6b589687e1fffff0ffffffc3ff87e10843f0ffe1f,0x3e0f941ff80a5ffc1ffffe007fffffffff801fffffff801fffca52ffec07cbfb631ff97df843fe002052fca5294b0f94a500000f80852000c014002958387e10,0x3ffffc00fffff07fff07fff014100400007c0080010840000001007c0007c1f003e007fe007c0007c1f0001f07c00000a0294a02fc00ffc000141f0000000000,0x3fff906427c84b92e4b92e388fe5f97e5f97ff27c85190832ffe52ffe528fff2107f214971c4a5294a5294e7f9ca73ffe7f1fe7294a52c3fffc2108421007e00,0xe7fffe7f80073c21087cffff8ffff8ff3fbdff1fe03fcbeffffeffffeffffffffffffffffffffffbdeff81e39ce7f9fe73ffe7f9c072c20321065190641ffff,0x73fcff84210ffcfff9fffffce7f9ce539cbf3fcff39fff39cff000e7f9cb08420739cff39cff3fcff3ffe781cf084207f9fe73fffff9ffff9fc7f9cff39cff,0xa3fffffffca7fffe080000f8005294a0000000177b2c0a5843df2fca5297ff29463197ff18ca3294a528c65194a5212ff297e089cff39fe73ffe7f9ffff9fe0,0x3fffffff25c91197e5197ff294bfffffff94ff394a5f97ff294a53fce5297ff297e529cfff80e0fffffffeffbfff7ffffffd7ff6307f88c6327c83fffffbdfff,0x3ffb94a529064197e52909fffffffffff3fcfffffffffffffffff3fcfffffffffffff9cff25c91197e5f8e3ff93e5b90a4193fff97fff94bffffffffffffffff,0x3ffbdc1ff83ec07fe00001ffdbe5fdb18c7f1fffff03fcf0843ff8420781e0087c1039fff87e1f043fffffe0003ff383e0fffffffca7ffc631c7ff1dca419065,0x3ffffc1effce7fffffffffff8c631fff6b7f1fc5adffe3ffffc84fdba3b9316fe3f8b7fff07fffffbffbdef7ffef8fe2d6ffedf2fedffe3f8c7ffffffffbdef7,0x3fffffffbdb052ffe34feffffffffffffffffffffe5]) (hintWords 512 56 [0x613084e28391ca9363592cac963a5a205072a4d88b0894531ac360631c91360afa24f2793c9e558503ca2110325f8c8cf5daf0c8ce5c4f9aeae6b190c86432,0xb310cb04013d95075f4ca64e472391c8e472391c8e472391c91272391c8e55444d84e428449c9907239224e562a9a26c828b2a25136444a269889b02255889,0x1fd2998cb2c162c5393ddb2d73c2819c6432190c95ec9191ed1088569c8f67b191eed56921960649f4fa7d3f684f980c06030180c0603027d3f664fa7ece60,0x1fdcd9ecf13dcd0172b85c4869f195a0d6ce66a012a832190ece27395c2de432c0cacc99b820c6440b51cada434bdbce56d4bda4b095b75b4863f191cada9f,0x4fdf16f7b4d1aeea84b35f2aa32139b8dc72bd99ce4672d8fef43fbc982f0d430181a86030182ee60300feeb763030aea3244b08f65b3ddd0508933960f67b,0x359acd77f359af1157191acd66b3589cd66b35a01006b35e1cd66bbce1b0a9fc260f049fc0e013f7fbc18170b830182fc60301812a952e59eacce35b36ed7d,0x6d940a0b06d63544a244221108828265338b6bdaab232afb158a97c63158a97b4d618a673962c64c24496cf6753d8ff1580131b92b8a35e25349fbd1acd768,0x142c91088591c8e4503dd8ca14f3dd34a07b3d9ec7f911fe40f0783c63cf079c71e29c88592c8b67b592c8f67b2814160884422110df6f94110886ee34b6dc,0xa03fcbab32b9acca233050cbe5b2aac5665322502864f2475])) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6_2 := [[DO,DR,FG,GI,HU,IJ],[AF,DO,DR,FG,HU,IJ],[DO,DR,FG,GN,HS,IJ],[G,DL,DO,FG,GE,GN,IJ],[G,DO,FG,GN,HF,HU,IJ],[G,DO,FG,GE,GG,IJ],[G,DO,FZ,GN,HU,IJ],[G,AS,DO,GN,HU,IJ],[G,DO,FC,GE,GN,IJ],[G,DO,FG,GE,GF,GN,IJ],[G,DO,FG,GE,GN,HD,IJ],[G,X,DO,FG,GE,GN,IJ],[G,DO,ES,GE,GN,IJ],[G,DO,FG,GD,GN,IJ],[G,AH,DO,FG,GE,GN,IJ],[G,AH,DO,FG,GN,IJ],[G,DO,FG,GE,GI,IJ],[G,DO,FG,GN,HG,HU,IJ],[DO,FG,GI,GM,HU,IJ],[G,DO,FG,GI,HG,HU,IJ],[G,DO,FG,GD,GI,IJ],[DO,FG,FZ,GE,GN,IA,IJ],[DO,EH,FG,GN,HU,IA,IJ],[BI,DO,GE,GN,IA,IJ],[DO,FG,GE,GN,IJ,IL],[CC,DO,FG,GE,GN,IA],[DO,FG,GD,GN,HD,IA,IJ],[DO,FG,GE,GI,HD,IA,IJ],[DO,FG,GE,GN,HB,IA,IJ],[DO,EV,GE,GN,IA,IJ],[DO,FG,GE,GN,IB,IJ],[X,DO,ES,FG,GN,IA,IJ],[DO,FG,GE,GN,ID,IJ],[DO,DX,FG,GE,GN,IA,IJ],[AH,BM,DO,FG,GN,IA,IJ],[DO,FG,FU,GE,GN,IA,IJ],[DO,FG,GE,GN,IJ,IQ],[BZ,DO,FG,GE,GN,IJ],[DO,FE,FG,GE,GN,IJ],[DO,FG,GD,GN,IJ,IS],[DO,FG,GE,GI,IJ,IS],[DO,FG,GE,GN,HC,IA,IJ],[AH,DO,FG,GD,GN,IA],[DO,FG,GD,GN,HC,IA,IJ],[DO,FG,GD,GN,IH,IJ],[DO,DY,FG,GE,GN,IA,IJ],[AH,AP,DO,FG,GN,IA,IJ],[AH,DO,FG,GE,GI,IA],[AH,DO,DY,FG,GN,IA,IJ],[AH,DO,FG,FI,GN,IA,IJ],[AH,DO,FG,GC,GN,IA,IJ],[AH,DO,FG,GI,IA],[DO,FG,GE,GI,HG,IA,IJ],[DO,FG,GE,HG,IA,IJ],[DO,FG,GE,GI,II,IJ],[CA,DO,FG,GI,HU,IJ],[CA,DO,FG,GN,HS,IJ],[DO,FG,GB,GN,HU,IJ],[DO,FG,GI,HG,HU,IJ,IT],[DO,FG,GD,GI,IJ,IT],[DO,FG,GD,GN,HG,IA,IJ],[DO,FG,GN,HG,HU,II,IJ],[DO,FG,GN,GZ,HG,IA,IJ],[DO,FG,GN,HG,HU,IJ,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_2 : LevelN true n48_T 6 n48_d6_2 :=
  levelStep_fast (nl := 145) (nx := n48_x5) (hintZip n48_h 1172 (hintWords 32 102 [0x3ffffc7f18fff18ff7fdc63ffc1ffffffffefffffe420c631fee31ffffffff7fffff2107fffefffffff18c7fffc63fdff718c7fffc1fffc7f1fffffdfffffc84,0x3e7f800007fffffffff83fffb18c6000c60180633e4fb2cc6319ffb18c67c0c6018cffd98b3084ffc87f9cfffffffffc1fffffff97ffffffffffecc589fb7fff,0x3ff3fffff9ffff9ce7fffe73800007ffff9ce73ffe73fc003ffe0f8000f83e000000ffc00f83e0003e007c1fffffffffff2fffffffffffcbff83fffffe739cff,0x46ff07c1f1ffffbffffffd8cc7c9ff9fff3fce7ffce739c00000fffffff39fe7fffe7f8007f9cff3fce7fffe7fffff3fce7fffff39ce7ffcff39fff3ffff,0x380a52ec050001000000000a02fc052fd9621c1f07cbfffcfff9ffff9ce000007ffffff9ce73ffe73fc003fd95fffecfffe4ffc6318fffffffffffe420c60,0x1f39ce7ffce7f1fffffc07294a5decb0297f0f7cbfffca5294a501fe02fc07f80e0ffc07040000000007c1f000a0280a5283e001410000e007fe7000070001f,0xf83ff003e007fff07fe0f800007c00fffe0ffc00f80e0383ff3800038000f800707fff01c0507cbf07c00f9fe001c0701ce0383ff38000003e001c1ffffe0,0xe0fffe03821f07c00003e00001f003e0f83fff83e007c00380e02fc00f80e0000070001f3800000000380073fc1fffce0000e0000e0000e001c1ffffe0f8000,0x1f383ffffe1ffffe7ffffffffe7f9ffff80e7f9ffff801f0001f000000001f003ff003e0f83ff07fe0f8000000e5283ff3fce0380ff380e0003e70000001c00,0x701ca0383fffc3e52fe1f2fff0fc21ffffff87ff02c0b0800000421ffc0ff01cbfffc10f801ff801f0001f39fe007fe0f80ff383e087fe0ffe1ffc01f39fe0,0x1f380003800707fff013e0f83e427c9fffc9fffffffffffffc18fe3ff1806000000ffc60003e02106018000000a518000f8084380a70001f38000f800000000,0xbf217ff2fc80ffc1ff821f217e4f80bf2141ff80fffc01ff801f38000383e0]) (hintWords 512 56 [0x1fe547fa04aa545c79721e0f0791fb90f279720fdc62e3cb8cf078719e4f2e328140a05044220f250280ff3e3fcf63b3b9c171e59e783c180f39b679e4f2cf,0x3dabc7e7bb2398f7a23d9ecf67b3d9ef23a3c838744da3cb971e79592c95ab23dac964b259684f6b2591ed64b256ac964b23dacb42883da25847b2dac8a0ac,0x2d8ff4e32561ecb672391c8f65b2196d12801916d9a952de54643219241d1a5d31ed5a723d9ef25a544a25847b2d9ef48ac6116cf6893d9c964b23d9ed64b2,0x443a913ae752259ecf67ddf5b9c44b09585bd62251198616a91243565d513ac1922565ab44ac8e597d520d0632c5d950632d496c863f196a0e49920658e489,0xd296d1088219c8f67b391c8e47b3dec0e5b0391c8b65b14221107b3de8ce5a210b944280d52248689bd2275e3244eb91289cf8fd13af67de1139ccd8fd1288,0x2d9c8b76d396ceb65b391cb665b395ef6467449c8ce5b391c86488441ece47b2dec4e4723956a7a2844220f688441edd0212de98ce212025d10883db2cce5b,0x41dc2bfb8dbd746541449c8e472191c91272396d4e489206a53032db1c9124077ea36a404be30e47239224e472b7ed0e472ae224e5a7203bce4724099cb7b3,0xde22510884422110884422110884422110884422110884aa55c8cfdcbcb74674489cdcf1ddee368f1d9170e472d63c68489376eb6e5cbe224e5b9d520c6489,0x881fef777437bef4e489441cb748966bd778f42e225e472de19d1272])) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6_3 := [[DO,FG,GD,GN,II,IJ],[DO,FG,GD,GI,HG,IA,IJ],[DO,FG,GD,HG,IA,IJ],[DO,FG,GI,HG,HU,II,IJ],[DO,FG,GI,GZ,HG,IA,IJ],[DO,FG,GI,GZ,IA,IJ],[DO,FG,GI,HG,HU,IJ,IP],[DO,FG,GI,HE,HG,HU,IA],[BN,DO,FG,GD,IA,IJ],[DO,FG,GD,GI,HC,IA,IJ],[DO,FG,GD,GI,IH,IJ],[AH,DO,FG,GD,GI,IA],[DO,FG,GD,GI,II,IJ],[BX,DO,FG,GI,HU,IJ],[C,BP,DO,GC,GE,IA],[C,DO,GC,GE,GN,HD,IA],[C,BE,BP,DO,FG,GE,IA],[C,BE,BP,DO,GE,IA],[C,BE,DO,GE,GN,GR,IA],[C,BE,DO,GE,GN,HD,IA],[C,DO,EV,GE,GN,IA],[CX,GC,GE,GN,HD,IA,IN],[CX,DO,GC,GE,GN,IN,IS],[BZ,CX,DO,GC,GE,GN,IA],[CX,DO,DR,EA,GN,HU,IA],[BP,CX,DO,FG,GE,IA,IC],[A,BP,CX,DO,FG,GE,IA],[BE,BP,CX,DR,GN,HU,IA],[G,BE,BP,CX,DO,GE,IA],[BE,CX,DO,FT,FV,GN,IA],[BE,CX,FT,FV,GN,IA],[BE,CX,FV,GE,GN,IA],[BE,CX,DO,DR,GE,GN,IA],[BE,CX,DH,DR,GN,HU,IA],[BE,CX,DR,GE,GN,IA],[BE,CX,DO,GE,GG,IA],[BE,CX,FU,GE,GN,IA],[A,BP,CX,DO,EA,HU,IA],[BE,CX,DO,EB,GE,IA],[BE,BP,CX,DO,GE,IA,IC],[CX,DO,DZ,GE,GN,IA,IC],[BE,CX,DO,GE,GK,IA],[A,BE,BP,CX,DO,GE,IA],[A,CX,DO,DZ,GE,GN,IA],[BE,BM,CX,GE,HI,IA],[BE,BP,CX,DO,GE,GR,IA],[R,BE,BP,CX,DO,GE,IA],[BE,BP,CX,GE,HD,IA],[BE,BP,CX,DO,GE,IA,IS],[BE,BM,CX,DO,GN,GR,IA],[BE,CZ,DO,GE,GN,IA],[BE,BZ,CX,DO,GE,GN,IA],[AX,CX,DO,FG,GE,IA],[BP,CX,FG,GE,HD,IA,IN],[BP,CX,DO,FG,GE,IN,IS],[BP,CX,DO,DR,FG,GE,IA],[CX,DO,FB,GE,GN,HN,IA],[G,CX,DO,FT,FV,GN,IA],[CX,DO,DR,ES,GE,GN,IA],[G,CX,DO,FG,GE,HF,IA],[CX,DO,FG,GE,HF,IA],[Y,CX,DO,FG,GE,GN,IA],[G,X,CX,DO,ES,GN,IA],[G,CX,DO,FU,GE,GN,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_3 : LevelN true n48_T 6 n48_d6_3 :=
  levelStep_fast (nl := 145) (nx := n48_x5) (hintWords 512 56 [0x119ac466b1188c0e070381c4623a2224463a4001c74f5df6dcb97f0381d123a03b3474070381c0e070381ce43a039c80e070381c74071d2540e3a03b34ce89,0x388c0e070388c0e070381c0e89039acd6071188c466be201f865c11e0512043701c086f0396b7d8003a244627119ad0023e13d783b811f01ebbf2e27f5ef5,0xc381c740711f1b10074488c0f5f1181c0e074481cd66b0388c0e071188c46070381c0e071181cb5c54ff104e00e1168c1471381c09c51ff0cb5c103e0a8a23,0x381c0e074481c0e324481c0f7103f000e23e301ebc89039c80e07039c80e07038e8d66b1d01c74070381f8e3a0381c0e07038e80e3ac481c7407df99d123a,0x142285005038140e0703814b40703a8d46050381c0ecf03810083a03b3474070381f723a03bc80e070381c74071d6280e3a03ef8ce890381ce4070381f8e07,0xe41240c07e452c0549590180c01a44f467081981a72fa76a29142045168404845121148a24121148a45229f65a143ec9e8a27bec9e8a27bed144f45229145a,0x1008564b21e45164b2100829e211007c3e1f018069c49037211d4d0180c92030180c06201087c421f0187c06030180c060324c65b7186dc60071801c54074c,0x701a472391c8832030c8e6a551e41240c190f9244820109503e221c8603e4927080421f1087c30330fd4078182493a3418100843e210f87c3e030c87c9224,0x3d89d103874389d03943a21c0303c38335a1e0644619100846a1f0cc6ea80603122a606030180c490c924331b928d452281181832191a8380d23922ec0c06,0x70381f4c220f81f4a07e4f2748b20180c1e0f592c80e07122c8a6b22989c48b2d0ac806b2594d41e22c9634071803722c6b20181c0e22]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6_4 := [[DO,FG,GE,GN,IL,IO],[CX,DO,FG,GA,GE,GN,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_4 : LevelN true n48_T 6 n48_d6_4 :=
  levelStep_fast (nl := 145) (nx := n48_x5) (hintWords 512 56 [0x180c3fb11d01c74070381c74070381c0e071d01c0e3a03968b45a]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6 : List (List Nat) := ((n48_d6_0 ++ n48_d6_1) ++ (n48_d6_2 ++ (n48_d6_3 ++ n48_d6_4)))
theorem n48_l6 : LevelN true n48_T 6 n48_d6 := (LevelN_append (LevelN_append n48_l6_0 n48_l6_1) (LevelN_append n48_l6_2 (LevelN_append n48_l6_3 n48_l6_4)))
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 258 = n48_d6.length := by decide +kernel
def n48_d7_0 := [[BE,CX,DO,EA,GN,HU,IA],[BE,CX,DO,GE,GN,IA],[BP,CX,DO,FG,GE,IA],[CX,DO,EQ,GC,GE,GN,IA],[BE,CX,DO,EQ,GE,GN,IA],[BP,CX,DO,EQ,FG,GE,IA],[CX,DO,EL,FG,GE,GN,IA],[E,CX,DO,FG,GE,GN,IA],[CX,DO,EQ,FG,GE,GN,HD,IA],[CX,DA,DO,FG,GE,GN,IA],[CG,CX,DA,DO,GN,HU,IA],[CX,DA,DO,GE,GN,IA],[CX,DC,DO,FG,GE,IA],[CX,DO,FG,GE,GN,IA,IF],[BE,CH,CX,DO,GE,GN,IA],[BP,CH,CX,DO,FG,GE,IA],[CH,CX,DO,FG,GE,GN,HD,IA],[CX,DO,GC,GN,GV,IA],[BE,CX,DO,GN,GV,IA],[CX,DO,FG,FX,GN,HU,IA],[CX,DO,GC,GE,GN,IA,IJ],[CX,DO,GC,GI,HU,IA],[AF,CX,DO,GC,HU,IA],[CX,DO,GC,GN,HS,IA],[BE,BY,CX,GN,HU,IA],[BE,CX,DO,GE,GN,IA,IJ],[BE,CX,DO,GI,GN,HU,IA],[BE,CX,DO,GI,HU,IA],[AF,BE,CX,DO,HU,IA],[BE,CX,DO,GN,HS,IA],[G,BP,CX,DO,FG,GN,HU,IJ],[BP,CX,DO,FC,FG,GN,HU,IA],[BP,CX,DO,FG,GE,IA,IJ],[CX,DO,FG,GE,GN,IJ,IN],[BY,CX,DO,FG,GE,GN,IA],[CX,DO,DR,FG,GN,HU,IJ],[G,CX,DO,FG,GE,GN,IJ],[CX,DO,FG,FZ,GN,HU,IA],[CX,DO,FC,FG,GE,GN,IA],[CX,DO,FG,GE,GN,HD,IA,IJ],[CX,DO,FG,GE,GN,IJ,IS],[CX,DO,FG,GD,GN,IA],[AH,CX,DO,FG,GN,IA],[CX,DO,FG,GE,GI,IA],[CX,DO,FG,GN,HG,HU,IA],[CX,DO,FG,GI,HG,HU,IA],[CX,DO,FG,GD,GI,IA],[CD,DO,FG,GN,HU,IA,IJ],[DO,FG,GN,HU,IJ,IK],[DD,DO,FG,GE,GN,IA,IJ],[BP,DO,GC,GN,HU,IA,IJ],[DO,GC,GN,HU,IJ,IN],[DO,GC,GE,GN,IA,IJ],[DO,GC,GN,HU,IJ,IT],[DO,GC,GI,GN,HU,IA,IJ],[DO,GC,GI,HU,IA,IJ],[AF,DO,GC,HU,IA,IJ],[DO,GC,GN,HS,IA,IJ],[DO,EA,FG,GN,HU,IA,IJ],[A,DO,FG,GN,HU,IJ],[BE,BP,DO,FG,GN,HU,IA,IJ],[G,BE,DO,GN,HU,IJ],[BE,DO,FG,GE,GN,IA,IJ],[BE,DO,EA,GN,HU,IA,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_0 : LevelN true n48_T 7 n48_d7_0 :=
  levelStep_fast (nl := 258) (nx := n48_x6) (hintZip n48_h 3535 (hintWords 32 102 [0x210802008421f6bfa0b82108421084210e821d7bfbfc361d877adff41d877e7fde1785fa7fde1c876fdbc21e4e7cd7ffa1082108421350d334c541082208822,0x3df87828407ffffe0847fff087e1087ff0fc3f87e10f8421f842000000afc006b40008400085a10042108420ffeb0001ad043f0f842108000001a00800100401,0x10003da07bfff7fde8fbf7f7ede8dbc1f8000d6821f87c3f087e1fc3f00843f087e108020084210bbdf878210875ffe821deff0fc0210ec3bfbe0f0fff00bbff,0x2ffbfef085e10bc0f380084000f681ef0bd0fdfdfbdbde8dbfe101feb6afffffffff9fffffce7f9ce7ffce738108000ff03d08780ff380e73fce7ffc0f38008,0x3fffffe1707ffffc210842108421fbfef0bc2ffbfef085e10bfffdfffbfeffbfeffbfeffb7ef6f0844c1318c130cc8b26cfb3ec1302c0b18c6318cfbbeffbc2f,0x1c87a1e039fe7f842109fe739ce039fe73fce7f8000003ff00252003ff0002100421084200000068020004010042008400fffff003ff07fffffc3f0803f07fff,0x18c63181607f0ffded7c3f087e1ffc3e087c006b41ff86100c21f843e10041ffc21bff9ff7fde17e9ff785effc1efdbe0f3bdef7bde17bde73a00807c0707cff,0x3410e82108797dab9bd6f9ae6f9be6f9be6ffbd6ffa0ec3b0e43bdef7ffffe8fa3e808501fb3ecfb33f667ec4311ffffff087e1420390859ffa99f67d9f62181,0x11ffffff8060184210fc3def7ffff7e052fe1f87e1f87cb08150861196635ac62c0c621881310c631816318c10982630cc6318c6339afeb9fff3410843ae7ffc,0x84fffe4f93ffffffffb3e467c8cffd9ffb3ecffc84fffeaffd5ffabf75299f229846118467c8a6114c633ecfb08cf93ff0c11f47e1f297f0ffff987fffffd10,0x3eafffeafe54a67c8a6119922984611846318c61184f909f6118467fecfffe427c21086e10b3e45308c2308c6318c2309f411010a0214218c405014048c0b11f,0x273e7273e7fffffff3bcd539f27c9f27c9f273e294a5294a5267c5727c9cff7fdff7fdff79fd5f9e55352bff213ff213ffffff9fb08c23339667eccb3ff213ff,0x2a0dd5cf9665e4f859a7fc994bffdfff17c5fbdd5bd8601f87f0f94bf87f5ffc35ffffff840300c0308421ef7bffdfb70297f0fc3e5840bf7c1fbdc3fffc3fc,0x27f9f3fffffffe4e7cffd5fffd5f9de6a9cf93e4f9f9ab93ff27cfcf939fffffffffbfd5755e7f57e77e16732f3ffffffffff8599a7fe69dfffffafce7ffabff,0x39ae4f93e4f93e4e7fd7efaffeff565579fd5f9f273e7273e04210cef354e7c9f27c9f27c9cff7fffe1b867ffcf939f02108421084210cf81e4fe10ff939f2fc,0x2b00c030843f080000fffe0f83f0043f0f96102860100650014bf843e50141f0098c07d9823184ef485e6a7ae4e7cd7ffffeb939f35f56bff57e779aa73d7e6a,0xa039c000a208902006b40f421e739ca0afe0739c27394e73fcff3fce7ffcfb3fce738610840ff39ce739cff3fcff3fcff3fcff3fcffffe0d0365007fff843ff,0xff39d0739fe539ffb39fe73fcff3fc6318fff18fe6f986329706fe3ff360dfc1096b7c7f1fc7f1e2d6c7ec4b0c64fffe3fffe3fffff39e10ffe1087e1f817ff,0x3ff7fde1fbf7f7bdfb03d157edfffb08cb31ad631606310c0118c6302c6308457d821304c6118c6318c61ce73ffe7420ffdff7ffefe73fcff3fcff3fcfbffcff,0x16b07cff3fcff380eb01fe73824701fe701c1ff9f7f3fcfffffe0f9ce701c0001fe001fe0f9fe7f9fe769cfff9c32fc1abfffe7f9fff79d0f380084000f681ef,0xe76fcff69fe7f9fff3ffe7f9cff6b5ad3b5ad6b5ad6b5ad69fedf9c000016002c0092c0039c00948005ac0039c1204bf20016b07f30ce600f9fe7000ff0016b,0x24d001a0900073801290012900073824097e4004a40ffe1ffc01f3d4e0048f2f80123cbe0f9fe7ffcfff9fe73ffe73fdad6b7ff3fcfffb5ad6b7ff87ff03fcff,0x252fca5ffb3ecf8000003e0fa95ffabea8fd8460fe494bff41096035bf6ac1294bf297d0c40e40609820000007c1f52bff57d5f62183f90a5900120024004800,0x186300501592002400480090012900073801290012900073824097e4004a40ffe1ffc01f3fce0048f2f80123cbe0f9fe7ffcfff9c042001f97e5204a52,0x8418ca320c8318c8418cbff97ff26084c108421098260982622320c8318c8418d25494a529538224983014028000003e006018000a5014a563011b0083202c0,0x13ff97e5294a52fca563145b1485216c5f97e52958ca14bbd96052c21ef97fffc0a5294a52fcb039cb5014ff3941f014bf294002fc1ff94a520c841906420c63,0xa5f94bf2fcbfffc9d211244908952884528a52148951484528bff97ff27c84490842109ff93ff2149f4a52a490892a4a929525f94bf4a7bf528aa294a5ffcbf,0x3e5ffffff93e4ffffffffffffca5f97e529085294a52ffe5f94bffffe5817ff297e52fbff843ffffbffffbffffe10ffbfffffdf297ffffffffc0b02ffc5ff8bf,0xbff949f217ffffffffffe5296c527c9fb7fffffffffb18affffffb3ecfb3ecf94aa52beafa92a2ffea2dd442ffff214bff94bff909ff94bf2fc9ff97e52fca5,0x842ffff2ffe5fb185294a557c8a5318a57c84fabeaffc9f27ffffffff6298cfb19f233e467fecffd9f67d5f633ff57c8a27d5f57d4affd5fba94afa95f5158c,0x9f27ffffffff6318c67c8cf919ffb3ff67d9f5319f57c8a27d5f57d5f57eea52be45298c52be427d8c6319f233e467fecffd4c6155f2289f51545ba94afabe5,0x3e9c609f2606421304c1304c6085c131827f18303e0b8000003e0c0000c001763011b0083202c000000027006300007c1fa7d85f815f22beaf909f5298c52bff,0x3f8c5f18c6318c6318c60b8c6318c7ff8c6318c6318c63ff4fca5c7cb8f8005660a018c8418c6321063fffffffc6421304f9304c63e4c131818c8418fe9fa7e9,0x3dfffffff7fe52fffffffffffffff97fff97e73fc1f3fcf507c052801ff80a5ffef79cef7bde73bdffffffffbfe73ba7e9fa7e9fa6f8c6318fe318c63f8c6318,0x18d7bdee52fff79cee9e527f9ff9fffff8c5ef4fffff2fcbfa62982e0b8297f4defff297fffffffffe1f]) (hintWords 512 56 [0x158f07628140a05021140a05027140a05028138a03219140a05032140d86c28198d46a33140d068309c8c85028140a05029138a050280c8944819108643219,0x141008040201148a40201148a40201148a40201148d3a200948240201008040201008c481e1008a461b0844e4013ce48028219088028140a05041201008040,0x170d4662e188c45c33198c05c2e1a8cc4e272709c4e29140a09a281409c963c2508442490c8d8804021900802b209008045229148a27201048028201005040,0x2a180c0543014cc0612814cc060140a0a8532a4f06a331a8cca13b2e1606c36280d86c32180c05028180c0b65b180dc6e371b8dc6e19170cc6233188b86631,0x33198cc66170cc5c2e1994ca854198cca82e170ccca332a194ca64170b8c6353198c5c2e180b85c2e310b8a62e2a14ca85429950a65329954a654299505c2e,0x249249340249249219248667c4924980c04913124926a351a4d25424d00933f0c8667c3233970b13d128c8ce67338c8643210884d0512c1627a5133198cc66,0x139ba874228924933e32924ca65131b4da49369b4da6d361b0326c361b0d86c13124a24924d04924930180926030098c06035124d45635124d46a351a89251,0x3c1e0f2381c0e070381c0e0f0381c1e0ef462e1627a323a9d48040201ca8a7121960802b229148a45229148a45140a28827138a687421389c4e281409c4e27,0xa309ce4679d9c88a45229148a45271004e2715900803c1fd0cfe36a408473483f10c7e7d3e508f436229148a453d9ec8a45159b8e5473d8acf63fa38fcec79,0x13d2a80322994c4e40201008041201004e402010080832051481449f8ca785e4120c804020100808220900804020101033e15a0080402010080402010ce549,0x33960f67b10d36986e3909042582c534b14ca5d0464532989c8240201008041201004e522952cc060351a8c0602994c4e6013980c052a5180c0602994c4e60,0xaa54ea45b2816ea2502c160b05b48a44a05b2816ca05b4916cb6922d9429f4e2816ea09112244b058a796116582c22cb08b28099154e2c224b08944a24b05b,0x44941128928225128930182b0894422026884423cbb5744a211088ab2211088442213a8844221108f4a2213a89442211088442211088130c0603028554a050,0x17141402ead8b912594fa7eb489522914a594fa91128944980c060170b8c06030564c04f282805d5617140b29f2827eaa892804d125b2c1611258a916d1289,0x37d704c2444890c858170b91e2eab8b8b65944a9aa45b54a3cb25b5496d5089328b85c6532994ca30170b94e502ca5d4e59170b8a02e17140a0504b940c22e,0x4908464321099ec02410a44429119086bc7b3d884e45b1089160ac5658d6079562b2be24585702762b0d82be8909d74483f562b2bc3f1faad58acae891568f,0x120904c265a960b0b5135944813125911232190c8642133ad0b03210886c6213d884487b120852421])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_1 := [[A,BE,DO,GN,HU,IJ],[BE,BP,DO,GN,HU,IA,IJ],[BE,DO,GN,HU,IJ,IN],[BE,DM,GN,HU,IA,IJ],[BE,BY,GN,HU,IA,IJ],[BE,DO,GE,GN,IA,IJ],[BE,DO,GN,HU,IJ,IT],[BE,DO,GI,GN,HU,IA,IJ],[BE,DO,GI,HU,IA,IJ],[AF,BE,DO,HU,IA,IJ],[BE,DO,GN,HS,IA,IJ],[BH,DO,GN,HU,IA,IJ],[DO,FG,GN,HU,IJ,IM],[G,DG,DO,FG,GN,HU,IJ],[DO,FG,GN,HU,IE,IJ],[BN,DO,FG,GN,HU,IA,IJ],[DO,DW,FG,GN,HU,IA,IJ],[BP,DO,FG,GN,HU,IJ,IN],[G,BP,DO,FG,GN,HU,IJ],[BP,DO,FC,FG,GN,HU,IA,IJ],[BP,DO,FG,GE,IA,IJ],[BP,DO,FG,GI,HU,IA,IJ],[BP,DO,FG,GN,HS,IA,IJ],[DM,FG,GN,HU,IJ,IN],[BY,FG,GN,HU,IJ,IN],[DO,FD,FG,GN,HU,IJ],[DO,FG,GE,GN,IJ,IN],[DO,FG,GI,GN,HU,IJ,IN],[DO,FG,GI,HU,IJ,IN],[AF,DO,FG,HU,IJ,IN],[DO,FG,GN,HS,IJ,IN],[BF,DO,GN,HU,IA,IJ],[BR,DO,FG,GN,HU,IA,IJ],[G,DM,DO,FG,GN,HU,IJ],[DM,DO,FG,GE,GN,IA,IJ],[DM,DO,FG,GI,GN,HU,IA],[DM,DO,FG,GI,HU,IA],[G,BY,DO,FG,GN,HU,IJ],[BY,DO,FG,GE,GN,IA,IJ],[BY,DO,FG,GN,HU,IJ,IT],[DO,FG,FV,GN,HU,IA,IJ],[DO,FG,GN,HU,IJ,IR],[G,DO,ET,GN,HU,IJ],[G,DO,DR,FG,GN,HU,IJ],[DO,DR,FG,GN,HU,IJ],[G,DL,DO,FG,GN,HU,IJ],[G,DO,FG,GG,GN,HU,IJ],[G,DO,FC,GN,HU,IJ],[G,DO,FG,GE,GN,IJ],[G,DO,FG,GI,GN,HU,IJ],[G,DO,FG,GI,HU,IJ],[G,AF,DO,FG,HU,IJ],[G,DO,FG,GN,HS,IJ],[DO,FG,FZ,GN,HU,IA,IJ],[AS,DO,FG,GN,HU,IA,IJ],[DO,FC,FG,GE,GN,IA,IJ],[DF,DO,FG,GE,GN,IA,IJ],[DO,FG,GE,GN,HD,IA,IJ],[X,DO,FG,GE,GN,IA,IJ],[BM,DO,FG,GE,GN,IA,IJ],[DO,ES,FG,GE,GN,IA,IJ],[AA,DO,FG,GE,GN,IA,IJ],[DO,FG,GE,GN,IJ,IS],[DO,FG,GD,GE,GN,IA,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_1 : LevelN true n48_T 7 n48_d7_1 :=
  levelStep_fast (nl := 258) (nx := n48_x6) (hintZip n48_h 4200 (hintWords 32 102 [0xbc2ccb32f0bf2fca5297e9f94bffe0b8bde73bdef79cef7fffffffeff9cee9fa7e9fa7e9be318c63f8c6318fe318c63f8c5f18c6318c6318c60b8c7ff8c6318,0xbf4dd3334e699a6734a9539a9452ccb34a8b39a945ffcbffa5295267349525494a5295389cf0954e74fd3f4f94b44fd3dfa945514a52ffe5514a5294a52ce6a,0x38a5294a5295754d53ff2f39df97fdff7fdff754d4aff53352a7352b939f14554e7f57d45e4cb3e17ff2ffea4a53c9a67c49525294a554e7fe5e734f2ffbfee5,0xbf297dffc21ffffdffffdfffff02c3e5ff8bff17e52fca5f97e5ffe1ff7fffffbe52ffffffffffaaf352a7352b939f14a9cd4abf27f9f3fffffff4a53c54e6a,0x145516eabdeffbfef8be15799a73fcca59cca5ffe73ffca5294b39fca5294a5294b32ccbf2ce65294a5294a5297139e0b79ce9fa7e85294a5f97ffffcb02ffe5,0x15f9cfeaffd5c9aa7c57d5f57d5fbaa6a9ff979cefcbfeffbfeff55d4aba95f516732df859fe65e7fffffffff94a5e167f9ff9ffffffffff39a8bf5154a57d5f,0x3eaba9579a9539a95c9cf8a54e6a2ab9354f8a2a8aa9cffcbce77e5ff7faaea57d5c2ce65e7fe5ffca5294bf2dcaabcd4a9cd4ae4e7c57d57e4ff3e7ffffffea,0x129000a9000a505314c03184e000c5000c14054e129c2af357d5c9cf8a54e6a55f93fcf9fffffffa9539abeae4d53e2beafabeafdd5354ffcbce77e5ff7fdff7,0x841822020c8018c841801f002a026084c10842109f200852022020c801908301520014a04a489214c632940528000000a280aa0140028000f801f024a92a405,0x84c109f200852006420ca020c80014a0014a029485217ffffff5ffc0000129fa529fb189fa7e9aa7184b3ec4e129ef4a500129b6124fa6c420c841900420063,0xb863305294a5294a56146a0280a0000007c00f80a502be0528a08d80419016000000030c601401908419063210600108018c841822020c80014002808421098,0xffed8290a5b13a5528a529525514bff97e900145294a5294a5290642c4a4228bf2fca5290942955f528a0fa805294bff97ff002c321491b1405f800319580,0x205816a02ffc007cbff83ff2ffe5f9405f80a00140007c1f000a0283ff2fffd044986301ffd7f5afff5ffc00003e9fa7fffb19ffffff4a71f60198c03ffff4a5,0x80000000001f6300a0280a014000001f003e02940a0140052bea0306c0022001064000000000060c0007d8c0281ffffff043e0a801f003f087c1fad6a007fe0,0x8420c8418c6420c632106318c84f8fe32ffe5ffc83211242108425c97214971c46348d25494a529529224855014050000003e007c00503e00294a6301100083,0x318c12e9211294a5294a529c60892631822498190841906420c63210631908318c8418ffffffff20c84b90842109725c9725c63210631a46a5294a5294a21144,0x3c7f9fdff9cffffffff7ce7ffbe73fea52ffffffeb5f7e073fcbf296a52fcbf2ffe5ffcb7b9097bdee425effffffff908421304c1304c5c8426084c1304c60a4,0x3ea51144f8c7f18c63f8ca419063a8ca420ebffd7fffd4a32906418c65ffffffffff2107725c972509400063f8caafabea2a8aa51fe73fce529ca7f54a73febf,0x1455288a21463210a31d475a96bf2dc84294a528c83213e31906420c6321063f8c8320c751fffffffe41909721084212e4b92e4b8e2318c6427c7f1abeafabea,0x3e3f8c8320c6321063fffffffc83212e42108425c9725c971c463190831abeafabeafa944513e41908320c8418c6420c641909721084212e4b8e2318c8418d45,0x640580000000c3180180ac31a6a54e6a57273e28b39a945e4cb3e17ff2ffe99cca9e4d33e24a9294a52d313c73189e314c5314c17054e129c106420c8321063,0x3ff297ff294e718c63f8ffff8c7fbfee963077fa53f1a7e9fa7e9fa7184b3ec4e18c18c6588c6322496c0c9f4d89d028050000007c00f8005280a52b1808d804,0x63fffe52dca3f8ca5294a52fcbfb94a528fe3297e5294a5297ff294a31ffe52fe0529610f7cbfff8a7394a7f9ca52ffe529605a80a7f9ca0f80a5f94a0017e0,0x7f1c7fffffff8fc63fc7f7fdff7fdff118fe3f8e3f2fcbff97ff2fefff97fff97f118fe3f8e3f2fcbff96bf2ffe5ffca318cb128c65897ff297ff29465197ff,0x21087ff0840a507cf03d41007cb02fc1007fe0ffe1f39c6318fff18ff7fdd83626fffffe34ffffffffffe3ecfb318fb18318cb118c64f93ffb12d8192231c4b1,0x314c14ac2e13f662f7a53f4f800005314fe06318c631c4632947728c83217f7294a01fc7ff83e3283ff003ff053ffa1090fc2052fe1f843fffffff394e581fe7,0x63210608ffe3ffc7f27c60fd41fa83f8fff1ff93e4fe3e0fffffa03e3f806420c1ff801ff8298ffff831af7bdfffffeec65e36f9064fd81ffffff07d85283f4,0x2d6b5b18b6316bfc1fb82f707ee005400a82f806300f8000c02b805fffb83ff003ff06018fe018c6300c601806305c60180631fc6300c631fc6083ffc6407fe0,0x2ddfdbf6fd8bf2dbf84dadfb62df18c634fd3f4fd3f4ff1fc5bf6c6318c0c631fff6c5b16c598c1dbf6fdbf6fe2d667d96b1098b62d6b12d8b62d8b62d8b6136,0x2d62dad6b62c318c7ffdb16c5b04262d8b586c65bf6fdbf6fdb16b33ecb5896b6316b5b16b5bf6b7fe31fffff8c7fffffffffffb62dfc7ed8b7f1fb62dfc7ec3,0x3ecc3318fb30cc606c60fffffffffff1867d98c119861304c1304c130466184c609fc106318eb5ffea3632dfb7ec4b5b1605ad805ab665998b5ac9fdb16b6316,0xe7fd7ff39fffafebfffcfffd7fffd7fffffffffce7ffebfafebfffffffffffffcff3ffffa97ff2d7fffffffffeb5ffffffffe31b18318c6c60c7fffffff8f0c,0x8320c64f8c911906327c6418ea3fb183afff5afff51fffffffffffd8c18c00f819f65c1ff8198660181ffffaffe9fa6ff18c63193e5192d8193ffb10001febf,0x75afeb5fdfecab3fffd7e32318320c832446418c9f190a320c6418d8c18c751fffffffe36318367d9f65fff67d97f8c6c67c7ffffffffff7fb3ecf8c8c60c83,0x7fffffff8d8c60d9f67d97ffd9f65fe36307ffffffffff7fb3ecf8c8c60c8320c83193e32446418c9f19063630631b18c1b3ecfb2ff1b183fffffbfd9f67c75,0x4a318c63236630646300c0300c6318c2b3ec6118c63284ffd8c6318323191b319ffb19f031856018cf918c6318c4b18c63284a108afb3146518c1fc631b183,0xa52fe0007ce00540007c0007c00003ff003ff000a0deffffffffffffff9cfff9fe7fffe0f9fe7a83e029400ffc073fffffffff2fcac2318c6008007c8c6318c,0x3e7283e0297e5283e5ffca5ffca5003fff9cfff83e7f9fe0ffca52ffe0ffca0fffff297ffffffffffff003e0ffc00280bfffc05000100000007c1f000a028000,0x3e007c1ff83ff017e0f83e0003e000000f801f07c05003fff80e0a8000f8000f800007c1f07c1ff96052fe1ef97fff7fe52fc0528005280a581ce5a80a7,0x3e0fffe007fe0ffffffff7bfffffffffffffff0001ff83ffffffffffe73fc1f3fcff07c05283ff000bff9760f8000f8000003e0f8000003ff01c150001f0001f,0xf801f07c0007c0007c00003e007fe007fe007c1f043e0017e0ffc1f39fe028005003ff01fe0ffc1ff80ff07fe007ce7f83e73fc1ff801ff83e03fce0f9cff,0x3e0f8000ffc00383e0003e0]) (hintWords 512 56 [0x132e8a2582c5b4a2b95cae572b95cdb2d6582c5a8b0b65b2d96c582c5a4b026130984c8ab4160b058b35951213122c158acb3ac0f2ac5659848b0b22aec561,0x3018142a1130996626130984c26498984a2519092ee2433ddaeb74b9890cf7233960b058b6da84969b4092e37019084436710884482410dbc436e109412291,0x60b0582c160b0180c01209048244bb004826289453e9fbc944c16c30180c0603018142a150a85422413090a29f1227eee51120984c512c160a258ba146f16b,0x2dab1585b09b098427aee02fe58ae960b08abf5f58f7c631caf689301bcf2793c9e558793cb08f25b5604ef458379604858132fca2bc5fdd0a26532994ca65,0x1fe3718582c62cb18844995838844df942271389f1589c461d1383c1225137fc36170968b0539137dbd9607c6e3760f02c444a27048944e0584c2afa26f889,0x4fa7f323f1f960b03f2c6587f9ac6180c02b06664e472cc65f2d952c160b15ec799cce67ca19f2667c762eff92c8da4cf4fc832960c964e3d60771f960b18e,0xce885225bd0e81599f56341a4d22dab112c209b473c892c1633a582c335003f1fa032c3f32994ca6532a5d0d9c1f8fd3e9fcd8ff1a6030180c0603009cdc3f,0x30634c06030180c1a7305b0c06030180c06043180c06030180c06030180c09f4fe8d3e9fd3680c1a5c6692d627301b8dc284568f4458cfe2ed43206678dc72,0x441d75fae3beb4b858d61df1d6d190acdd7b391c8425b108ff583f6ab58f2796b1e558792d9e584794484cf2793cb44f3ab4fa7d3e9fd527f42604fa7f53a8,0x44221108844221108844221108844221108844221108844220de6f44221109d44221105028221105839378e4c3d8ec0a026131404c88443614672392211088,0x1fee8a1b9dc1411eac566dd1ee0db23d1ee0d93836ab147943688f3cab159802858ac28f1fecd585b6122426aa6fb7d60df6faa954c2616c0ddb2442211088,0x61ec567bdf1ecdce73d96ce4ad397095a7bde578f7b7d99edcc3f1fb9b823f1ff007e791f9e70279731e77fb6df224b6acdeab3785b56225841347a3d59bb,0x56718b6895233d9e13d0224f27944f29126e74a2770c2e4f238fc62d8fd225b3df04f65b3d96cf6922dab4b7c556eb33f8261308b7c4e196ec67b2da44b67b,0x66eec7ee3718fcf23f3cb8d4ee361309c6e33cb08f3ba448fd1289e6a247ecf67a919ecfd0a24f23f3ca24f3cc3cb3d48cfe5ee5843f44f2512c22d8fd5889,0x33ad07e2110f04f67b2d884567b3d884e42133e0dcc21490879dc0e79679c583930f7ee51f96c7e8940718b63f7239152e47216cf23f3ca24f2803cb9152e4,0x3975842912d8adda72ea9c8e472391cba858391b8e472e99c8e4723970dd85b109c842ecc8e170872b8540505b2df4883d16274042912d8c86421338c86421,0x391c8b6212d96c42723d9c8f67210884b63219714f62119775202133ba3b0212df7056cbed96f24cbb896fb5d92c084b67214228e47239710e5d8c375c7c6e,0xf15ccb672061c8e5e1391c8e472f01c8e472ef96cce72391c8e5de396b74587391c8e472395c8ce5ba896cce7219084e4722d884e4b4391ecf62110884ce89,0xad01e320a03c03f391c8183f2d96cb6212de5501d3])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_2 := [[DO,FG,GD,GN,IA,IJ],[AH,DO,FG,GE,GN,IA,IJ],[AH,DO,FG,GN,IA,IJ],[DO,FG,GE,GI,IA,IJ],[CA,DO,FG,GN,HU,IJ],[DO,FF,FG,GN,HU,IJ],[DO,FG,GI,HU,IJ,IT],[DO,FG,GN,HS,IJ,IT],[DO,FG,GI,GN,HG,HU,IA,IJ],[DO,FG,GN,HG,HU,IA,IJ],[DO,FG,GD,GI,GN,IA,IJ],[DO,FG,GI,GN,HU,II,IJ],[DO,FG,GI,HG,HU,IA,IJ],[BN,DO,FG,GI,HU,IA,IJ],[DO,FG,GD,GI,IA,IJ],[DO,FG,GI,HU,II,IJ],[C,DD,DO,FG,GE,GN,IA],[C,BP,DO,GC,GN,HU,IA],[C,DO,GC,GE,GN,IA],[C,BE,BP,DO,FG,GN,HU,IA],[C,BE,DO,FG,GE,GN,IA],[C,BE,DO,EA,GN,HU,IA],[C,BE,BP,DO,GN,HU,IA],[C,BE,DO,GE,GN,IA],[C,BH,DO,GN,HU,IA],[C,BP,DO,FG,GE,IA],[C,DO,FG,FV,GN,HU,IA],[C,DO,FG,GE,GN,HD,IA],[C,X,DO,FG,GE,GN,IA],[C,AA,DO,FG,GE,GN,IA],[CD,CX,DO,FG,GE,IA],[CX,DO,FG,GE,GN,IA,IK],[CL,DO,GC,GN,HU,IA],[CX,DO,GC,GE,HI,IA],[CX,DO,GC,GN,HA,IA],[BP,CX,DO,GC,GE,IA],[CX,DO,GC,GE,GN,IA,IN],[CX,DO,GC,GE,GN,GW,IA],[CX,DO,GC,GE,GN,HD,IA],[CX,DO,GC,GE,GN,IA,IS],[CX,DO,GC,GN,HT,IA],[BE,CX,DO,FG,GN,GQ,IA],[CX,DO,EA,FG,HI,HU,IA],[G,CX,DO,EA,GN,HU,IA],[BP,CX,DO,FG,GN,HU,IA,IC],[CX,DO,FG,GE,GN,IA,IC],[A,BP,CX,DO,FG,GN,HU,IA],[A,CX,DO,FG,GE,GN,IA],[BE,CX,DO,FG,GE,HI,IA],[BE,CX,DO,FG,GN,HA,IA],[G,BE,BP,CX,DO,GN,HU,IA],[BE,BP,CX,DO,FG,GE,IA],[BE,CX,DO,FV,GN,HU,IA],[BE,CX,FV,GN,HU,IA],[BE,CX,DO,ET,GE,GN,IA],[BE,CX,DT,GN,HU,IA],[BE,CX,DO,GN,GP,IA],[BE,CX,DO,FA,GE,GN,IA],[BE,CX,DO,DR,GN,HU,IA],[BE,CX,DR,GN,HU,IA],[BE,CX,DO,GG,GN,HU,IA],[G,BE,CX,DO,GE,GN,IA],[BE,CX,DO,FG,GE,GN,GR,IA],[BE,CX,DO,FG,GE,GN,HD,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_2 : LevelN true n48_T 7 n48_d7_2 :=
  levelStep_fast (nl := 258) (nx := n48_x6) (hintZip n48_h 3256 (hintWords 32 102 [0x21ff8000f9fe7f83e0f97e7f83e73fffff97ff2ffe7ffc07f83e007c00fffff003e007fe0f9cff07ce7f801ff801ff82073c3e03fce0f821ff8010f83ff87ff0,0xffffce7fffffffff03fcf0ffcff3ffffffff0ffe1ffc3fffffe73fffffffe7fffffffff0fffffffc1ff83ff380fff83fff9fe7fffffffffffffffffffffffff,0x7ff9fffffc00f801ffffe0f9fe0a801f003ff003e0f83e73fc1f39ea007fe007fe087ce7fc2a03fce0f821ff8010f83ff87ff0ffcffffce7fffffffcff3ffe7,0x3f8c7ee421405f801ff8318ffff8c03fff83ff00fe029403f8005000a0f8c7f07fe0014a028c65014a0014a5280a5294a529403f80000001101400c1405c0063,0x388065183e007c041909721084213e4012e407c0419003210602fc002fc1fb93e42dfe425c17f93f707fe0ffc1f27c9fc7c1fc7cbffdfe4fe09f07c1fc7cbf,0x1402ffff2fc00003e41908320c0420c03f8c7100c6420c00f801f0106425c8421084b9004f901f0106400c84183ff003ff07ee4f93e41908320c0420c0319083,0x3ff003ff07fe0f821f0021f07feafa9456159f57e3629064fd81ffffff07d4a297fffffff2b0a3503ff6619851545528000001f07d4affd43f807f07ffffffec,0x6021011000832001f0001f000a30440007c0007c002106025c80218801940307fe0017e0fffe0ffc00383e0003e0003e0f8000f8000003ff0001f003e007c00,0x140f800a57d40880041900000000003ec6014057d4a50d9f6555f883e4193e007fffffc1f57ffffffffffffffb3ecfabff57d4a0000007c1f52bff50c030001f,0x3ff003ff07ee4f93fff9fffffc00f801ffffff003e007fe0f9cff07ce7f801ff801ff821f39ff0f80ff383e087fe0043e0ffe1ffc1405014000000f801f07fe0,0xbdff7e4f93fffff7bdfc07383e0defffd801bf83fbdff65decfb38c6418c841806021060f8fe31c400f801f010842106425c84f9004b90031909f1fc0419000,0x3ff07edff83ffffbdfffbffffbfff7ffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb1096fffffffff6b1bff,0x3ffffffffffff2f793e4fffe4e7cfffffffffffffff350dffffe6f9a8634cd3fffdbfeffbfeffbfefffdfffbfec073801bf801bf837bfeffbdef7bd9f67fffff,0xdf49be93180630006300c631be637fffffbdfffbffffbfeffffffffffffffedff7fdff7fdff7fffffffff7fdff7fdff7fdef7bdffffffffffff939f3fffffff,0x2b5003ff003fe003ffffc1fffffff8000003e0f801f07c1fffebff83ff07fffffffff83ff0000000000003e007c00fa400fa400ffc00f9800f9800f9806,0x3ffffffb000bff9fe701ce0fffe0fffe0ffffffeffb003e0ffc00f83fffffff3fcfffd884b03fffffe0fdbff01a86fd8df4fedfa5000000df37ff431886218c0,0x37203f7b78761d8000001a00800f004010802106c0107fe00037b07ffffefe039c00dfc1fd801fdff7fdecfb3ffffffc1ff801ff83ff01ce0f83fffffe0ffffb,0x2142037087ea67fec533ec0b10c6318c0b02c7bd00403c0383c7fb90f43def020e138421084e739ce7f9ce0000007fc007c800084000840178421783fbfc000,0x101407dfff82e0a3e8f2108423ff47fe1087e10842108421f843effff0f042840430ffff0423e1087e10fffffa3e8fa0214042cfb3ecffd9ffb10c47ffff8421,0x3ff87bff87e1f87c21084210842e0842108421084210843efffe80a02808501fa328f233f467e8421010843f087e142039087dfffe1efffff0a1018211f08421,0x3e8fa3fffc03f0c3f9ffe1ffffffffff0804280a03effffef85c8fa3dff7ffe0f8210843f0843ff87df87bdeffa1efffdefffdfffffff842108421f843f087df,0x9f27c9ffa3e8ffffef7bfefffe8fa33fcfc3f0fffffe7f0fffffffffff7ffe43be1085010843f47d19fe43ffffe10843f0fc390fff0fffe1ffbfff23e8fffff,0x34ffbc2f0bc2147f280bf7f7ef6f03fe003da0021007bd08dbf6ff109f41101404280fd0441119fa33f4210809081f843f0a101c8424f93e427c9f27d0821108,0x3e0383ff3a1e809de779dfffffff3a01f3fffff9ce739cff085840104005ac000000fdbe007c0600800b001617c21ffc2208bff0fc2100021407ff087effbfef,0x3c10843ffffe10fc280fd010ffe10c3f0ffbfff05080fdadf842847e10fffe77fdff7ffeff9cff39cef901e80a1e003da07bfef3bcefffc82006c8091ef40100,0x21ffc21ffe1f87dc1084210841ff800d680210fff087c01083ff0581ff882207dfefe7dafff41084280e5010fff0fc3e0ffc006b400420010a11f843e177bff,0xc6321063210610854108421084240902109024084210821e4e7cd3bfffff5f08421a0681f87e10a101108d434cd3318c615048409020a042423dfffbffffc3f,0x421084210842108421084210842fffcffbc2fd3fef085e80fd017efefdedeffbd087bdaf43c287bd08a52944511447fe8ffd144511ffa3ff42108318d4318c6,0x3a08421d04210e821d0421098c6a18da31b46318c6318c21084210842108411084210a94a50210842108421084210842108421318d4318c6318c6318c631842,0x2d39dbe9fa7e9fa44231be931a6699a669d842b7c5f15841b0856b7f5e7fdfffbde17bf4f7874f7ffffd3de1fbfefdfdfbdbdff7bf4f7bde17bdff7d354d0421,0x3f09a9399a669884215ad69ced69cedfffffffdad6b5bf6fdbf6f9ac69fe869d8d334cd334cd6b4c5610856108421084210ac2b084210bffe4e7cd7ffaf843f,0x1c1cbfeff872b7a00b6e9ff7bdf903dffffffbdfffb03de000000cbfefffdef085efd3fef0bdfffbdfb7edef03c2f7be73fffffff273e6bffd085f]) (hintWords 1024 51 [0x1db1c8725d5531c8721c8721b872160720847216c211c9e60ac2b200cd104cd3348378c41201e52003f16c32718800c85b16c5b2019662080335e45d0325485b,0x8078c41100721c84020c7220c721603f1c8321c9ea1c8727a4720aced1c9e8104721c9e310472100721c8721003f1c87271c8379c721c8326b84120d9762472,0x322244168d995edee7b5d45dc32554892088220c7220dec1048320c7210072100320c84072083100831c8720c9af10483101981018a20c7220c725d832551eb,0x88220882208822088220882207222088220f3220887c888310727c5f0098261c8723602709c6e1b86e1b9ef7b0417a041104417843f16041104320c9c90c889,0x60181582246e1bcf13d5f33d9ed181f63d9f5690891c8cd334957c4950fc952542655c950fdf41c9f01c9f3099561c888220881b8881b888220882208822088,0x3f7bc3f7e4a31b9f60988909c80200877d0cd335f920c830fc58224322003216c416999a201f55e08909c6e3c5f8160723d87230df73c4f17b8f63c460728f1,0x1aa21d9b805fb7ea025e4325688980489180601817e28427182003d5ff0fc6f3d86f7f9fd3c4f57f0f63d9fb3d9fa18060730f5284a1181a718060181592246e,0x2e0b8fa1088a2288a09cf9228ed0948a1b86e0fe051bdab818a31bca37f02656ca309c272008020087815ec106041048780c3f0fc320c9cd21c322243222441,0x2082283609436140300c04f2288a0a0960a0960a0300a0fc0a030228280c0282288a22a0713c8a1084f2284f2288a2288a3ec8a2284f228962288a2288a2288a,0x8a1183682425228360d88a3b4fc086093ecf81208a3e08a3e08a2284f22896140421084f140fc3f08a2284f258363f0fc0d8962288a81c8a228302288a2588a,0x46228282288a828482288a2288a2288a1208a1188a2288a228482288a3ec483e08a3e0481204612048118f83e0480944822825228f8228f82284f3e84208448,0x282288a2282709c8a2288a228f83e0f83e0f83e0f8228672284619c42108482288a8288a228252288a1188a8308a084482284682c300d836090250c83222846,0x720ac401002709c423b4de3b42b09c8a2288a3e0303e0f80c0f809c27228272282709e0a8248a81cfb2282709c8a228f93e48a09c270a0c809c2809c2822828,0xed228fc0848a3b4ed0ac272288a2288a2288a09c8a228f92288a3b48a8348a228363f08a0a0401008a09ced3e4ed2288a228ed3b4fc3b42709ced2288a83208,0x2840c35141040d50440c50408300a0500d4350a0280c02e0c4310b8310b8310b8ff0d5003fc2e0c4310b82e0c02e0d4435342109d4c3e8ed09ced3b42b3f08a,0x350cc280cc350ce0f41d07419061420e19c2853c5414c530a45414c290a4531505314e070a14e150280a0280a0330d4330cc350cc330cc300a0500cc350d433,0x20f14c35064350d42814050544504ec4e0d4350d4350d60e0cc3314c330ce08540350d4284e4960d4350d4350d4350d43525835258350d419258330cc350d433,0x2120902144a120902457211090694390e1a4270903c084210650d084210cc330d4330cc330c0500cc310c4310c4330cc350d4350d4330cc350d4350d6100d450,0x490f02406419094240a028090240a02809024138190644e40d02094240a028090244390e0a0280f1140910684c244195e142135742110d110902144c2108421,0x491391a0a84e084210cc3c1242106618084210e449860490e45685c4906517065168584915a1514c4914c531245314c29825600a02884e120a4280a21557e14,0x530643c452150916308421870490661b864491261c124490641912424238394511486c394503923a1a589148641906449125144521423961452110f0210a849,25])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_3 := [[BE,CX,DO,ES,GE,GN,IA],[AA,BE,CX,DO,GE,GN,IA],[BE,CX,DB,DO,GE,GN,IA],[BE,CX,DO,ER,GN,HU,IA],[AZ,BE,CX,DO,GE,GN,IA],[BC,BE,CX,DO,GE,GN,IA],[BE,CX,DO,GN,GQ,HU,IA],[BE,CX,DO,GN,GQ,IA],[BE,CY,DO,GN,HU,IA],[BE,CX,DO,GN,HJ,IA],[CX,DO,EA,GN,HU,IA,IC],[A,CX,DO,EA,GN,HU,IA],[BE,CX,DO,EA,HI,HU,IA],[BE,BP,CX,DO,EA,HU,IA],[BE,CX,DO,DZ,GN,HU,IA],[BE,BJ,CX,DO,GN,HU,IA],[BE,CX,DO,EA,GE,GN,IA],[O,BE,CX,DO,EA,GN,IA],[BE,CX,DO,EB,GN,HU,IA],[BD,BE,CX,DO,GE,GN,IA],[BE,CX,DO,EI,GE,GN,IA],[BE,BP,CX,DO,GN,HU,IA,IC],[BE,CX,DO,GE,GN,IA,IC],[BE,CX,DO,GK,GN,HU,IA],[A,BE,BP,CX,DO,GN,HU,IA],[A,BE,CX,DO,GE,GN,IA],[BE,CL,DO,GN,HU,IA],[BE,CX,DO,GE,HI,IA],[BE,CX,DO,GN,HA,IA],[BE,BP,CX,DO,GE,IA],[BE,CX,DO,GE,GN,IA,IN],[BE,CX,DO,GN,GR,HU,IA],[BB,BE,CX,DO,GE,GN,IA],[BE,CX,DO,GE,GN,GR,IA],[R,BE,CX,DO,GE,GN,IA],[BE,CX,DO,DZ,GE,GN,IA],[BE,CX,DO,GE,GN,GW,IA],[BE,CJ,CX,DO,GE,GN,IA],[BE,CX,DO,GE,GN,HD,IA],[BE,BM,CX,DO,GE,GN,IA],[BE,CX,DO,GE,GN,IA,IS],[I,BE,CX,DO,GE,GN,IA],[BE,BK,CX,DO,GN,HU,IA],[BE,CX,DO,GN,HT,IA],[BH,CX,DO,GE,GN,IA],[CX,DI,DO,FG,GN,HU,IA],[CX,DO,FA,FG,GE,HI,IA],[BM,CX,DO,FG,GE,HI,IA],[CX,DO,ES,FG,GE,HI,IA],[BP,CX,DO,FG,GE,IA,IN],[BP,CX,DO,DR,FG,GN,HU,IA],[G,BP,CX,DO,FG,GE,IA],[BP,CX,DO,FG,GE,HD,IA],[BP,CX,FG,GE,HD,IA],[X,BP,CX,FG,GE,IA],[BP,CX,DO,FG,GE,IA,IS],[BG,CX,DO,GE,GN,IA],[BS,CX,DO,FG,GE,IA],[CX,DO,FD,FG,GE,GN,IA],[CX,DO,FG,GE,GN,HD,IA,IN],[BM,CX,DO,FG,GE,GN,IA,IN],[CX,DO,FG,GE,GN,IN,IS],[CX,DO,FB,FG,GE,GN,IA],[AT,CX,DO,FB,GN,HU,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_3 : LevelN true n48_T 7 n48_d7_3 :=
  levelStep_fast (nl := 258) (nx := n48_x6) (hintZip n48_h 2648 (hintWords 32 102 [0x370dee0f7c37bdedfb7ffffffffbf80007bc1f7f9ff7fde17fde17bf397bf6fdbde07adef7ff5e7fdfffbf4fffffa7bc3f7fdfbfbf7b7bfef7e9ef7bc2f7bfef,0x1fb7edef7fff086ff07edef7f9ff7fde17e9ff7fe0fdbdefe73ffffffc9cf9afff4217d5f0a826a18c699a621084217c4217ff087b70dff61deb7fd0770dee10,0x361d8761dfdff7e9ff785e178721dbf6ffebfae6a7ad6b410e84116b410eb410e821fff5bfeb53e6b4ffbf42f8bf9ffc21dfdff7bc2f7fc2ff3fef0bf4ffbfe1,0x39fff39fff02108421e7ffc0842108421318d4318c6318c6318c6318421084210842108221084217f5fd04210bc21087410843a08741084210fffbfff7adff41,0x282107e2f8842a0434ffc290879ca7f9ff8854fd3fff93f4a5354d04210e821087410843a087410842631a86368c6d18c6318c63084210842108421044210842,0x35cd4f5ad7f5affffa0ff5ffea7cd7fef7ebfffffe10fc3ff844210421ffc210fc2208821ffc3ff8421f84210ffe10ffe110441087ffff39ff885ff93e637e86,0x3ffffffffffe1f87e1087e1ffffff87fff87e1ffbfff3deffff41084210ffffdc37ff85e17ffe1087ffd7f5fffffcd4f5ad0b411075fd4f5cd7ffafff3a1045f,0x3fadfdff7bf4ffbfcffbfff7bc2f7e9ef0e9efffdfb7edef7d29afff5fe4e7cd043f0ebe217fffffc3f09a8631a6698a82108421085f17c3fffffff84210843f,0x4210842f89ef0fc3ffebfafffe1c87ffffffb86ffff7bcff3fffffffff8673a7c82febdafebffd683ad3c5a1685afff5fd07fafff5b86bffd0b42d7ff9febff,0x3fcbfff7084210dc3c52b9fffffbdfffbf3deffbfeffbfefffdef085efd3fefffdfb7edef7ffff20be1ffc4114e7ffffffe4e7cd7ffa10bfff87e13527334cd3,0x3c170421084210fc210843effff0f042108430fffe10843efffc10843ffffe1f87f087f9fff39fff02108421e7ffc0842108421e2b97e715cff03c0f03c0f39f,0x2e08421084210843efffdffffe1f87f087c21087dafe821087410843a08421d043a08421f7fff87b5ffe82108421087dfffb5ffe821084390fe10f84210fbff,0x3fff8be2fffff0ff5fffffc9f27a7e9fad7ffff84210843ed7f5ef85de0f8210843edc37ef7fd0f3f2ff7c3ff7ffe084210843f087dfffe1effe1f0842108421,0x1ff7fde17fdf9cbffb7bffb7bdeff7ffe7fc3f7bffff87fafffffffe1bfef5afff4fd3ff9febfffeb7f7fdefd3feff3fefffdfa7ffefdbf6f7bf939f3427883a,0x3a86bfafe7f0d3feff7ffedfc3fdefff807e187ff0d6bffd6f5b843effbff9febdafebffd3dfffebfa0ff5ffeb70d7ffa7e9fafff3fffffffefff7e9ef7fdfe,0x1ff7ff21d043f08741d6bfff6bfa7075ad075bd435afff3a7fdfefffc177c2108421087fad7c21087410e83ffc37fdfdff7ffe1cff5f87e1adeb5ed7f5ffeb5a,0x2610843fff273e6842d082110421d4f9c9fffad0421feb5ed6b5fd7ffffff3fd7ffad683afeb7a869fafbf5a0fc3ffffdef6bdafffe1f87ffffe1bfeffffffff,0x1fdfe0006c2006fe00ec3b03fe003c2003fe0085e10bf6fdbfda9e833987410843a0ce61d043a084219fe7f9cf53febf3fcff3fcfd39fb5ffe821084390cfff,0x3dffffedfa11ffa11ffb7e007fffffc3ffffed6fff0ffff6b5816026d6b32d66d81642016b302cb5904b06d6fdbecb3080000000000190001080200842000420,0x3f0f7bdff402008021704216ffff47fe8f7ffffb7e8437e007fffffc3ffffed6fff0fb83f0fc00f87ffffc210ffe1087fefffee0fffffa11f0ffff87dbffffff,0x20d6fc3ff85ad00421005a10842107fe0003ffffeb5fd7fff801ffffe06b400007ff0fe10fc81f0843f07c200fff610ac82043e0341effbfff000008021f843e,0x210840d6800000021083ff035ad681ad003ffffc0d6b5a06b41ffffe0000010802100400080010040100400fb4010fdadf803f0000008421007ff087ff087ff,0x1e000000000006b4000b400f801ff81ad0001f07c0000000001a00000007fe0035ad9001fffe00035a087e1f0000000000080200802000420684210842108421,0x20002d6087e1f084210000002c0b0002008021004200802000000000000ac0008401004210016b003fbfc000d84005ac01d87607fc00784007ac010bc217edfb,0x2007ffff9ce73f81fff807078ee000eb3f9c1f2ffffffef3a1e700108001ed03dfef3fc0479fbdffdb79f6f000000672002d600042002d6b580210842107fff,0x21210442104421084213e4710442102409084213eef3cef0bc2ffbfef43ce00210003da07bc217842f78500dfde7dbde7dbc07580e001fc701c1ff80e0]) (hintWords 1024 51 [0x490842106421066180f04a08421124190d83912449124490641912449150fa47c490643c064530651b46c210d421064190f0210a8491244e46a1d1382108433,0x6909424090691a424090390e61e090245902484424090692d4691a4691a4691a4370dc370dc370dc2106421094240c81908421064210644609019064190cc3c,0x49084491246706419120241242409019064531251a1244e118b5158392d4690cc49124691a4691a4462d4391a4190cc69124691a4485961e1a469138691a449,0x3c1244e46821084330861f1242a1384987c49124494691a12521125211504948049475200f03c120243e8fa124fa170fa090240f03c14c491243c1241912449,0x498504912449888491241906449090490905412421084192d1110842119e20090210842109021884214482188069124670e4491244e1384e1181e0e41e06433,0x19064280a04e0662509428090190642809024138190644e408280a0370dc370dc370dc190dc37064190f11488c2459c210922441821888490661b8662359a1e,0x498744e06419064190646906469064690652649819064351a41919d6919c67126298a20a0a168124280a2238804989e26124530a028064250a0240641909024,0x491384e138465be24884190cc3c066270651b46c210643508419064258ac6706419064190642c066260662a0660b5b819064190d43c1244e46821084330861f,0x6719c190d6251197119e2a0cc2c13819064198a20c5c0191381913819124491183211c49064331183211819064190641906419118190644606435124670e449,0x17a1e4270901908419098260dc370dc370dc21064370dc25090241a469124491384619c330641e1244e19c1906419064190662c0642419e290641919c675c867,0x10e32d0e4390e895034a0cb4a10e32d0e4390e439034390e0a10e4390e3a1034390e438e84382a4390e4390e4390e4690e139034384e439283a10e0a10e45050,0x2914c5385453609424505349d270a42984e300a0282c8b28c2146022f84c298b8285fd0e3a1034390e438e843a2d4390e4690e139034384e439283a10e0a10e,0x1928ba0e6443c4b18f0ac28310280a02b078218be2914d8709c530a4270a1860a02814c2909cc86142709cc80a4c81382913a2e8a05314c2909d840a0c809c29,0x1383c13913084431c62f1c46783ccb])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_4 := [[CX,DO,FB,GE,GN,IA],[CX,DO,FG,GE,GH,IA],[G,CX,DO,FV,GN,HU,IA],[CX,DO,FG,FT,FV,GN,IA],[M,CX,DO,FG,FV,GN,IA],[CX,DO,FG,FV,GE,GN,IA],[O,CX,DO,FG,FV,GN,IA],[CX,DO,DQ,FG,GN,HU,IA],[CX,DO,DR,ET,GN,HU,IA],[G,CX,DO,DR,FG,GE,GN,IA],[CX,DH,DO,DR,FG,GN,HU,IA],[CX,DO,DR,FG,GE,GN,IA],[G,CX,DL,DO,FG,GE,GN,IA],[G,CX,DO,FG,GN,HF,HU,IA],[G,CX,DO,FG,GE,GG,IA],[CX,DO,FG,GN,HF,HU,IA],[CX,DO,FG,GE,GG,IA],[G,CX,DO,FG,GE,GF,GN,IA],[G,CX,DO,FG,GE,GN,HD,IA],[G,X,CX,DO,FG,GE,GN,IA],[G,CX,DO,ES,GE,GN,IA],[CX,DO,EK,FG,GE,GN,IA],[CX,DO,FG,GE,GN,IA,IG],[DO,EO,FG,GE,GN,IA],[BI,CX,DO,GE,GN,IA],[CX,DO,FG,GE,GN,IA,IL],[CX,DO,FG,GE,GN,IL],[CX,DO,EY,FG,GE,GN,IA],[K,CX,DO,FG,GE,GN,IA],[CX,DO,EV,FG,GE,GN,IA],[CX,DO,EV,GE,GN,IA],[CX,DO,FG,GE,GN,IA,IB],[X,CX,DO,ES,FG,GN,IA],[CX,DO,FG,GE,GN,IA,ID],[CX,DO,FG,FU,GE,GN,IA],[CX,DO,FG,GE,GN,IA,IQ],[BZ,CX,DO,FG,GE,GN,IA],[CX,DO,FE,FG,GE,GN,IA],[CX,DO,DS,FG,GE,GN,IA],[CX,DO,FG,GB,GN,HU,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_4 : LevelN true n48_T 7 n48_d7_4 :=
  levelStep_fast (nl := 258) (nx := n48_x6) (hintZip n48_h 1653 (hintWords 32 102 [0x1084000840108421083e7a9c003fc003fc1f3fcff3fce139c3e39fc1707cf3bc2f0bfeffbc273842108421084210bc210bcff3fce7f9fe7f9fe779f6ff9fe7,0x25f421084232842248ffd08403e8fa11fffd08ffffffdac0ffc1fb03ff0000031bf4318c842116405161085f1000000000034000800039c00084009480039c01,0x1085811f4210847d08420284203f920284201f40508fffe841c3f47d1f42108fa1084210e4211ffa108ffd1f423fffa11ffffe8fa10b44be847d0042108421a8,0x116035a0b21001098167c442000210be2210636118418d1f40108423e84210840508407e84201f40508fffe847c3f44be89210d40248449074010840508421ad,0x3fff80e80481f4051f001ad003c80a3ef39ffffbfff7bdffffffff9fe7ffed6ffc5647fff065fffffc17bfffb5be2b5be8422c80a2dff8be2118dfa18c694ac4,0x2c06b41297e524110060982002d6003f6fdbfffb08c27dfffffffffc1ffbffffffe7ffc3fffdff07fff7fdff7fde4b7ec2b7ec4412d67ffefcffff7bfffffbdf,0x1f99042ffbfffcbffffbdaf907ff03dffffc0f7ffffffc00fb7e0683ffffffffffff7fc1f39ff2fcbf2f825207dffffdfff9ea7ffcfff80ff03fff7fcff3a084,0x3ffc83e0380e0003e038012580e704812405100016b03d087c8128000084000fc16bf9fe7ffc0000000f8000003ff003e007c1b03c0f0000f001a07bffffffff,0x217842fdbf6f00000000000ac00ffc00084005ac00fffff0003f0016b07ffff83ff00401084005ac0108421087ff08008020000000000000021e8000e7000e0,0x21e8000e7000e7000e700021083e03fc07003e03fc0700000000000056000420080210800b5801fdfe0006c2002d600ec3b03fe003c2003d60,0x1e80a1e043c207bfedffdf90216fdfde7dbc00000000002b000e7000210016b000e700401084005ac0108421083e7f9c003fc005ac1f3fcff3fce00200800000,0x3b0efedf3fef0bc2fd3daf03ce00210043da07bc217842f7ad00dfdfbdbde7dbda7fb7e7fb7ff39ce7900e80a0e001c207a10f0016739ce7fb5ff7b40f38240,0x17f000e740100f00e0f1fed43d0f000eb38421084e739ce7f9ce10843ed3741687cffbc2f0bf4f6bc210842108421d043a0bc210bfdfdfe1b0ec3bd6dba7ef6f,0x32b5a3ef0e50fffe4097c00f816007dffcbffff9fe7ffc004010000000000000010f400073800707ff901ce0003e03ff3f5fd7207fe0ffd7fffe40ffc1f4651f,0x3600000003400ffc00f83e000000420000000f4200701c1f00008020000010000000021e803c0039c00383ffc80e70001f01e4b01ce0902480a3e042feb5817f,0x10c4202862100120484109f211886116b92c073824092028f800b581e843ce79025f0001fc801fffcff380000000800000420080000f001afc803f0001f06c07,0x843088b21ad421604310841108]) (hintWords 1024 51 [0x1314543945cde3792f4c12f4bd041485237232370dc85e1609db14b9194b92e140500e52d8c8a2289b01402711445114451144513a3109024114451144511445,0x21914050141b71414710040114451521a6d0b22c9b32c8b2140500e4df37cdf141b21405010c504743909c504c8434710f1403519e1809c50100324c4dd0e531,0x5314c27090b22c8b22c8b22c8b22c8b28d0b22c8b26f8b22c8b22c8b22c8b22c8b22c8b22c8b28d1bd14d276f0b22c85045114140504da332c8b2142301421b,0x2364512714dc3138b22c9c22c8b22c8b22c8b22c8b22c8b22c8b22c8b22c8b22c8b22c8b22c8b22ca352ca1c2c8532c8b209cb22c8452c8452c8b2114458d424,0x11a0842b8e44511445114450ac410add10add0084451142b1004110040100281002811445100404e0320ac410ac40100401002a3a2378e1c58ce3714dc414d27,0x4e46a380d44e19c4e46a1d1382b770401002b0accb19dd98dd1a46d1a4691a4691a0add84691a4691a4684375c21835d60f021084431384e1384e0f0211391a,0x7c84e1384e0acec100408e9df8b21077949100e8085dd])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7 : List (List Nat) := ((n48_d7_0 ++ n48_d7_1) ++ (n48_d7_2 ++ (n48_d7_3 ++ n48_d7_4)))
theorem n48_l7 : LevelN true n48_T 7 n48_d7 := (LevelN_append (LevelN_append n48_l7_0 n48_l7_1) (LevelN_append n48_l7_2 (LevelN_append n48_l7_3 n48_l7_4)))
def n48_x7 := toC16 n48_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len7 : 296 = n48_d7.length := by decide +kernel
def n48_d8_0 := [[BE,CX,DO,GN,HU,IA],[BP,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GE,GN,IA],[CX,DO,EQ,GC,GN,HU,IA],[BE,CX,DO,EQ,GN,HU,IA],[BP,CX,DO,EQ,FG,GN,HU,IA],[CX,DO,EL,FG,GN,HU,IA],[CX,DO,EN,FG,GN,HU,IA],[E,CX,DO,FG,GN,HU,IA],[CX,DO,EQ,FG,GE,GN,IA],[CX,DA,DO,FG,GN,HU,IA],[CX,DA,DO,GN,HU,IA],[CX,DC,DO,FG,GN,HU,IA],[CX,DO,FG,GN,HU,IA,IF],[CE,CX,DO,FG,GE,GN,IA],[BE,CH,CX,DO,GN,HU,IA],[BP,CH,CX,DO,FG,GN,HU,IA],[CH,CX,DO,FG,GE,GN,IA],[CX,DO,GC,GN,GX,HU,IA],[BE,CX,DO,GN,GX,HU,IA],[BT,CX,DO,FG,GN,HU,IA],[CX,DO,EX,FG,GN,HU,IA],[CX,DO,FG,GN,GV,IA],[CK,CX,DO,GC,GN,HU,IA],[BE,CK,CX,DO,GN,HU,IA],[CX,DO,GC,GN,HU,IA,IJ],[BE,CX,DO,GN,HU,IA,IJ],[BP,CX,DO,FG,GN,HU,IA,IJ],[CX,DO,FG,GN,HU,IJ,IN],[BY,CX,DO,FG,GN,HU,IA],[G,CX,DO,FG,GN,HU,IJ],[CX,DO,FC,FG,GN,HU,IA],[CX,DO,FG,GE,GN,IA,IJ],[CX,DO,FG,GI,GN,HU,IA],[CX,DO,FG,GI,HU,IA],[AF,CX,DO,FG,HU,IA],[CX,DO,FG,GN,HS,IA],[DD,DO,FG,GN,HU,IA,IJ],[DO,GC,GN,HU,IA,IJ],[BE,DO,FG,GN,HU,IA,IJ],[BE,DO,GN,HU,IA,IJ],[DG,DO,FG,GN,HU,IA,IJ],[BP,DO,FG,GN,HU,IA,IJ],[DO,FG,GN,HU,IJ,IN],[DM,DO,FG,GN,HU,IA,IJ],[BY,DO,FG,GN,HU,IA,IJ],[DO,ET,FG,GN,HU,IA,IJ],[G,DO,FG,GN,HU,IJ],[DO,FC,FG,GN,HU,IA,IJ],[DO,FG,GE,GN,IA,IJ],[DO,FG,GN,HU,IJ,IT],[DO,FG,GI,GN,HU,IA,IJ],[DO,FG,GI,HU,IA,IJ],[AF,DO,FG,HU,IA,IJ],[DO,FG,GN,HS,IA,IJ],[C,DD,DO,FG,GN,HU,IA],[C,DO,GC,GN,HU,IA],[C,BE,DO,FG,GN,HU,IA],[C,BE,DO,GN,HU,IA],[C,DG,DO,FG,GN,HU,IA],[C,BP,DO,FG,GN,HU,IA],[C,DO,ET,FG,GN,HU,IA],[C,DO,FG,GE,GN,IA],[CD,CX,DO,FG,GN,HU,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8_0 : LevelN true n48_T 8 n48_d8_0 :=
  levelStep_fast (nl := 296) (nx := n48_x7) (hintZip n48_h 6578 (hintWords 32 102 [0x3100c030440b0340102c0108041900211002108c3104423027ff487e1485ce0fdc90a42e0b82108429f9bea328ca328c1304dd324541384e17c4113bee308c2,0x2d5ffe1fe43fffebffc82192dad5fff9f87ff080000000000401003f208015a800d68001080010800108021084210042108420ff6aa001ad0002102baae8421,0x14c0842cef54ceb14ceb3fffffffe87a10f43f086fdef7bd677ea67d9d675816754c633ac08581677a1e84320c9ab6afee6e6b9ac82192dad5d4350fc21f842b,0x21318dce995c370dc370dc3043c0f0c6098dc37cd735cd7304dde88cae08ddbf7a6328c6ffffffffff0b9c1fb99f67d8e733ee6059f4b3bf5313f533bd533bd,0x15d08421087a1ea8210f42188c710fc3f084cc618210c5808b0231802108c2c8b023e7ffce7ffc0b9c1fb93cef15c4f15cef55cef55c0843cef79fff3a1e8421,0x425b0426b042930420b04210991ffe3def7bdef7a2133ac1084167582130c6a30cc330cc330c2630cc6098361982630cc3043ff841d5000d680010843d0755d,0x5de833d1001ff8001e83a00f420ef43de8460087bd0801d8fe2007620880318823d8f6201863118031ec4218fff18fff1fffffffd82609826098260a2c1086c,0x842446418c8319163192235922319223190441922411223192231906418c8327c6320000044000440090012003ff00252000210440300c1102c0d0340b04620,0x3e1ffc3ffffffffffff87ffffffffffffffc21f87fff87e11908319083fffffffc842109725c9725e2320c83ea7a9ea7a9ef49d22464193e31908320c8320c84,0xd461986619866184c330cc131866184c1b0cc133fffffffffdcefffffffc21ffffffd7ffffff5fcbe1087f2fafedfb7ebffff9fe7fffffffffc21f843f0fc3f,0xd1308c6147ff8c7ff885ce0fdd16085f6084e6084e6085f6084160851ffe2e0b821084221058e60851608436084b6084d6085260841608421302c10b2c10986,0x220042100423003f1fc400ec41100631047b1ec4310c4030c623047ff8c7ff885ce0fdd1ffe2e0b8210843117c4e1385f10441709ce147e6fc4d1344d1344d1,0x64f8c6420c832446418c84210831922320000044000440100400fc82007fe004a400042007fe0004200042108021084218806018220581a0081608c4020c801,0x3f0843f0fc632446b20c8b18c841c46320c9118c84185ce0fdd1208832088421084b92e4092f118c8324463190911a429084210a5244902327c6320c6419064,0x3ff0b83ffffe10843fffffffffe10842108421084210843fffffff87e1f843fffffffffe1f843f086bf0ffff0ffe10843ff84210fd610fda15ffff0843ffe421,0x15d5755d318d4318c6318c6318c63192210a8210be2109c210be210822108221085f5084211842108421084210842508431084210842108427084210bfffffff,0x3ef0c3effc02fce77ffffff577fd52beaff55d02be0035a000420ef42a5054a89091fffffef44c6095f23184130322002408980e7ffce7ffcffffffff9fff15d,0x2c6318c0b03ffffffffffffffeffbf2fcbfefcbffffffff87ff0fc3f0fbe1fcbfffdfffbfeffbfeffbcff79dfdffdff75ffdfffd5f2f85e1fc9ebfb5edfadff,0xdffffe167fe1627e1639c10859fc8428fa3e8085010842867d9f67fecfff2c0b02cfb188623ffffc21084210b02c08428406e10b3ff533ecfb3a15302c0a03d,0x397e0789e078e70421e7fe10f3ffe04210842631b9fff021084210f03c084210879732b86e1b860ab81e18c131b86e1b86f9ae6f9ae11183c1182609837098c6,0x3f1fb5b7084218fff1084210842108421084218fe2a8c62d8f6218863d8f6310c6218c47f1fe31585a108561084610842110721084418c6230c63188c3cfff81,0x111608436084b6084d6085260901609021323ffc7e1684284044267d821082cfb042618d461986619886184c6198c1306c3304c619868fff18fff1084210863f,0x14a0b0216457f5c7ff8afed0fd71ffe2b6b57208651ffe2b0b5610843fb87f90c7f1ac62b6c5710c651fc7f154431ffe28fa228fb51f6b042fb04c1304c1202c,0x3ffffffff87ff0ffecfb3ecffd9ffb02cfffffffc2a084210dd4a67fea67d9d6743d0859dea98c67d81675810a7ea67fe9667ea63bea677bdfb14ccb14c0854c,0x381ffc3fff3ffe7c2a084210f2e6570dc370c13183c3183c370264f15cbf13cffd5c77d5c318c10ab8a507810f386f9be6f9be60995755cc6518cae08d7508df,0x3ffcb14c533ec67c8cf919ffb3ff67d9f5282c5302957c8a27d4952549526ea5252c4b3ffe913d2299f2299f2299f2299f2299f6299f6258a22989273ffe73ff,0x26934d5cfcd5cfcd5cfcd5cfcd3c54d5c4ceea14d5311b869ccc6b9ae6b9ae655d579d0ca3527de91ca7294c533eacabe427fea0a94c0b3eafabff27c9ffffff,0x23ffffe94998c32be32162c045851900634dca7295354feafab939f3ea0a9530cfeafaafc9fe7cffffffffea5283354dca0a55c9aa7c52549525494a6699fee6,0x3e4193e4193e3193e3193bdfa9a06c9400a8200c940297fffffff52bffaa82a0a94a4fd2a50000fffa0e83ea000a502beaf954a285411b0036064a0462520c85,0x8321063190831fc6419063190831fffffffe41908621084212e4b92e4b8e2318c6420c2352549525495288a22464f8c641906320c64f8c64f8c64f8c64f8c64,0x6318e2a4a92a4a93fba949529491fc6a18e2388e2388e2388d3188e3148e3118c638c56a6a9aa5aa4a0a82a9284aca94a1286318d238c6b1544631906423863,0x3031b3ec193ec193ec193ec1930c1b0ccc33ec193ec193e31918360c8320c83193e32186418c9f190632618367c78244638c4638ffffffff118e3fbfeffbfef1,0x1821082cfb0426189461184611846104c130466304c10d95119826308c20c6c60c631b1831fffffffe33318360d9f66186c7d9861b036307fffffffffe6c33ec,0x3ff3ffff3ffff3ffff3ffff3ffff3ffff3ffff3c4848c4848fffffffec1106c2304c1304c1458220d8222d821358214982105821084c89091fabeafabea1099f,0x3f91c27ffe5fffcff3ffff6fd6769fff5febf3fcffffff9ffcf93fffff9cf5ffffffffffffe013fce1857e7f9ffffc3ff87e1f87ff0ffe15f9ea7fffe7ffcff,0x18c009481205e5f9481200a599080018c009481202a5f948120065f9041fbabff503e3a8c001c411056431ca311822090c7594623044711fe238fc7ff9fff,0x3f295ff288c7192bf292bf2fdd5ffa87f1fc6388e238d47f88e2388ff11c7e300000fc640180720441207e520481f9481190060f8e408816073640683eb90063,0x22388e2388e2388e231c6231c7ed6de231c7e1687f70ffe11fc7518e2388e2388e2388e231c7ed0fda1b87e108421f8e3f88e231c7f11fc7197e52fca231c65f,0x2894a923c0d29c562948f1f1a531c7d29c7d29c7ca9c7ca9c7e89c25258ac6b88c715fe52fae231c579cae57cca231c56afae4afcbf757f2a1fc7f18d7f1fe2b,0x3fffffffffd49527e94fd29fa7e9fa7e9fffe63194a5294a4a52951545528a5494a92ffe5ffe98a6138c2718a6298a60b8524a9495292a52549525294a54e125,0x3e9fa7e9fa6894fe9fa2717a0f03a53114fc78c0e958e31fa531fa531fa531fa53094e3f4a7fffffd4affd3ffa7ff52bfffa7fffa7ffffffffa95f4fffffa7ff,0x3e9bd1544fe94fa7f4fd3f4fd3fff98c6bdd4abdd34a26f752af7a269fa27fffffffbd298552984a7f4c6294fa718fd298fd298fd298fd298ba92aba6894fd29,0xa9495292a92300d290562900c1f1a41107c0907c0905520fd129483ff4a5204a4bffdfff52bff4ffe9ffd4afffe9fffe9ffffffffea4abe9fa53f4a7e9fa7e9,0x22500c1f1941107c1f07c1f02520a17e0f9680ffcbd4a54a029400000051405500a00140007c00a814a5281f4a52007fe0014a049525480a94800548120497e9,0x3e9fa7e9aa7ff4ffe9ffffff815f00000054a02fc05000a005415003ffa83ea57c1fad6a007fe0014a051545a80bf48005f83e92fca907fe5ffcbf28c032fc15,0x13118fe348e31fa525fa525f9525f9525fd129497ff4a52518c63f8c7f1a4634ffe31ffff48fe34fea31fff5ffffffa7e31fd3f18fffffffffd7f5aa7ea18fe9,0x15457d4a5514318fa91a9431a95118e2a2a863fabea2c4651c4bff97ff50c6a8fc634c7f7fdfe52dd2918c691a6231fc691c525494a5297f74a4a94a4aa4a6b1,0x638a9431a95f88fe38fffffffea18d51f8c7f8feffbfeffb8d2318d2954463f8d438a92a4a92a4feea5254a525294c63f1a8631d62a8a95f5295f5295f5295f,0x2a0a629807e98c52980031405014c7e94bd0601d280ac680183e3a0220f8280f8280ad014a62f7bde80a7e8007fe007fe0a629fa62804d3f44815f1a9431a951,0x3f518fffafff5ffff7c0ff8fff1ffe3ffc57f8f8c7fffffffd6bffe3fffe3e3c0ff8fe3f8fff1fae2b5c7ff8fff0631aff07ee000000bdc17b828007c0005400,0x3fffffffa306c1d18cf8f041b3046619866198bd19167c7820d958e09f6531f6531f6531f653031b14c62a9127c91fabeafabeaa619f662984b3ec4e3ff18fff,0x3ff2ffffafebffd7ffafff5fffffffeb5afeb5afebfffff5fd6b5ad7ffaffffffffffd6b5fd6bfafebfaffffffffffffe6312f7632f789091bdd8cbde9127c91,0x7f1800af83e052abf503e04abff483f757fea1fc63f8fff18fffffc63fffff2fca31ffe5ffcbffffe31ffff18ffffffff297ff28fe32fc632fcbf294a52ffe5,0x15affe300fe3fc7e0183e3f8220a83ffa82a0ffea0fffff8fc0307c7f0441f07fff07c1fffc03182e31dc1f18ea007fe0f82f7afee0f8297ffe8057c63faaa0,0x63fc6b5fd6bfbfeb757eaaffc7ff8c7ffc4638d6b5fc47f1c7fffffffb8c778fc63fc7f7fdff7fdd5f18feafc47f1c7eafabeafabf757feaffc7ff807f00000,0x71fffffffee31de3f18ff1fdff7fdff750c6afc47f1c7eafabeafabf757feaffc7ff8c7ffc4638dc63bc7e31d63fbfeea18d5588fe38fd5f57eeaffd5fad63f,0x3e6f9be9fa7e9fa7fffffe6f98c649a261fc6637fe637fe637fe637fe637fe637d26324c6318c6318c6f98df318c637c663187fffc7fffe231c7ff18ffffc47f,0xc631be6318c6f8cc630fe9ffd29ffd3fffffffa7ff4ffffffffffffe94a53f4fd3f4fd3fffffffffbfeffbfeffbfefd3dff5294a53f4fd3fffffff9be6f9be6,0x2944a6944fffffffe931bf431bff31bff31bff31bff31be94a53f4fd3f4fd2649be6f98df8987f198dff98dff98dff98dff98df31bff31a86318c6318c631be6,0xc94a41ffa5260253f4f520ef400ffc1def7bf4a7f100d3148c09ffd29ffd3fffffffa5294fd3f4fd3f4a4d437cdf37cdf37fffffef735cd735cc9374c6318c9,0x1ff981fffebff83bf003ff07fbfeffbdfc403fc7e30000000000003e007c004a400ffc00ffc00fa400fa409027ff4fd29fa53f8806018220f8120f8120fa41f,0xc6050c6018c0018c0f98df3006631860318c60000000000f83e007fff002b5003ff003ff003e9003ff07d3fffd20fffffffe2018060883e0f83e0f812901bff,0x3ffffffffd7ffffffffffffffffffffff000000000007c00f8006fd0c007cc0300dff98d100c030181f0181f0181f300c6f8294003ff003ff01be6f9be6024df,0x40f9bea000d2000c1008c6104c13440300c1102c0d0040b0084010a4008440084200842019a2088460fffffafebfffff5ad6bffffffffff5ad6bfffffffffff,0x200801f904001500014800108220002100021000210840110421]) (hintWords 512 56 [0x1b8de7a371b8dc5c31188b85c31188ba78311704c262e170b85c31188b85c30170b8233b08ce8582c06030560c15830562b158327627130984d3a0f07a7213,0x141001840209008040200a0800c141048028200a08028201005628159107e42215007e12060e070381c04870381c0e07a391d8ee7e391c0e27c27138ac6e37,0x1c04c7038201148a40201148a40139008a452009c642b190d85640a01008240201008028200a080282090050409f8a08045229027c0c15d067a329e0d8562b,0x201008028200a08028200a05640201028c40205148011201008144a11005840061028c0c0951470381c0e04e121c0e07038a20e07038a191c24381c0e07142,0x1b09c4f481389c9627139305627138ac96371b8dc6e251c92895471c8dc6e130984c80452290080452290080452290056321b0ac804522900800c201048040,0x188c45c30170b86a4022914804022914800c1c89c8045159008a45205204e0c258ae93471b1001841201008040200ac56402010082362009c962b1b0ac5641,0xa5d28182b158e070380884470381c09c274c1c0e070381c0e04e381c09c70381b8de96511b8dc6e371b8645c31188b8a02e17528622e188b826350993c262e,0x2489492371b9244a49248dc9256248b86231170b86231170c0a8302a0c45c532a94ca854170c4622e2a0c05c2e180b8602e2a15060381c0e022111c0e07038,0xaad52a62612944b058a9146a247130984c26a80b85d4fa714c602e180b860592c1629a590984c26132c04c2630098b85c130996026500984c26371b8dc6e25,0x1c0e0186eae030ea3e2c162b63e3b160ec75a89d0dc731f960b15a1f83070381c0e070381c0e0a42713d644e2729d62ae6e1389cde27138ac4e27159baac51,0x201b8dc4006104800c20900184120030824006104800c20900187f1c8fcff5f1c8e47f583f84ebc7a1f8fcf55d1f8fc263f3c8fcf3573c9e8f2131c0e07038,0xb21044e6e201b8816320906c44115902c240060fc4e3220d7c6440ae9004e32370c856321b0aeb64120568815913830dc2bb0548654d1b030180c15830560c,0xb10fd0356a8050243e0918c7d55a798c181108844221142a187d6729148a652b35529c53438482412432147d6406588180cb2d4ca653138484e2b15844186e,0x47962e45947962e250b85bd1e50b7140a08f2c162da8f0995cae8f09a3c268f2c160ae9009940a05747db0b058b5940ae1e2b960b16a2c5a4b058b41b83c3e,0xf09afe2612078b058bf07afb7c0f5ecb058bd092f21e0f162f0244795cae2612078b058bb87aec1e0f160ae2413160b1751215caf740f162e66e0984c2613,0x1389c4ec437e3f1d8d62227198b379bf146f371baf575b5a271388c3b10b0586184c266e371630c6f379bb0a582c610ae13238783c58c19444c26c10930380,0xcee70b058cd96334582c343217c16960b19937660ae13060b42858cb8fcdc6ecb65728142c1632614ba6484c260a098b026458984d91c8160b18abd89ad88b,0xa62f0d760995c2657060fc7fa7371bb4d74d2e90de6f1368cdda2661604c6f379b8dc57d09d0e9a03b8f8b058cf8fb3c741f161aa77c8df418581f1bb1013,0x376d367b2d8dfaee91b6a46d426730f87ee6d80fb500c1f1635e6e130f87f8c7315f5c141feb47facd5ea8283fd4850afa80a04c7e142b84f479ecd0507e3f,0x376f84c2613050e472131b84dbd376802872bf89adc9d06030186e376f0dc6e371bb77ba2090773b8db8f9224120ec3526e3724b6c92dae7c8241cde4f1a6e,0x1f1b8dc6e371b85bc41f0f8b03e2c6e47dc3d51bcdea43704c268909673286fc71bb11c2e0e02de89370b4dc72371c82872e00fcdc6e376fcdc6e391b8e426,0xc15c54e12371b8dc6e371b82487090fc243f43f207c3e1f8ff8e3ed5a1c7c3f52290259d43e547c3fe371703705209c4e1237848dc6e3721cddbf370f87fbc,0x213e04ef87cbe03cf87c3e1f0f809050243e1f84900120905380801f0fd01b91f6b4283e1faa50014cb8f87f8f4060ee4a906030243f090ff583e1fe587c3f,0x984c26422104c2613180c026422172860130f04d1e130984c84301804c261309a29148a2110915c9213e1f0f87c3e1f08a45229148a4522914f87c3e056f8,0x1284c26130f11c4a1e2110b9a1e7c3e026f8213e026f812be08442e609426137c3e1f02b7c109f0277c3e5f0f809be1f0f87c23c8450180c11e422172d1e13,0x453e5f28a1389dfa8a4509c4e8a45229142713bf5fa8a45229148a7ca29148a1589c4fd10984d148a452291426130984c250f10885d00f10885cf1287885ce,0x15830560c15830562713be1f0f87c8ac4e277c3f5faf97cbe026f8e9be1f02713f484e277ebf5148a45229faf9453e515cfe622b94fb450ac4e2715a284e13,0x75c4f687c89df227158ac18141389df2f9138afac3615f484ef9063e44e2beaf5057d0e68db9636e4830182715be4562b158ac560c])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_d8_1 := [[CX,DO,FG,GN,HU,IA,IK],[CX,DD,DO,FG,GE,GN,IA],[CX,DO,GC,GN,HI,HU,IA],[BP,CX,DO,GC,GN,HU,IA],[CX,DO,GC,GN,HU,IA,IN],[CX,DO,GC,GE,GN,HU,IA],[CX,DO,GC,GE,GN,IA],[O,CX,DO,GC,GN,IA],[AD,CX,DO,GC,GN,HU,IA],[CX,DO,GC,GN,HU,IA,IT],[J,CX,DO,GC,GN,HU,IA],[BC,CX,DO,FG,GN,HU,IA],[BE,CX,DO,FG,GN,GS,HU,IA],[BE,CX,DO,EA,FG,GN,HU,IA],[CX,DO,EA,FG,GN,HU,IA],[CX,DO,EI,FG,GN,HU,IA],[CX,DO,FG,GN,HU,IA,IC],[A,CX,DO,FG,GN,HU,IA],[BE,CX,DO,FG,GN,HI,HU,IA],[BE,BP,CX,DO,FG,GN,HU,IA],[BE,CX,DO,ET,GN,HU,IA],[Z,BE,CX,DO,GN,HU,IA],[BE,CX,DO,FA,GN,HU,IA],[G,BE,CX,DO,GN,HU,IA],[BE,CX,DO,FG,GE,GN,HU,IA],[BE,CX,DO,FG,GE,GN,IA],[O,BE,CX,DO,FG,GN,IA],[AD,BE,CX,DO,FG,GN,HU,IA],[BE,CX,DB,DO,GN,HU,IA],[AZ,BE,CX,DO,GN,HU,IA],[BC,BE,CX,DO,GN,HU,IA],[BE,CX,DO,GN,GS,HU,IA],[Q,BE,CX,DO,GN,HU,IA],[BE,CX,DO,EA,GN,HU,IA],[BD,BE,CX,DO,GN,HU,IA],[BE,CX,DO,EI,GN,HU,IA],[BE,CX,DO,GN,HU,IA,IC],[A,BE,CX,DO,GN,HU,IA],[BE,CX,DO,GN,HI,HU,IA],[BE,BP,CX,DO,GN,HU,IA],[BE,CX,DO,GN,HU,IA,IN],[BE,CX,DO,GE,GN,HU,IA],[BE,CX,DO,GE,GN,IA],[O,BE,CX,DO,GN,IA],[AD,BE,CX,DO,GN,HU,IA],[BE,CX,DO,GN,HU,IA,IT],[J,BE,CX,DO,GN,HU,IA],[BH,CX,DO,FG,GN,HU,IA],[BH,CX,DO,GN,HU,IA],[CX,DO,FG,GN,HU,IA,IM],[G,CX,DG,DO,FG,GN,HU,IA],[CX,DG,DO,FG,GE,GN,IA],[CL,DO,FG,GN,HU,IA],[CX,DO,EZ,FG,GN,HU,IA],[CX,DO,FA,FG,GN,HI,HU,IA],[CX,DO,FG,GE,HI,HU,IA],[CX,DO,FG,GE,HI,IA],[CX,DO,FG,GN,HA,HU,IA],[CX,DO,FG,GN,HA,IA],[CX,DO,EW,FG,GN,HU,IA],[CX,DO,EW,GN,HU,IA],[CX,DO,FG,GN,GT,IA],[CX,DE,DO,FG,GN,HU,IA],[CX,DO,DU,FG,GN,HU,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8_1 : LevelN true n48_T 8 n48_d8_1 :=
  levelStep_fast (nl := 296) (nx := n48_x7) (hintZip n48_h 6626 (hintWords 32 102 [0x6118c8322463210617383f7448220c822104420884110441105118c8320463190811a429084210a4444904320c8320c8320c9f18c8419064190642108419064,0x32f0842108421084210842f087210d4217fc217fc21085ff084217ac217b42b7ffe178421f7f7f86c3b0ee1b86dfbdbc3b0ec2ffeffb0bc422246b20c8b18c84,0x10943be8fbb280a028fa101423e80843f08421084210842140421f8429ff7ea4abffefc2a0850147c3d085080a908e8421f84210843ecffc1707cffbc2f0bf2f,0x13fefd49ff55d084215755d08421087e108521085c108721084210e4210fc210842150421e852efa428f842848428738210a3f908501404280851f704210a11f,0x24484290a421487e10fd29493a45112449124fa54427c9f27c9f2108427c9f227ff4842108421087ee0853ffa7eefffff08421f84210842108421084210fc21,0x3e1fe5d9ffffffff3f77ddfcffe10fd5fefd5feff3fcfc3f7042122539238894a4844843f2048948484485ce0fdc927c9922484f9089211ce27dc4093e94a529,0x3fffffe10ff3ffe7f9cfc3ff85dfcfddfcfc3f0fc3f765dfc8429fe7fffa7e10fdd9fe739ce7f9fe7f9ffc21fe7f9fe7f9fb82e0e7e10bbe1fb82170439f842e,0x3fffffe10fdc170421087ee77ffffffff087fffffe17382e739df73bee739ce0b9c1739ce0fc3ffe7f9739d9fe7f9087f9fe73fcfc3f0fc21f84390fc3ffffff,0x210a03f46519467e8cfd0842021087e10fc2140501c843ffffffffffff85080e508f84210a42147c2147f21f8428ca028ca0280842808428e8428504280fc3f,0x280a02448428085010e5014051f42088223ff47fe842101085014042121021084214203f085440a028e93e4f93fff909f27c9f420844209f27c9ffffe80a039,0x9ff9024fa4840fc3f084210ffff27c9f213e4f93e4f9084213e4f9021267ee23bf922529f9324c93e4087e4ffc24e9144513a40fc8e0b8214051f0e42921121,0x2200034000320002100842f884031a86000c6000c600842118c63440200c0202c0203402048401085f10862100c2101242252108489487ff0ffe4f909f213ff,0x5417c5f17c22108410884210442104421042108428ffd0111a86318c2318541505f13452088224084210848418461000000000002400480010a820004200042,0x5417c5f17c4210442126944e7eef884210be2f84411085ff8bff17c5f0fc26a08c6118c6300540005f00842088021082117c4611841a052173821fe42108854,0x5f00022104220440300c1102c0d0340b0084070a4290021088000fc000c812007e107c41ffc520043ff8400f9bf7000d2000c1008c61440334643004d737ff4,0x21024058020581c2589606ad62003ff02c0b72c00fc80e17f3f12c015b96b003e6ffc005ac00348023184b00d715ac1f37cc0000000000090012003e2fd000,0x822505418c8324474190641fd3f4fd3f4d044f904320c8320c841906420c8320c832108420c8320000000000024002c00f8b340016212d620005f0440b00c0b,0x6421084190641888b1088d108921088110882113e210c8220c8220844a0d64191631908308c641928319083fffffffc71208832386220c822106227c822505f,0x3a9ffd326b65f0fc48105011045f0fd01404210a11d52ba3210632107fffffff8c842089f2088217c82208432107f4fd3f4fd22113e410c8327c632106419064,0x1ad0481f0842100421ff54aec81f1044108440107e1485ce087f90843f704214ffe977feef87e208821088220842170421085c10a03f4043ffdc2a304c132baa,0x42150421084210842088421084217c421085f1084210821fb829ffd3ffffe108421084210ffe10ffeaeaba1f85217072108841ffc210844208426504c0ffc00,0x461084610842108427084210a94a50340d03ff87ff48842a0842f884270842f88540d03f0fc210842210822f8be2108c6350c6318c6318c6108c230842318c6,0x42a52940842108421084210842108421084c6350c6318c6318c6318c6108421084208842108420884210849108541085ff8842139c210841108221085f08842,0x42a08427085f1084110854a529a77feed7feef884208be270842318d431b46368c631842308c2108c6318421504210842688421084210842138421085910842,0xd334cd334cd38884210842f884210be210842f88421085410be2109c210be210822108221085ff8842118421184210842109c210842a6a9aa5294d3bfffe922,0x1d90b8390e7390fff9dff6a328dffe7e0ffc0b065ad7b5ae581e00840b07c4d135bf100410e73ffffe99cd299cd3fffffffa6734fd3f4fd3f49a669fe869ccd3,0x37fdfde1dff75ffdfffd5f2f85e10c9ebcb5edfade10bf39cff7f7ff7f7ff3ff85d976429cfd210bb39fe7ffd65df7bbf9fe9ff087ffd7c5f17fff168590b82e,0x1cefb9ce73bee0b9ce0fffffbbed739cdf87e1fff3ffb9cefffeffffeffe42f087effe7effe7eff87e1f843f08721f87210ff3fc85fffefffdff61de77fdfdff,0x11ff8442407e1fffffffffffffe1f843fffc3f084210b821ffdce0fffffffffffc3fffffffffff0ffffaffffffebf97c3f0865f087eefbbfffffffffffffffee,0x461184a318c6318c211842c8421cff3fd7ffa0842108501ca021fffffcfc1ff800d6800840021423ffffd21f87f90842210421d7fe110b41084260a8c210561,0x3ea108c210842e7ffce7ffcffffffff9fff15d5755d5752631946319463194631946318263182631946318c6328c6518c631946318c6318ca318421184611846,0x46108461084210b9fff39fff3fffffffe7ffc5755d5755d318d4318c6318c6318c631842108421084210942118421084248842a0842f884270842f884208842,0x4208841f84c230a94a50340d03ff87ffa0681f87e108421318d4318c6318c6318c6318421504210842108420885f108421092210a8210be2109c210be217fe2,0x4210a9ffd021f84214842173821087ff0842108421084211084108421084210842108421084210d3e6fdcd737cca098c1098c1304c1304d41505f17c41f8421,0x2940842108421084210842108421084c6350c6318c6318c6318c610842108420884210841108421092210a8210bff10842738421082217c2217cc21085f30842,0x3ff87ff4d3ffffd34ffddf77fff108540fc3f0fc3f087e10ffe10ffe10d3e6fdcdf37cdf304caf98cab98c135cd4f8bf417c5f10442084420843fffcc230a94,0x3fffea94a534effddaffddf318d431b46368c6318c63184215042108427084210859108421092210a82109c217c421044217dc2118421184210842a7ff40fc34,0x3faffd3a1085ff8741fff54ffe8ed7ddfd7feefbb41fbbe1d53e6fdcda37f5f35ccad18caf9b5f35cd4f8bf41384277c42f8be273bf9cfcc230a9aa6a94a534e,0x2734ffffffff4a067f985344cff34fd3f4fd3f4d2669aa669ce93a4e7f9fe7f9fe7f9fe694a5291092217e82a505fa0a9417e94988c2a6bfaa7ff4d3bfffe934,0x27fa1a7334cd334cd334cd3488421085f1084217c421085f1084210a8217c421384217c421044217fe211842118421084210854a7e7f9d2899cd21a7e619d289,0x210842108421704214ffbf5255fff7e1504c1087e130421084210853ffa5dffbbe110421107e1084210fc3d52ba99cd299cd3fffffffa6734fd3f4fd3f49a66,0x214842170421704210842130541084c14ffe9ffffff84210843f0f54aefc22084220a5df4843f084290842e704210fdc10842108421087ee08421084210b821,0x133fa5539fe7f9fe7f9fe7f9a5229fe624a533fcd3fa7e9f08689fa67ffcd3ffa421084210843f704210842108421084210853fefd49ff55d0842108421087e1,0xdf57cda0fdc1ffffffe9df77ffaf843ffe85fffc5ace73ffffe10cd29fcff34a5339a421fcc334a4339a42e707ee4a5294866908521484210853334d5334d33,0x3e1ffffff843ffffffffffffffeefff4efff41f87e1d39cefb8214fffaffd3a0874e77dc1705da085df0e9c10b8217682177c3afffffffffa77ddffebe10fd5a,0x3e1fb82e084210fffffffff087e17383ffffff087eefbbffffdce73bee7382e7382e739ce739c1f87fffffee73be1f87e10fc21f87e1ffffffffe10ffffffc3f,0x21085c108421d04210e821d04210843fffffffebffd0421084210fffffebffd042108721fffff4843af843afb83a0842108741087460874a09b420875f08b41,0x3e14ce6908421086690842108421084330cc210ce61084210842154cd30ccd3fcff3ffff39fe7f9fe7f9fe7f9fc22986620a6734fe9fa0421087e19fff3febfa,0x3ff4ce61f87e1084219fe7f9cff3fcff3fcff3fcd339a7f4fd3e10d3fffcfff98433ffff377ff34a5210fe7ff86669aa6a99a62a7e7ff8a61fcdc1704330cfe1,0x121907e1084211082270842318d4318c6318c631842308c2108c631a221086210962109a210a421082210842104421644210c4211842126734a4210cd290ffe1,0x320a42e907f248521907e1084214fcdf51a4651a4609826e9922a0a42f8a420882e139c2308c24d2890d0290ba41fc92210a8210a4210be210a421082210921,0x832240019089001c005409208832088421084f90040901100c8320400190810002900021025244902320c8320c8320c9f18c84010640106421084190644cbe9,0x3f0841fa813f000000253f4a536212d94fd3548849b7ec9125294fd3f892244fc0d68001080000a521082c2493e9b0804ea95d18c8902c8322c090106404403,0x32002b500021001ad0002100401084210042d0802108421a8020a8020f84205802068160ffc21083f90842008420ffeb000021001ad043f0f84210841f,0x42318d4318c6318c841848408421a0c8108c631a3ffc63ffc43f687ed8fff1fb5b7f84378fff1f85a108421fdc3ff86358fe31fc5b1fc431bc6f10c55100000,0x24e7482e0fff76dccd334d2eabb4a5288a2288fb51f6a042a204812048120284450210d0212d0213502149024050240848a0681f85a10a1011091f408420a3e8,0x2d0fdce0bbe1ffff5fffff6b5adffdad085adfb5bffffff0fdc107da0039ad6ac0dfb7ff6b5bffa1ad4644d1265f4a11f6c8480050d1340d421ad6ffe0001a0,0x1a1ffc3ff87fffd7ffffc21fffed6ffffffc3ff85adafdadafc2d0b43f735ad6842dfb7edf843f6b5bfafebffb5ad6ffed085bf6b7ee0b82ef842d687ed907e1,0x4000420005c05802b6ad605802b6ad600042076439c841ffd7e0581ab6ad605806b8ad6000420fffff0ffe10fc3f6d5b5fb9b5ad6bf087ff6b7f50d43ff87e1,0x172086550d42b0b5610843ff87f90ffffaffeb6b5720865ffe7e1ffc2d02c0d02c1102c0302c0b580000016068020581606802058019c81606adab5816012dab,0x168109a810a481202812042424290b82d0850808841439021084146502118c6a18c6318c6420c2119064084210d0640846318cd5b5619064bfb43f5e6b9aadad,0x1a1fb522a09c268be208921485c168421085c20b9c24fcd551946699460984630826e9934a25144251f6a3ed4a042a2042720426a042fa0480a0488a0421a042,0xc6318c631842108c631842188c21092b6ac320a57f687eb4d7295b5ab9043248521585ab7043f085ce0bb214ffb55256d6ae410f55d5743de853f6a43f0a43f,0x3fffac035c56b004210d294a042108421084221084210841108421042108421084210884208851108431084b1084d1084110841108421082210822108c6350c6,0x100160067200656b5800108220580605816b0040b0040b0096b065620002102c0b0ac0008401084210ac015856b003ffffc005ac000841f]) (hintWords 1024 51 [0x310c431150557705314c541545514c5414c537296b1505314c35141db768500d50140501141010c0500d435764130c067085d875c114e82c7256a0ac4176169,0x350cc330d4330d4350cc54150330d4350cc330d4330cc350cc5023c9623c59258330d4350cc54150330d4350cc962589614ddd4150541505140265b0310c431,0x300c0304243014c300b02a14050141e00b05014c2c0b050775dc769df0b13a0b05072c305b54d0c0300c030778360c0304f0350cc350cc54150330d4350cc8f,0x3542853098300c16e140300c4310c4310c4350cc350cc330d4330cc330c030258500c0960cc350d433258500b033140501402a14c5014c530a85023c3023c59,0x10c14c691a4691a46978869064134310b1a453404501505015053140531545315054150550982609850140310c4310c4310c4541505014c5314050141e14288f,0x1055d08f0903f445117983f0fd104451179424440391a469098691a4690ac1e0ac690ade414c69099e34e4531a4131a4275cc5314c691a4691a46904c691a469,0x1114dec7ac53124561584914c5373175098131a5e77946914c69099ea7a42409019064131a501094240902404c6978c690903f451147a03f0fd054511479c24,0x461183f0fc691a42b104410ac240e514451f60e514451eb091760e5e404c397d5f47cc49125f20a84e13849138490a9f10e5f00e4497bc490e413124567b9ed,0x1f9084677b1e97e02c0b021735770c8320c9470942c09432085e87982114df70ac411042b08467084260e4240b019065f21244904c6906413064690781e0c839,0xfa470fa2d03f0f03f2d03c14c3c0f03c14c273e91e0f11e3e8270f0b44751d2d02c0f03c3e91c470fa0f03c19c210846708424085f60b0210902c7bc2c7e82c,0x46118240902b094250ac260b0131a4521a51d2d0242d0390f02a2d0240f02a14c3c0e43c2d11d0a8530f0b4078fa0791c3e91c3e8fa0e43c094fa144fa0943c,0x24064690653942c39125fe12449158530e5397b9ed0dc370dc37094391284a7f4390dc370e5fc04c370dc370dc251451f47dfb144370dc24090190642509025,0x2a124561260a12609124261a42609a0812469126071a4261245681a0504c6905469739781245612469812031a46914c531a6020e5f011e010981909a007fc25,0x370dc370dc1e80d1009849098491260d09826098391244981c6909869138491a4691a4690781e11849118690e41e1a4691a4691a4491260c1384e1244e1260b,0x2685614094240641984c47090240641905605404240e514452120e51445211091790e60441439841f47cc26098260901e4451183c1e0982644511838240dc37,0x24834190660c1244981c198601911839144460982609a175ec370dc370dc370dc260982609826098370dc4915a1673d7a124268460e12456158498185304c19,0x254f42484a0f092097fa1c86e1a8642c0b02c095fd7ec250641e0642412449064190982606419064190901e1181e1444611c19064251244906419118240e41e,0x25118264ea23090240901e0941e14425094250903907824828390a8250e4510953a0902409222884240921785a148821f091d00957e54825094258782587425,0x370dc24124261242609824098260982609a24078260997f098260dc370dc370dc3709826064260dc37064190942511824094460641909024090240641911825,0x114ee2514c2c09c280a0280ac274506949d1404d861e469898526145289452745841485314852090490904912456098260dc370dc370dc37124561245009826,0xc03128031280310e0310e4390e0312840d284a02643a27438e83a0e80a91a468273a01104517405010e0380e038044110e0380f8110e0383fe13765000300c,0x110441104411412290453b8a2147a5da4080c0300c0300c04411044110300c0300c0300c0300c4390e4390e4390e4390340d0243a274390e4390e4390e43903,0x2b0acc40ac2b0ac2b0ac1104411030260981104411030110441104411855ea76c0c0302b0302b0302b0ac2b0302b0ac2b0ac2b0ac2b0ac2b])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_d8_2 := [[CX,DO,FG,GN,HU,IA,IE],[B,CX,DO,FG,GN,HU,IA],[BP,CX,DO,FG,GN,HU,IA,IN],[G,BP,CX,DO,FG,GN,HU,IA],[BP,CX,DO,FG,GE,GN,IA],[BP,CX,DO,FG,GE,HU,IA],[BP,CX,DO,FG,GE,IA],[O,BP,CX,DO,FG,GN,IA],[AD,BP,CX,DO,FG,HU,IA],[BG,CX,DO,FG,GN,HU,IA],[BG,CX,DO,GN,HU,IA],[BS,CX,DO,FG,GN,HU,IA],[CX,DK,DO,FA,FG,GN,IA],[CX,DK,DO,FG,GE,GN,IA],[BW,CX,DO,FG,GE,GN,IA],[CX,DO,FD,FG,GN,HU,IA],[CX,DO,FG,GE,GN,IA,IN],[CX,DO,FG,GJ,GN,HU,IA],[CX,DO,FB,FG,GN,HU,IA],[CX,DO,FB,GN,HU,IA],[CX,DO,FG,GH,GN,HU,IA],[D,CX,DO,FG,GE,GN,IA],[CX,DO,ET,FG,FV,GN,HU,IA],[CX,DO,FG,FV,GN,HU,IA],[AO,CX,DO,ET,FG,GN,HU,IA],[CX,DO,ES,FG,GN,HU,IA],[AY,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GN,HU,IA,IR],[F,CX,DO,FG,GN,HU,IA],[G,CX,DO,ET,GN,HU,IA],[CX,DO,ET,FG,GE,GN,IA],[O,CX,DO,ET,FG,GN,IA],[CX,DO,DT,FG,GN,HU,IA],[CX,DO,FG,GN,GP,HU,IA],[CX,DO,FG,GN,GP,IA],[CX,DO,FA,FG,GE,GN,IA],[G,CX,DO,DR,FG,GN,HU,IA],[CX,DO,DR,FG,GN,HU,IA],[G,CX,DL,DO,FG,GN,HU,IA],[G,CX,DO,FG,GG,GN,HU,IA],[CX,DO,FG,GG,GN,HU,IA],[G,CX,DO,FG,GE,GN,IA],[CX,DO,FG,GN,HD,HU,IA],[AA,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GE,GN,GW,IA],[CJ,CX,DO,FG,GE,GN,IA],[CX,DF,DO,FG,GE,GN,IA],[CX,DO,FG,GE,GN,HD,IA],[X,CX,DO,FG,GE,GN,IA],[BM,CX,DO,FG,GE,GN,IA],[CX,DO,ES,FG,GE,GN,IA],[AA,CX,DO,FG,GE,GN,IA],[CX,DO,FG,GE,GN,IA,IS],[I,CX,DO,FG,GE,GN,IA],[CX,DO,DV,FG,GN,HU,IA],[CX,DO,EU,FG,GN,HU,IA],[CA,CX,DO,FG,GN,HU,IA],[CX,DO,FF,FG,GN,HU,IA],[CX,DO,FG,GN,HT,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8_2 : LevelN true n48_T 8 n48_d8_2 :=
  levelStep_fast (nl := 296) (nx := n48_x7) (hintZip n48_h 6229 (hintWords 32 102 [0x1100c8320400190810002000419208832088421084f90040900100c8324401010640002100021004240902320c8320c8320c9f18c8401064010642108419064,0x1201084212440102400084000320002107fe4f90241906420083200832108420c8320c64580646816448c0220c992089518c6419064190632340b20c8b00084,0x16104810d8402042903401084014a4010fdc14ffe90000100421084214f5494a7e95042119003206310062120c81885c1704212128109231200840008400240,0x1200420581a0081600864008640084210c8010c815afff5057e000000fa7e9ffeb5fd7f6212d9fff2948bf60584207fe48c495f81ad0002100001ffc3d52bb2,0x1a100020081ad0840100412004120000000640056a09002108640035a0004200843f08421000216840108421083ffafc12004210c8006b41ffffe10842104801,0x1207c12000000042007fe0903edfb640035a0005c090021fb420034216b4207382ef841ffffe0903edfb640035a0fffff0ffe100000081cd901a1048010340e,0x2190000003e19024090021048209024090020081a0acbf2afff597ff2a87e197c3ff87ff0ffe1affffffe5ffcbffffc3ff84320c82e97c320c832ffc219065f,0x2008000003f2080200802100420080200840000000ad400084000840108421080210842107ff5f8001083ffffc2108420900209002100432004320042108640,0x421884258842688429084208842108411085910843108461084000000afc006b400084000840108421083ffafc006b41ffffe10842000000680200040100421,0x322908220b84ec88c23092ba2c340a56e9072b48842a084258842c88429084208842485215872b0842110822c8842318d43196632cc631842308c2108c631a22,0x15d084218806018220583ed080205840b5804190021100210802108061882211812bfac320a56e907eb48521585cb084214fcdf5196652e4609826e9922a0962,0x16b001cb583ffffc00ffc1ffffe05ac1ffffe05ac00000000000b00400fac2007f2007dad9000108001080200842000421080210842107fbf5000d680010815d,0x1fffe000042002d6087e1f08421583ebfad600000007ff9f801ff80000024000160cafe0ffc00ffc0efff3ffac0b5adcb000000480002c0bfac195ac0b02c1f,0x16b07d6b00000000000056006720004200656b5800108020084205816b5856008421086a0583e0583e158160f85605816b02c1f5ac0b07f2b5ac1fcad6b0056b,0x160067200042002d60005c09002e0800b0ad6b581d90e72107ffff80010800b583ffffc3ff85c0581c0581d2581600ac0b02d60583eb58160cad60cad606ad7f,0x44110441448220c8222c8213482148821048210844490894a5294a529108892084209124108c4313e93108621886218842108220c8620886218800000000012,0x1cecfbe7c9ffef1cfea843ffffffad7d5f04f5087e10d421f87e1ffc3ff87e7f9fe7f9ea7a9ff5f9cff3fcff3fcff3fcff3fce9211292113fffffff904419084,0x108120127291000318001481200a420880214a4204a429484091a46000fe000c7f1822018e3f183e3f8fe3f8c2138432384f2f04e7f37cb3b4ebf57c7f9fce,0x2e0b821084221048e2084210499208443128421886218862088321882208832188221886200000006018000900120440300c1102c090340b00c6000c6004a40,0x1c1084217082e7087f1fc63f8fe3f8fe310cc2f8fe349089090890b9c1fb92411064111c4109c410be41082410a241106411164109a410a44108241084222484,0x20900410844000c6000420004210802008421880210842107c7518003f80031fc60880638fc60f8fe3f8fe348c6908c690b9c1fb922189c270be208923185c1,0x3e7f9fe7f9ea13fc21084ff084213ac213b42b3ffe1084ffc842138421f9c27f9c270000000c03000200801f9041100c030440b0340102c03180031801290001,0x102409080a1014229442100120484090240902350c841848408c609ce1f1cfe0b83e39fc10843fffff50842708421084210842108421084f53d4e7f9fe7f9fe7,0x1dfca048a7c3ff8641f8641422411085f17c48fa042a7cdfb9a46f9a4841a371a2281984840ae135ee6421144011f6a11202108420484210840908fa10840902,0x10235048408c602288021a84210812108fa108fa100419064525fa2248a23f247e5140fe34468b439bffb51f5fe524050144908f8be812048120280a10140448,0xb10242008420528007d6b5800d680421644210022f8840018d43000b580063004210840188c2100c6319081210842102409024090842034420481210240902,0x1f37fe002d600210012102f9be688168181681081242d0142d0242d0d409015ad1f5ad035ad115ad0000000000009000b00042a080200842000420440200c02,0x10100084003ff0010805048fa04320d0340c8320c9f18c84010640210422104190640000040100448085811f1650040848101084201ff800b58008403e246502,0x8420c8320c4458044680449080211022113e21106411064110422500b40d0b000840450340d144206445008a81150450240d024204440888120084211400d03,0x10806f9bf41080210040108221004010be21080210be21084210084000840024004804210841100411000210009480094802113e4110641908020c8020c84,0x147d01003fbafc0042000db40f421f207d1f44801dff600000000000a8015044400080207c00008151001ff801ff801ff804017c40300dffd0df003e6003e6,0x25204be89201203512434010481f048080200000012901157d500920280e5086bda8055120551204a485a1a06a160085000fc12023e80002d07de8fa1f2,0xcd304c1308c61442334423304c132008022bfaa01240501fa2a8902a89025240428007e002100ffd1f47e400a3e80801ffd7e002100fa11f903e8fa2400ffff,0xc209be6a7db4084210842108682a0be26882110422884611862158421685610842108421104410bb21088410842108421084210fc411042110842153e6adcd7,0x16068020581606802058002a0160109ab10160109ab1000208001f81600adab581600adab58001083e20e72207cd5f816032dab581601ae2b5800608046,0xfdedeb07d7f5ac1fdff745b5619068bfb43f5d05412c4d148411503f0ac2d584210fc41fe454f9ab732ccd5c8c1308c6104d73500b0340b0440b00c0b00840,0x125801f7e7e003da05816f5e560a8160f8160fc9605802b02c0b58160fad60581ab783ff0480dfb40072d6b07df9ce5eb0057f5ac00fefff0036d0016b,0x3e3f8c56b0a3f1da3618fff1ffe3ffed6b5ac2b0ad6b5adfb66dfb7c56b5bf6b5ad615856b5896b7ec31dac418ed6b0ac2b0ac24dac1b5ac215842b585610000,0x2c31dbfffffff4dad64dbf615be2fd856f8a361d8768d9766fdb65fe560fc3697c49b06cecfec2b586318edf4fd3f4fd3f17c56fd8421085fb7c7fffc76f8fe3,0x2c010ad6102c1b5ad6b0ac2b0ac2ffed6b5ac2b0ad615856b5ad6b66dfb7edfb0ad6b7ed6b12d6b7ec318ec41dad6b0ac2b0ac2b5842b5842b7ed6b0ac2b0c76,0x2c197e41b7c56fd856f8ea3b007f00063f8c11b0c71f8ec2b585f1fc76b56bffd6d6b5b36fd896b5ad6b02d6102d5b5ad615ad64fec2b5adfb0c84b1076b5ac2,0x24f5e5af6fd6fad5e1ffdfff85ff3fdff3fdf6002d618060b4812003f2902361d8768d9606d9a05d84205ad6b585605842b0812b0ac1b0ad618ec09480094812,0x6d6842dfff3f0fdc1f9cfff9cffafeb5cff27abeb97e6affe5f9fbfe73fff5fd7f5cfff9fbf3fcbea7a9ff5f9cff3fcff3fcef3edff3fcf9c9ff2fd42ff86bf,0x1ab8b46d1b62d5ac210b5bf5b561685ab6b42d5842d6842d6e7f9fadad5e5a26b5a26b4216b82e0ad610b5615ad6b68421685ce0bb21fffffffd6d6ae2d1b62d,0x42108426884210a94a516d6b72b6b5ad10859108c6350c6598cb318c610842318c68884218842fac42109a21084d10841108421082210b2210862108c2109ab,0x1adffffffb5bf6ffed6b5ad5b5abffffffb43f6fc2dfb5ad6b56d6afff87f30fffffffd6b5b7edfb5ab5b5abfaffffffff87ff0a2e8ba52945b5ad6ac4210962,0xdfb4005ac1fcc339803ffffc006fc0bfad6b583ffffff0fc2a0583e0583f25816b0656b0656b0056b07d6b0356b6ffff6fffffffff0b5bf0fdadfafeb6b5ad,0x2108421ad560583ff58160f85605ac1fcad6b07f2b5ac015ac1fffe000042002d6087e1f08421583ebfafebfad60000000000092c00ffc006b4005ac00ffc12,0x17f0fc2b5afedf842d0b42b5842b0afff0ff21ffffffffed6b5adfb5a10b56d6afffcfc3ff8400000000002b00339000210032b5ac00084010042102c0b5ac2b,0x210d4210fc210fc210843f084210b421ffc21087f9084215ad7f0843f0842d6fdad6d5a1685a10b9ad6fda10b5ad5b561085ad6e7f9fe5ad6b5bf6b4216adad,0x160f8160749605ac195ac195ac0d5afeb583eb58021087cb6ac2d0fbf9f04210adad6fd610843f0842108421585610ad61084210fbfffc3c10842b6b570fc3e1,0x16007f7ff801b6800b581fbdbd60fafeb583fbfec00000000024b00339000210016b0003f04801f840b0ad6b583f90e72107ffff80010800b583ffffc3ff86a0,0x2f0b5af6b5ab5bc2d6bf2d0bffb6bf3b6bc00000000024b003efcfc007b40b02debcaea0583e0583f25816b0356f07fe0901bf6801f5ad60fbf39cbd600afeb,0x2bf38007f8007f83e7f9fe7f9fed6ffeb6adad6fdff7b5af6b5ebcadad5bffffffed6b5ad5b5adcafefce72ffff7ffedbb6ed7b6adfbdbffbfef3f6bf3f6bdad,0x1f5ac1f5ac0b58020680206800d001a06b40d02c15581ad0640d3b4ff000e7001ad001ad07c013b4e105407f9c1f035ad001ad07ff9fe7ff034ed3fc15054ff,0x3108c210842000015581605824b000e7001ad0016b000e70480dab4005ac1fce739c83e7a9c003fc005ac1f3fcff3fced583f25816b0656b0656b0056b07d6b,0x1ab08421584210af35cd56d6ac2108621184618856b085a15ac21084210844108721104210856b0856b0842108421084215ad7fffebffadad584210fff9fc423,0x42a204b40902120480a111408434084b4084d40852409014090212281a05616ac28404424650210828ca042318d43196632cc841848408421a0c8108c6319ab,0x63000210002108401084210fc1f1febf18003f8003f83e3f8fe3f8e20180608816068020580208802008041c80211006318c71047e3051745a288a23ed46568,0x10204902405024084801080005a0021001091f408400a3e8100c4313f43108021880420844208220d06408862188000000000000800100063001ad0002100063,0x24bfb43f5e463fadad5c821954630ac2d584210ffe1fe423f8ea31ac7f5fc7f1fc7f1fc7f1808402088023e047c081106822048020480a111408834088b4080d,0x356358463]) (hintWords 1024 51 [0x29148521482909cc8310271485209cc80a4c8320270442709c2709c2709c278b05314d2749deb14d8b55d144501349d2714de78ae2a79c53628260985314987,0x1e0782909cc809c27320293213b09c2709c2709c2709d3b8c22c14c5314e2a8be2e8b6167b1dc14dd209d8d5642709c275202714c2709d3e050110445214853,0x148c811046310b02b0a0140a0280ac2b0511836d18469184692b4691a4611a1a518460130ad190512a4651a4611946518469194a5198c853148273101109a31,0x380e2367a23319d0619d0619e2a8d63485c67775071042b1042b64d5a11445114451144511445328394b12c8cc396482b0ac140ac2b0ac2b0ac2b0ac110ac2b,0x10174da11485214c4e19d13138451144511445114451163a046398dc2c0ac418e8270e0380e0380e0380e2398e01e078380e0380e0380e237440380e0380e038,0x1334cd2749e3b37da337cdf37cdf37c1190453900521490a68839138260e42b3302b0ac2b1485243c53404528fe3e09a3d1490f8f23b4050109826098527b9ed,0x2b0ac2b04411099f10b00c098390ac2b0ac2614df00303c0451d0e43c14c3c8fc273e91c0f03c09c273e91c3e83c3e867045ef14e3e09c320ac270c83937cdf,0x8f23d349051423c5090c8f451148ac507d1f323c8f23da523d5c0e0380e0380e0380e0380e03f9091449c5304da4050210a82a0444e19e277c82a0ac140ac2b,0x2c6a55d114451144511445926470452792a457a2449082b104410ae49921f514c270e0380e0380e24714d14919a7452454505349c136988f1408f451149108f,0x2787432778400ac4010440100401002b1002b1002b1002b10440044114dcec3b1370ad373d82b3d82b0ac2b08421084210fc210b24d084218b12749e4c92df6,0x2b11445114450321e0ac40104401002b1002b1002b1004093c2d938400ac401002b1004011445100401004011440114451002b100400ac40114451002b10040,0x1d50a1b30a02896014046579582c0ac419541192cec950ec8d22e8b61f7e1df3b1d40adb25802b1042b5242b0ac2b5065394a329442c0ac286c4280a00c0ae50,0x2119c67084537e821759b60c8320c8210842b934219702a138678a6597e65b0adb50ac2b0ac2b0ae358a2200ac2b6d02b0ac2b0ac2b0ac2b9682b0ae4c9662f,0xc0e0380e0380e0380e0520300c0ac0c0ac0c0ac2b8882b11445114451141497c2b0ae5e976368c22119de019c410adb7584451144511445114210842108421,0x441109a24099e1030380e0380e0380e0380441142a606f80c031bd])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_d8 : List (List Nat) := (n48_d8_0 ++ (n48_d8_1 ++ n48_d8_2))
theorem n48_l8 : LevelN true n48_T 8 n48_d8 := (LevelN_append n48_l8_0 (LevelN_append n48_l8_1 n48_l8_2))
def n48_x8 := toC16 n48_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len8 : 187 = n48_d8.length := by decide +kernel
def n48_d9 := [[CX,DO,EQ,FG,GN,HU,IA],[CE,CX,DO,FG,GN,HU,IA],[CH,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GN,GX,HU,IA],[CK,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GN,HU,IA,IJ],[DO,FG,GN,HU,IA,IJ],[C,DO,FG,GN,HU,IA],[CX,DD,DO,FG,GN,HU,IA],[CX,DO,GC,GN,HU,IA],[BE,CX,DO,FG,GN,HU,IA],[BE,CX,DO,GN,HU,IA],[CX,DG,DO,FG,GN,HU,IA],[CX,DO,FG,GN,HI,HU,IA],[U,CX,DO,FG,GN,HU,IA],[BP,CX,DO,FG,GN,HU,IA],[CX,DK,DO,FG,GN,HU,IA],[BW,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GN,HU,IA,IN],[D,CX,DO,FG,GN,HU,IA],[CX,DO,ET,FG,GN,HU,IA],[Z,CX,DO,FG,GN,HU,IA],[CX,DO,FA,FG,GN,HU,IA],[G,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GE,GN,HU,IA],[CX,DO,FG,GE,GN,IA],[O,CX,DO,FG,GN,IA],[AD,CX,DO,FG,GN,HU,IA],[CX,DO,FG,GN,HU,IA,IT],[J,CX,DO,FG,GN,HU,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l9 : LevelN true n48_T 9 n48_d9 :=
  levelStep_fast (nl := 187) (nx := n48_x8) (hintZip n48_h 3099 (hintWords 32 102 [0x3ff8ffee77ff1ffe3fbbaffbfef58fe3f8d63f8bbae8ffbf8ffbf8ffbf8ffbf8ffb1ffe2eebbbfeffbfbf7ffefffd8fe3f8c63d8f63d8f63d8f5ce8ba3febbfd,0x3f175dd7f84378fff1705c10842175c2e7063f8fe318f63dfc431ff63d8f5dfeba2e0d62e8fe2e8b9ce8b9ce8fc3f8fc2e8ffeebba3ffbaee8b9c1fba31ffe31,0x5f17c51ffe3f57d5f57d5f12bff147e6fc4d1344d1344dff9be6f8a2689ab1f8bf1a8bff709dff8bfff8bfff8bff1395f17d4e17fe68fff18fff10b9c1fba3f,0x1a1fb7ff0c7ff8fdadbfeff8fe3fbfc21bc7ff8fc2d0fc3f8fe2e084210fee1ffc31fc6b18c5b1ffff1fc7e1ffff1bc6f154431ffe31ffe3fffffffc45f17c5f,0x25fbabff547f1fc631fc65fffff1fca378dff1547eafc7f1fc6b1fc9d174bf1ffe5fbfe3fbfe2e57e3f53a3ffc63ffc7f1ac7f1ac7f1fbbedfc7fffb63ffc43f,0x15f88fe38fd5f57d5f57eeaffd55a8ea3fffe3afc7f8fc7f8fc7f8d4758fc7f8fc7f8fc7f8fc7f8fc71ffe31ffe32fca5f947ff8cbff94aff947ff8c95f9495f,0x3fffd6bfffffffd7fffd7ffffff5afffffffffffc7ffbbff1b87fffff118e3ffffff1fc7ffffff88fe38fffffffffbfc7f1fef1f8c7f8feffbfeffbfd4e1fc6e,0x3f5fd7fffffffafff5ffffffffffafff5ffffffffffffffffffffffffffffffffffffffffffffffffffffebffd7f5fd7fffd6bfad6bffd7fffffffafffffd7ff,0x2e707ee48a82709c2f882248521705c108421709c1fb9d54b85f4b84e7384e7385f0fc5f0b85ffb84e7053f37d465194651826118c209ba670be6f99c2afff5,0x3ee139df17fff17fff139c2fffff37c5f37c4efbbffffffffb9dfffffffffee77ffffffff77dce739df77ddffffffffffffb9dfffffffffff77fee4ffe90fc29,0x3fffffffffe9ffd29ffd3ff73bfffd3e2fd3e2ffdc273be2fffe2fffe2a7ff4739cefbbeefb9dffffee153e6fdcd735cd735cdf17cdf37c5735cd5a7c5fa545f,0x1c1ffdce707ff739c1ffc29ff7ea4cbaaec821eabaae87bd0b83feffae0bbeeffffffffee77fff77dce739df77ddffffffffdceffffffbbff77fffffdcefffff,0x3ff87fffd7fffb5bfffffff87e1ffffff843ffffff0ffe14cbe90c8290ba41fc93ffa65ffca410c92148641f85c1f87ee0b9c1738354b83f4b82e9382e9383f,0x3ffffc3ffffff0bbe1ff7e1ff7e16d5b5f86bff86bff87eefb7e1fffed0fc3ff87ed0ffff6ffe1ad6b5fb5bffffe1f87fff843fa86a1705a1ffc3f0fc3f707ff,0x3f0fe5f0fe4973521f8521fb43f6a6b54b9ad77c21fa4290b82d0fdc1f87e17382e7053fed549535bd5043d5755d0f7a1aa7e1aa7e1fbbedf87eefb7e1ffc3f,0x17f97e419065f0fe41ffff2afff597ff290432a87e1907e1fb83f0b83ff87ff0d7ffffff2ffe520865ffffe1ffc350fe5f0d65f0ba4e0fe4e707e1fcbe1fcbff,0x241fad3fca56ece7eb904324852172dc1739c10842e705d90d52e5fd2e5b9cbf87ebf85cbffdd972fff765cb73829ff7ea4afaa5c821eabaae87bd0b97feffae,0x3f9faf395cbf9939ce739ce739cb939d273b2ecbbfffffff5ffeb97ff2fff3f77ddf73beb73aab7396e97d7f97d6ecfd6ecfd6e739dffaddffad2b72c320a56e,0x1231a6bf73bfffa7e3f8fe948c69ffddfffebfad5354b875725c9727e9aa7ff4ffe9f8fe3f8fe3f8fe3fffe31fc7f1fc7f1fc7f1fc7f1b96e5fe5f92dd297d79,0x2e0b8210842ef85ce08fe3f8c7f1fc7f1fc7f1fc7f1fc7f70dce70dce70fe1f8fe170fff77dc3ffddf70dce0fc6e1fc6e1b9c3727e370fe948c69fa7e3f8fe9,0x3f2709d2f8bff97fe2a7ff497ff297ff2f8bfff8be277fff70a9f37ee691be691ae6118c2f8be6f9be2b9ae648c6908c690b9c1fb9231a5df77fe10feae4b86e,0x3e6adcd7334d7304c23184135cd5a7c55a7c5fffdbf17ddf6fc5ff87ff1383f17c3f17cdf17cdf1525fa525fa4bf297e54f8bf41485f17e5f17fffad3e2fd2a2,0x17f73beb93bf2f8b3fc8be273bff70a9f37ee659beb91ae6118c2f8be6f9be2b9ae6a7db40fc340fda1fb682a0be268bffffc3f1503f0fc2d084210fc41ffc54,0x6617c7f1ffe3ffdc277fe2fffe2fd7e2ad44effc5ffb85f1fc5f1fc545fd7497e8bfca5f5d3e2fd05f5b84efe642c8ab4f8bf4a8bff5fe5f17e5f139c2a7ff4,0x3fffffff5fdbf6fd726b65f5fdbf6fd7ffe7eeffff418e9418e95ffebffd7f4f8ea2ffc5ff8bff157e2a0c74ffffffd6bff8bfff8be3f8ffff8c7f1fc7f1fc62,0x3ffffffffffffab7ebfb6ab6c9b2fafeefb5df6d5bf5fdb55ffeb739b9fe6bf5fdbf6fd726b65f5fdbf6fd7577ddf5fdbf6fd7f937ed97d6e6fdae5fff9fe5d5,0x3fffbbff77feeaffffffffffffffffddffbaaefbbffffddf739ce77ddf77ebfad7ffaffffafff5ffffffffffafff5ffffffffffffffffffffaffffffffffffff,0x172086550d42b0b57f087e10ffe1fe43fffebffadad5c82197ff9f87ff0d7ff5d7ff5ffff5ffe1fe7ebfe7eb707ebf87ebfffebfffebfd7f5afff5fffffabbee,0x1bfffc7f1ffff18fff6b7ff087ff0fc7f1b83518c3f0b4210843ff87ff0fc7f1fc7f1fc7f1febf18fe3f8fe3f8fe3f8fe3f8dab6ac320c9df6fc3f5e6b9aadad,0x3f2fffffffc751d463f8fe3f8fe3f8fe3f8fe3ffc759386e97c75acabff8ebff8dd5f8eb570fe3f8ea3f8ff51ffee6fc7f1ffff6b463affe1f87e3affe1fb43f,0x7c6397ffff8eb295652acbe31fe5ffca5ffcaa31d65ffca5f]) (hintWords 512 56 [0x1c04c703816848242d0651a8a1108d1286150984870381c0e0183ea10f870380984c1941090487c120884680120984e7e381c4f8193d9e04c180c16848180c,0x604470381c0e0183e1c832943e1c04c2613060e0703e1cd2419480984c261209830260c0904c26130984826130884418120603024130984c70381c0e28e38,0x6048180c09030180c0983024120604422381c04422110a044234f1f04470380884422111c0e04e13088469c111c0e04f4d08846994b098304e11060442211,0x9052aa3e1fd501953a904c5a1406030243e090f8242d0915c242d090b4242d1c0e070380603070382914822381c1482351a814c181229044181108830240c,0xb285029640a0507c3e0a58ec561b015ebe57af0301814090fc255d090f87f5c09044181208d6c255a09030180c1f0fc19591f04c2413ac55c28131f84c1956,0x16850280c0a030180c06030260c098305a0c168305a140a0507c12095bc7c141f5b8256db6052d6141f5a828570904ad3680a05028141f0f82857b3d982412,0x984e78261309af41309de6f01108ce42b70af03024140a030180c0a05019770a05026130a04c281306032ec140a05028140a5d4180cba5cee413b884ee014,0xc30442385c204c261306048240c47a3d1f83c123f0380bfdf8261509a3c26150a8a82615098551f7dbe5ec2b390aa3ee213afd4826fe09d40274b0984c2613,0xf673379acce632e150a8548f96ca91c4c261309b2993c96443d900a8782a13c7854278e0a84f1a261363316130a84c2a13b958290150a91f1589c40e61f87,0x6030180c296b3565329148a41108eaa75a9d4054261108dd2c40c090783c1ed3e983da5d268f441ed0e833e1eb991ec3530f11c8f5123d308e479e87b3d9d,0x88502211d9ec822110884423b1d8044221180ebc2611088475c1108844233a08844239fc5dee020c06030180c060335a1106044221116844181108844180c,0x2989c4f3edd6e7710fdb84c278408844181209030221108844221108844181108ed822110a044221108ed76811088442a13088442211060441811088442211,0x158ac570f088461e13878ac242b0671829c50a7102211e1f082a130a05018122914b83c0dfefb7bbc29948a5bb2904423a0c65f0a77513d8ea8272914a9227,0xdd0479414e4850278a09f202826134144c26dde844d7d8284818120605029640a55470381c0e070381c0e02814e385028531f05056141f0ac562b1589c7c2b,0x984c221113098a452088471a530a94f09d1e873eed67290481812067384c26880984c140a0e070381c0e070381c0539a1108f3396260a84c4c0c0943c2811,0x9030240c130982211298442611088444c53c7054a60c08847b7da08844281108844221508847b2110604418112909bb1d7eb054a413088442611eaf53a7d2,0xa55c70381c0e070380984c283f1f853c3e008847abdfc577bba0c090481826130abb8141504c26141504c262a08847a426130ab8bafc78aa1e2a15050282b,0xe385029c6df6c21fe3d1646fc14158507c2b16830280c09030240c1f0ac562b1f0ac283ff105026130a04c7e140a84fac141f8fc29bcd5e402615098502968,0xde8476211d67abd3e8f3e8f242cbf8b2f577065aab20c06044220cf3033ca0ca5030580ca3832840c0a05022140a044281408844282c0a053b813f204fa414,0x150a82211ec053801108e9327801505018141f0301811088307c0c1f030183e0a4ec2814150a8183e08847dded0a05029e2160b02211eb8b3d82cf5f3b93bf,0x6030196b060e070381c0e070381c0442211e08474b94c0830182b060ac182b158ac185208948233b0a0442211f8044261108fbc220c15844182b088442214,0x1c0e070381c0e022110a0982626eaee8181206044281108847e6110a04422110884422110884c4c1108fc84c26130504c11137c422110a6984d82850302211,0x1490a11088444c26291484c11291482211d3898a783298987038])) n48_cfg n48_l8 n48_len8 rfl (by decide +kernel)
def n48_x9 := toC16 n48_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len9 : 30 = n48_d9.length := by decide +kernel
def n48_d10 := [[CX,DO,FG,GN,HU,IA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l10 : LevelN true n48_T 10 n48_d10 :=
  levelStep_fast (nl := 30) (nx := n48_x9) (hintWords 512 56 [0xa052a5510a5402a140a850294f0ad382b4d0a5329614a50502949a451e8d45a250c2b420ad04294016cfe7c1416850282d9e8b6782d9d8542a2d9d0b6722d,0x28140a0502956aa852a953]) n48_cfg n48_l9 n48_len9 rfl (by decide +kernel)
def n48_x10 := toC16 n48_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len10 : 1 = n48_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 11 :=
  lowSearch n48_B n48_l10 (by decide +kernel)

def raw : Nat := 18172869144394286407
def wit : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n48_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 7)
    (by decide +kernel) (by decide +kernel) n48_B n48_L h hlt
end PEqualNP.Outside.V_meta_127908__k13
theorem PEqualNP.Outside.V_meta_127908__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172869144394286407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172869144394286407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127908__k13.upper, PEqualNP.Outside.V_meta_127908__k13.lower⟩
