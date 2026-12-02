import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127778__k13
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


def w0 : Nat := 0xfaaa0000

def w1 : Nat := 0xfaaaaaaa

def w2 : Nat := 0xfaaafaaa

def w3 : Nat := 0xffff0000

def w4 : Nat := 0xcccccccccccc

def w5 : Nat := 0xf0f0f0f0f0f0

def w6 : Nat := 0xfaaa0000faaa

def w7 : Nat := 0xfaaafaaafaaa

def w8 : Nat := 0xfafafafafafa

def w9 : Nat := 0xfcfcfcfcfcfc

def w10 : Nat := 0xa000a000a000a

def w11 : Nat := 0xc000c000c000c

def w12 : Nat := 0x22002200220022

def w13 : Nat := 0x88008800880088

def w14 : Nat := 0xaa00aa00aa00aa

def w15 : Nat := 0xcc00cc00cc00cc

def w16 : Nat := 0xce00ce00ce00ce

def w17 : Nat := 0xf0000000f00000

def w18 : Nat := 0xf000f000f000f0

def w19 : Nat := 0xf0f0f000f0f0f0

def w20 : Nat := 0xfc00fc00fc00fc

def w21 : Nat := 0x202020202020202

def w22 : Nat := 0x2aa02aa02aa02aa

def w23 : Nat := 0x300030003000300

def w24 : Nat := 0x30c030c030c030c

def w25 : Nat := 0x455000004550000

def w26 : Nat := 0x555000005550000

def w27 : Nat := 0x5550000ffff0000

def w28 : Nat := 0x5550000fffffaaa

def w29 : Nat := 0x5ff000005ff0000

def w30 : Nat := 0x808080808080808

def w31 : Nat := 0x8cc08cc08cc08cc

def w32 : Nat := 0xa000a000a000a00

def w33 : Nat := 0xa0a0a0a0a0a0a0a

def w34 : Nat := 0xaaa0aaa0aaa0aaa

def w35 : Nat := 0xc000c000c000c00

def w36 : Nat := 0xc0c0c0c0c0c0c0c

def w37 : Nat := 0xcae0cae0cae0cae

def w38 : Nat := 0xccc0ccc0ccc0ccc

def w39 : Nat := 0xcfc0cfc0cfc0cfc

def w40 : Nat := 0xcff00000cff0000

def w41 : Nat := 0xe0c0e0c0e0c0e0c

def w42 : Nat := 0xf000f000f000f00

def w43 : Nat := 0xf00ff000f00ff00

def w44 : Nat := 0xf0affaa0f0affaa

def w45 : Nat := 0xf0c0f0c0f0c0f0c

def w46 : Nat := 0xf0f00000f0f0000

def w47 : Nat := 0xff0ff000ff0ff00

def w48 : Nat := 0xfff00000fff0000

def w49 : Nat := 0x1555000015550000

def w50 : Nat := 0x2200220022002200

def w51 : Nat := 0x2222222222222222

def w52 : Nat := 0x2288228822882288

def w53 : Nat := 0x22aa22aa22aa22aa

def w54 : Nat := 0x2a0a2a0a2a0a2a0a

def w55 : Nat := 0x2a2a2a2a2a2a2a2a

def w56 : Nat := 0x3030303030303030

def w57 : Nat := 0x3030f0f03030f0f0

def w58 : Nat := 0x30f030f030f030f0

def w59 : Nat := 0x3300330033003300

def w60 : Nat := 0x3300ff003300ff00

def w61 : Nat := 0x3330330033303300

def w62 : Nat := 0x3330333033303330

def w63 : Nat := 0x3333000033330000

def w64 : Nat := 0x33cc33cc33cc33cc

def w65 : Nat := 0x3cfc3cfc3cfc3cfc

def w66 : Nat := 0x3f003f003f003f00

def w67 : Nat := 0x3fff00003fff0000

def w68 : Nat := 0x3fff3fff00000000

def w69 : Nat := 0x4444444444444444

def w70 : Nat := 0x44cc44cc44cc44cc

def w71 : Nat := 0x44ff000044ff0000

def w72 : Nat := 0x4c4c4c4c4c4c4c4c

def w73 : Nat := 0x5000500050005000

def w74 : Nat := 0x5050000050500000

def w75 : Nat := 0x5050505050505050

def w76 : Nat := 0x50f050f050f050f0

def w77 : Nat := 0x5454000054540000

def w78 : Nat := 0x5454545454545454

def w79 : Nat := 0x5500000055000000

def w80 : Nat := 0x5500550055005500

def w81 : Nat := 0x5544554455445544

def w82 : Nat := 0x5550555055505550

def w83 : Nat := 0x5555000055550000

def w84 : Nat := 0x5f005f005f005f00

def w85 : Nat := 0x7070707070707070

def w86 : Nat := 0x7700770077007700

def w87 : Nat := 0x8080808080808080

def w88 : Nat := 0x8800880088008800

def w89 : Nat := 0x8888888888888888

def w90 : Nat := 0x88aa88aa88aa88aa

def w91 : Nat := 0x8a888a888a888a88

def w92 : Nat := 0x8a8a8a8a8a8a8a8a

def w93 : Nat := 0xa000a000a000a000

def w94 : Nat := 0xa0a0a0a0a0a0a0a0

def w95 : Nat := 0xa0a0f0f0a0a0f0f0

def w96 : Nat := 0xa0aaa0aaa0aaa0aa

def w97 : Nat := 0xa0f00000a0f00000

def w98 : Nat := 0xa0f0a0f0a0f0a0f0

def w99 : Nat := 0xa2a0a2a0a2a0a2a0

def w100 : Nat := 0xa2a2a2a2a2a2a2a2

def w101 : Nat := 0xa2aaa2aaa2aaa2aa

def w102 : Nat := 0xa8a8a8a8a8a8a8a8

def w103 : Nat := 0xaa00aa00aa00aa00

def w104 : Nat := 0xaa00ff00aa00ff00

def w105 : Nat := 0xaa22aa22aa22aa22

def w106 : Nat := 0xaa88aa88aa88aa88

def w107 : Nat := 0xaaa0aaa0aaa0aaa0

def w108 : Nat := 0xaaa2aaa2aaa2aaa2

def w109 : Nat := 0xaaa8aaa8aaa8aaa8

def w110 : Nat := 0xaaaaaaaaaaaaaaaa

def w111 : Nat := 0xaafaaaaaaafaaaaa

def w112 : Nat := 0xaafaaafaaafaaafa

def w113 : Nat := 0xaafafafaaafafafa

def w114 : Nat := 0xacfca8a8acfca8a8

def w115 : Nat := 0xaeaeaeaeaeaeaeae

def w116 : Nat := 0xaeffaaaaaeffaaaa

def w117 : Nat := 0xaf00af00af00af00

def w118 : Nat := 0xaf00ff00af00ff00

def w119 : Nat := 0xafaaafaaafaaafaa

def w120 : Nat := 0xafaf0000afaf0000

def w121 : Nat := 0xafafaaaaafafaaaa

def w122 : Nat := 0xafff0000afff0000

def w123 : Nat := 0xafffaaaaafffaaaa

def w124 : Nat := 0xb0b0b0b0b0b0b0b0

def w125 : Nat := 0xb300b300b300b300

def w126 : Nat := 0xbabababababababa

def w127 : Nat := 0xbb00bb00bb00bb00

def w128 : Nat := 0xbbaabbaabbaabbaa

def w129 : Nat := 0xbbaaffaabbaaffaa

def w130 : Nat := 0xbbbb0000bbbb0000

def w131 : Nat := 0xbbbbaaaabbbbaaaa

def w132 : Nat := 0xbbbbbbbb00000000

def w133 : Nat := 0xc000c000c000c000

def w134 : Nat := 0xc0c0c0c0c0c0c0c0

def w135 : Nat := 0xc0c0f0c0c0c0f0c0

def w136 : Nat := 0xc0ccc0ccc0ccc0cc

def w137 : Nat := 0xc0f0c0f0c0f0c0f0

def w138 : Nat := 0xc4c4c4c4c4c4c4c4

def w139 : Nat := 0xcc00cc00cc00cc00

def w140 : Nat := 0xcc44cc44cc44cc44

def w141 : Nat := 0xccc0ccc0ccc0ccc0

def w142 : Nat := 0xcccc0000cccc0000

def w143 : Nat := 0xcccc0c0c0c0c0c0c

def w144 : Nat := 0xcccccccccccccccc

def w145 : Nat := 0xccccfcfcfcfcfcfc

def w146 : Nat := 0xcceecceecceeccee

def w147 : Nat := 0xccfcccccccfccccc

def w148 : Nat := 0xccff0000ccff0000

def w149 : Nat := 0xce00ce00ce00ce00

def w150 : Nat := 0xcececececececece

def w151 : Nat := 0xcf00cf00cf00cf00

def w152 : Nat := 0xcfcccfcccfcccfcc

def w153 : Nat := 0xcfccffcccfccffcc

def w154 : Nat := 0xcfcf0000cfcf0000

def w155 : Nat := 0xcffcffcccffcffcc

def w156 : Nat := 0xd0d0d0d0d0d0d0d0

def w157 : Nat := 0xdcdcdcdcdcdcdcdc

def w158 : Nat := 0xdd00dd00dd00dd00

def w159 : Nat := 0xe0e0e0e0e0e0e0e0

def w160 : Nat := 0xeaaaeaaaeaaaeaaa

def w161 : Nat := 0xeaeaeaeaeaeaeaea

def w162 : Nat := 0xeaeafaeaeaeafaea

def w163 : Nat := 0xecececececececec

def w164 : Nat := 0xecfcccccecfccccc

def w165 : Nat := 0xeeaaeeaaeeaaeeaa

def w166 : Nat := 0xeecceecceecceecc

def w167 : Nat := 0xeeee0000eeee0000

def w168 : Nat := 0xeeeeaaaaeeeeaaaa

def w169 : Nat := 0xeeeeeeeeeeeeeeee

def w170 : Nat := 0xeeffaaaaeeffaaaa

def w171 : Nat := 0xefccefccefccefcc

def w172 : Nat := 0xefccffccefccffcc

def w173 : Nat := 0xefefaaaaefefaaaa

def w174 : Nat := 0xf0000000f0000000

def w175 : Nat := 0xf000f000f000f000

def w176 : Nat := 0xf000f0f0f000f0f0

def w177 : Nat := 0xf000ff00f000ff00

def w178 : Nat := 0xf030f030f030f030

def w179 : Nat := 0xf050f050f050f050

def w180 : Nat := 0xf0a00000f0a00000

def w181 : Nat := 0xf0a0f0a0f0a0f0a0

def w182 : Nat := 0xf0c0f0c0f0c0f0c0

def w183 : Nat := 0xf0f00000f0f00000

def w184 : Nat := 0xf0f0f0f0f0f0f0f0

def w185 : Nat := 0xf0f2f0f2f0f2f0f2

def w186 : Nat := 0xf0f8f0f8f0f8f0f8

def w187 : Nat := 0xf0faf0faf0faf0fa

def w188 : Nat := 0xf0fcf0fcf0fcf0fc

def w189 : Nat := 0xf0ff0000f0ff0000

def w190 : Nat := 0xf200f200f200f200

def w191 : Nat := 0xf2f2f2f2f2f2f2f2

def w192 : Nat := 0xf300f300f300f300

def w193 : Nat := 0xf3f0f3f0f3f0f3f0

def w194 : Nat := 0xf3f30000f3f30000

def w195 : Nat := 0xf500f500f500f500

def w196 : Nat := 0xf555f000f555f000

def w197 : Nat := 0xf5f05500f5f05500

def w198 : Nat := 0xf755f300f755f300

def w199 : Nat := 0xf8f0f8f0f8f0f8f0

def w200 : Nat := 0xf8f8f8f8f8f8f8f8

def w201 : Nat := 0xf8faf8faf8faf8fa

def w202 : Nat := 0xfa00aa00fa00aa00

def w203 : Nat := 0xfa00fa00fa00fa00

def w204 : Nat := 0xfaaa000000000000

def w205 : Nat := 0xfaaa0000faaa0000

def w206 : Nat := 0xfaaaaaaafaaaaaaa

def w207 : Nat := 0xfaaafaaa00000000

def w208 : Nat := 0xfaaafaaa0000faaa

def w209 : Nat := 0xfaaafaaafaaafaaa

def w210 : Nat := 0xfaaaffaafaaaffaa

def w211 : Nat := 0xfaf0faf0faf0faf0

def w212 : Nat := 0xfafa0000fafa0000

def w213 : Nat := 0xfafaaaaafafaaaaa

def w214 : Nat := 0xfafafafa00000000

def w215 : Nat := 0xfafafafafafafafa

def w216 : Nat := 0xfbaa0000fbaa0000

def w217 : Nat := 0xfbaafbaafbaafbaa

def w218 : Nat := 0xfc00fc00fc00fc00

def w219 : Nat := 0xfcf0fcf0fcf0fcf0

def w220 : Nat := 0xfcfc000000000000

def w221 : Nat := 0xfcfc0000fcfc0000

def w222 : Nat := 0xfcfcfcfc00000000

def w223 : Nat := 0xfcfcfcfcfcfcfcfc

def w224 : Nat := 0xfdccfdccfdccfdcc

def w225 : Nat := 0xfdf0fdf0fdf0fdf0

def w226 : Nat := 0xff000000ff000000

def w227 : Nat := 0xff00f000f000f000

def w228 : Nat := 0xff00ff00ff00ff00

def w229 : Nat := 0xff0aff0aff0aff0a

def w230 : Nat := 0xff0cff0cff0cff0c

def w231 : Nat := 0xff22ff22ff22ff22

def w232 : Nat := 0xff88ff88ff88ff88

def w233 : Nat := 0xffaaaaaa00000000

def w234 : Nat := 0xffaaaaaaffaaaaaa

def w235 : Nat := 0xffaaffaaffaaffaa

def w236 : Nat := 0xffccffccffccffcc

def w237 : Nat := 0xfff0ff00fff0ff00

def w238 : Nat := 0xfff0fff0fff0fff0

def w239 : Nat := 0xfffcfffcfffcfffc

def w240 : Nat := 0xffff000000000000

def w241 : Nat := 0xffff000005550000

def w242 : Nat := 0xffff0000ffff0000

def w243 : Nat := 0xffff444444444444

def w244 : Nat := 0xffffcccccccccccc

def w245 : Nat := 0xfffff0f0f0f0f0f0

def w246 : Nat := 0xfffffaaafffffaaa

def w247 : Nat := 0xffffffff00000000

def n3_T : Nat := 0x2828282828282828
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,32]
def n3_QM : List Nat := [1,2,4,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 63 2 6 64 65 0xfff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w89,w94],[w33,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1_0 : LevelN true n3_T 1 n3_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_d1 : List (List Nat) := n3_d1_0
theorem n3_l1 : LevelN true n3_T 1 n3_d1 := n3_l1_0
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 2 = n3_d1.length := by decide +kernel
def n3_d2_0 : List (List Nat) := [[w89,w110,w184],[w33,w110,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 64 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 32 [0x6c]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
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
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d1_0 : List (List Nat) := [[w110,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1_0 : LevelN true n4_T 1 n4_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_d1 : List (List Nat) := n4_d1_0
theorem n4_l1 : LevelN true n4_T 1 n4_d1 := n4_l1_0
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2_0 : List (List Nat) := [[w110,w134,w144],[w110,w134],[w36,w110,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 64 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 3 = n4_d2.length := by decide +kernel
def n4_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 :=
  levelStep_fast (nl := 3) (nx := n4_x2) (hintWords 8 21 [0x5458]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)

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
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d2_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 1 = n6_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 :=
  lowSearch n6_B n6_l2 (by decide +kernel)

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
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w144,w159],[w157,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w144,w169,w184],[w51,w144,w184],[w94,w144,w184],[w75,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 64 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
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

def n9_T : Nat := 0x2ce02ce02ce02ce0
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n9_B n6_B n6_L (by decide +kernel)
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
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w110,w134,w139,w184],[w110,w144,w151,w184],[w56,w110,w139,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x175]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 3 = n9_d3.length := by decide +kernel
def n9_d4_0 : List (List Nat) := [[w110,w134,w144,w184,w228],[w56,w110,w144,w184,w228],[w110,w139,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 3) (nx := n9_x3) (hintWords 16 16 [0x5755575a91238432,0xa81157]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 3 = n9_d4.length := by decide +kernel
def n9_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5_0 : LevelN true n9_T 5 n9_d5_0 :=
  levelStep_fast (nl := 3) (nx := n9_x4) (hintWords 16 16 [0x1111220032232222,0x1011111a19008]) n9_cfg n9_l4 n9_len4 rfl (by decide +kernel)
def n9_d5 : List (List Nat) := n9_d5_0
theorem n9_l5 : LevelN true n9_T 5 n9_d5 := n9_l5_0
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
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 7 5 3 8 0x1249 0x7fff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d1_0 : List (List Nat) := [[w100,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1_0 : LevelN true n10_T 1 n10_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_d1 : List (List Nat) := n10_d1_0
theorem n10_l1 : LevelN true n10_T 1 n10_d1 := n10_l1_0
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2_0 : List (List Nat) := [[w94,w110,w144],[w33,w110,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 64 [1]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 32 [0xe4]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0x6ac86ac86ac86ac8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n11_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n11_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s2 : SliceProp true n11_R n11_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n11_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s3 : SliceProp true n11_R n11_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n11_B n4_B n4_L (by decide +kernel)
def n11_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n11_s0
  · exact n11_s1
  · exact n11_s2
  · exact n11_s3
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(3,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(3,[(0,1,2)]),(2,[(2,1,2)]),(0,[(0,1,2)]),(1,[(2,0,2)]),(3,[(2,1,2)]),(1,[(0,1,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[0,2]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000]
def n11_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d3_0 : List (List Nat) := [[w89,w103,w134,w184],[w55,w89,w134,w228],[w89,w103,w134],[w110,w125,w144,w184],[w53,w103,w144,w184],[w55,w103,w144,w184],[w34,w103,w144,w184],[w55,w103,w134,w144],[w37,w110,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x66618760]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 9 = n11_d3.length := by decide +kernel
def n11_d4_0 : List (List Nat) := [[w87,w110,w144,w184,w228],[w85,w110,w144,w184,w228],[w89,w103,w144,w184,w228],[w89,w103,w144,w184],[w53,w110,w144,w184,w228],[w93,w110,w144,w184,w228],[w58,w110,w144,w184,w228],[w94,w110,w134,w144,w228],[w55,w110,w144,w184,w228],[w66,w110,w144,w184,w228],[w103,w110,w134,w144,w184],[w14,w110,w134,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 :=
  levelStep_fast (nl := 9) (nx := n11_x3) (hintWords 32 12 [0x3e0e6300053dca3,0x83609034439e0e,0x126305d300c93]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_d4_1 : List (List Nat) := [[w103,w110,w144,w175,w184],[w87,w110,w134,w144,w228],[w55,w110,w134,w144,w228],[w93,w103,w110,w144,w184],[w66,w110,w134,w144,w228],[w103,w110,w134,w144],[w14,w110,w134,w144],[w14,w36,w110,w144],[w34,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_1 : LevelN true n11_T 4 n11_d4_1 :=
  levelStep_fast (nl := 9) (nx := n11_x3) (hintWords 32 12 [0x552af0903b55000,0x81c350f8e142083,0x85684202811821,0x50522625364b049,0x280]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_d4 : List (List Nat) := (n11_d4_0 ++ n11_d4_1)
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := (LevelN_append n11_l4_0 n11_l4_1)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 21 = n11_d4.length := by decide +kernel
def n11_d5_0 : List (List Nat) := [[w89,w110,w144,w184,w228],[w94,w110,w144,w184,w228],[w103,w110,w144,w184,w228],[w103,w110,w144,w184],[w14,w110,w144,w184],[w110,w144,w175,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5_0 : LevelN true n11_T 5 n11_d5_0 :=
  levelStep_fast (nl := 21) (nx := n11_x4) (hintWords 64 10 [0x1633c410e000003,0x11400003000905,0xce0040c39a50c0,0xa451530009c3,0xe3005115000004,0x10000b04113ac3,0xbad005140000180,0x14018519a1c51ea,0x331867711c7c00,0x180000000000011,0x5007d461df600,0x14524524514b2c5,0x819000000000000,0x28a0220132e124b,0x34d12f0f70e815a,0x105104104105]) n11_cfg n11_l4 n11_len4 rfl (by decide +kernel)
def n11_d5 : List (List Nat) := n11_d5_0
theorem n11_l5 : LevelN true n11_T 5 n11_d5 := n11_l5_0
def n11_x5 := toC16 n11_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len5 : 6 = n11_d5.length := by decide +kernel
def n11_d6_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l6_0 : LevelN true n11_T 6 n11_d6_0 :=
  levelStep_fast (nl := 6) (nx := n11_x5) (hintWords 32 12 [0x282300100f00c0e,0x194751e083bd812,0x21493]) n11_cfg n11_l5 n11_len5 rfl (by decide +kernel)
def n11_d6 : List (List Nat) := n11_d6_0
theorem n11_l6 : LevelN true n11_T 6 n11_d6 := n11_l6_0
def n11_x6 := toC16 n11_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len6 : 1 = n11_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 7 :=
  lowSearch n11_B n11_l6 (by decide +kernel)

def n12_T : Nat := 0xbcbcbcbcbcbcbcbc
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,16,32,0x80]
def n12_QM : List Nat := [1,2,64]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 7 5 3 8 0x1249 0x7fff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w72,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1_0 : LevelN true n12_T 1 n12_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_d1 : List (List Nat) := n12_d1_0
theorem n12_l1 : LevelN true n12_T 1 n12_d1 := n12_l1_0
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2_0 : List (List Nat) := [[w89,w144,w184],[w69,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 64 [1]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 2) (nx := n12_x2) (hintWords 4 32 [0xe4]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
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

def n14_T : Nat := 0x8aa08aa08aa08aa0
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n12_B n12_L (by decide +kernel)
def n14_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n14_s0
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [32,0x80,0x200,0x800,0x8000]
def n14_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 1 = n14_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 :=
  lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x2ff02ff02ff02ff0
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n15_B n10_B n10_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[2,3,1],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000]
def n15_QM : List Nat := [1,2,4,8,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0x2cfc2cfc2cfc2cfc
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n16_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n16_B n10_B n10_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,4,[1,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n16_s0
  · exact n16_s1
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000]
def n16_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x2cf02cf02cf02cf0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n17_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s2 : SliceProp true n17_R n17_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n17_B n8_B n8_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n17_s0
  · exact n17_s1
  · exact n17_s2
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(2,0,1)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000]
def n17_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w110,w144,w184,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
def n17_d4_0 : List (List Nat) := [[w110,w134,w144,w184,w228],[w110,w144,w184,w223,w228],[w36,w110,w144,w184,w228],[w56,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 1) (nx := n17_x3) (hintWords 8 21 [0x2282b10c1]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 4 = n17_d4.length := by decide +kernel
def n17_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 :=
  levelStep_fast (nl := 4) (nx := n17_x4) (hintWords 16 16 [0x100000000100,0x2222222222987620]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 1 = n17_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 :=
  lowSearch n17_B n17_l5 (by decide +kernel)

def n18_T : Nat := 0x2cf0fc002cf0fc00
def n18_R : List Nat := [0,1,2,3,4]
def n18_E : List (Nat × Nat × Nat) := [(0,28,29),(1,8,10),(2,8,12),(3,2,10),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n18_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xaaaaaaaa,7,[2,3,1,4],false) :=
  mkSlice (w := 1) n18_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0x44444444,4,[3,2,4],false) :=
  mkSlice (w := 2) n18_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s4 : SliceProp true n18_R n18_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n18_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s5 : SliceProp true n18_R n18_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n18_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s6 : SliceProp true n18_R n18_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,7,[2,3,1,4],false),(0x33333333,5,[2,0,3,4],false),(0x44444444,4,[3,2,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
  · exact n18_s4
  · exact n18_s5
  · exact n18_s6
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(5,[]),(3,[]),(6,[]),(1,[]),(0,[]),(1,[(0,1,2)]),(1,[(2,1,2)]),(1,[(0,0,1)]),(1,[(0,0,3)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[10,11,12,13,14,15,20,21,22,23,26,27,29],[0,1,2,3,4,5,6,7,8,9,16,17,18,19,24,25,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000]
def n18_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x10000000,0x40000000,0x80000000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 11 11 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d7_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l7_0 : LevelN true n18_T 7 n18_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x2263561163063530,0x270301044344356,0x1441a41229303083,0x2424]) n18_cfg (LevelN_nil true n18_T 6) rfl rfl (by decide +kernel)
def n18_d7 : List (List Nat) := n18_d7_0
theorem n18_l7 : LevelN true n18_T 7 n18_d7 := n18_l7_0
def n18_x7 := toC16 n18_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len7 : 1 = n18_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 8 :=
  lowSearch n18_B n18_l7 (by decide +kernel)

def n22_T : Nat := 0x2eee2eee2eee2eee
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n22_B n6_B n6_L (by decide +kernel)
def n22_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n22_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d3_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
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

def n27_T : Nat := 0x8fa08fa08fa08fa
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,16,32,64,0x80,0x800]
def n27_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0x8a808a808a808a8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,32,0x80,0x800]
def n28_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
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

def n29_T : Nat := 0x8a8fcfc08a8fcfc
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,21,29),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,19,21,23,27],[0,1,8,9,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000]
def n29_QM : List Nat := [1,2,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d4_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)

def n30_T : Nat := 0x1e1e1e1e1e1e1e1e
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,16]
def n30_QM : List Nat := [1,32,64,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 15 4 4 16 0x1111 0xffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d1_0 : List (List Nat) := [[w169,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l1_0 : LevelN true n30_T 1 n30_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 0) rfl rfl (by decide +kernel)
def n30_d1 : List (List Nat) := n30_d1_0
theorem n30_l1 : LevelN true n30_T 1 n30_d1 := n30_l1_0
def n30_x1 := toC16 n30_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len1 : 1 = n30_d1.length := by decide +kernel
def n30_d2_0 : List (List Nat) := [[w110,w169,w184],[w169,w184],[w51,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 1) (nx := n30_x1) (hintWords 2 64 [0]) n30_cfg n30_l1 n30_len1 rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 3 = n30_d2.length := by decide +kernel
def n30_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 3) (nx := n30_x2) (hintWords 8 21 [0x5458]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0x7e7e7e7e7e7e7e7e
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,16,32,64]
def n31_QM : List Nat := [1,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 3 6 2 4 0x555 0xfff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d2_0 : List (List Nat) := [[w89,w169,w184],[w110,w144,w191],[w92,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 1) rfl rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 3 = n31_d2.length := by decide +kernel
def n31_d3_0 : List (List Nat) := [[w89,w110,w144,w184],[w110,w144,w169,w184],[w33,w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 3) (nx := n31_x2) (hintWords 16 16 [0xb400]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 3 = n31_d3.length := by decide +kernel
def n31_d4_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 3) (nx := n31_x3) (hintWords 32 12 [0x8a1497088359420]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0x8e8e8e8e8e8e8e8e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,0x80]
def n32_QM : List Nat := [1,16,32,64]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 15 4 4 16 0x1111 0xffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w110,w144,w184]]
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

def n35_T : Nat := 0x2a802a802a802a8
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n30_B n30_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,32,0x80,0x200]
def n35_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 4 4 4095 4 12 4096 0x1001001001 0xffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)

def n36_T : Nat := 0x2aa82aa82aa82aa8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n31_B n31_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,32,0x80,0x200,0x800,0x2000]
def n36_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba98765432100]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)

def n37_T : Nat := 0x88a088a088a088a
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n37_B n32_B n32_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,3,7,11],[0,2,4,5,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,0x80,0x800]
def n37_QM : List Nat := [1,4,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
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

def n40_T : Nat := 0x7f807f807f807f8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n30_B n30_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n40_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x24000]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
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
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 7 5 3 8 0x1249 0x7fff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w144,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1_0 : LevelN true n41_T 1 n41_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_d1 : List (List Nat) := n41_d1_0
theorem n41_l1 : LevelN true n41_T 1 n41_d1 := n41_l1_0
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2_0 : List (List Nat) := [[w144,w169,w184],[w33,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 64 [1]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 2 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 4 32 [0x6c]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0x3eee3eee3eee3eee
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n42_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)

def n44_T : Nat := 0xbfc0bfc0bfc0bfc
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n44_B n12_B n12_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2),(1,1,3)]),(1,[(2,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800]
def n44_QM : List Nat := [1,2,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w110,w144,w188,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w110,w139,w144,w184,w228],[w110,w144,w184,w228,w236],[w15,w110,w144,w184,w228],[w59,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 1) (nx := n44_x3) (hintWords 8 21 [0x22ac402c1]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 4 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 4) (nx := n44_x4) (hintWords 16 16 [0x10010000000010,0x2222987622222200]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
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

def n46_T : Nat := 0xbbbfccc0bbbfccc
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x55555555,5,[2,3,1,4],false) :=
  mkSlice (w := 0) n46_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xaaaaaaaa,5,[1,4,2,3],false) :=
  mkSlice (w := 1) n46_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0x11111111,4,[4,2,3],false) :=
  mkSlice (w := 0) n46_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xf000f,4,[0,1,4],false) :=
  mkSlice (w := 0) n46_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n46_B n44_B n44_L (by decide +kernel)
def n46_Z : List SliceD := [(0x55555555,5,[2,3,1,4],false),(0xaaaaaaaa,5,[1,4,2,3],false),(0x11111111,4,[4,2,3],false),(0xf000f,4,[0,1,4],false),(0xf0f0f0f0,6,[0,1,3,4],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[]),(4,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[2,3,6,7,10,11,12,13,14,15,16,17,19,20,21,23,24,25,27],[0,1,4,5,8,9,18,22,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000]
def n46_QM : List Nat := [1,2,16,32,0x100,0x200,0x40000,0x400000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d6_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6_0 : LevelN true n46_T 6 n46_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2000200000000008,0x24925124db692492,0x92492]) n46_cfg (LevelN_nil true n46_T 5) rfl rfl (by decide +kernel)
def n46_d6 : List (List Nat) := n46_d6_0
theorem n46_l6 : LevelN true n46_T 6 n46_d6 := n46_l6_0
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 1 = n46_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 :=
  lowSearch n46_B n46_l6 (by decide +kernel)

def n47_T : Nat := 0x1ffa1ffa1ffa1ffa
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n47_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n47_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n47_B n41_B n41_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0x3333,5,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def n47_QM : List Nat := [1,4,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1249440000000000,0x6b1924a]) n47_cfg (LevelN_nil true n47_T 4) rfl rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)

def n49_T : Nat := 0xa8eea8eea8eea8ee
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n49_B n32_B n32_L (by decide +kernel)
def n49_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,32,64,0x80,0x800,0x2000,0x8000]
def n49_QM : List Nat := [1,16,0x100,0x200,0x400,0x1000,0x4000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)

def n51_T : Nat := 0xee00ee00ee00ee0
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n51_B n3_B n3_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [32,64,0x80,0x200,0x400,0x800]
def n51_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n53_T : Nat := 0xa8fcfc00a8fcfc00
def n53_R : List Nat := [0,1,2,3,4]
def n53_E : List (Nat × Nat × Nat) := [(0,26,27),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n53_B n14_B n14_L (by decide +kernel)
def n53_Z : List SliceD := [(0x33333333,5,[2,0,3,4],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[10,11,12,13,14,15,18,19,20,21,22,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,16,17,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x20000000,0x80000000]
def n53_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x10000,0x20000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d5_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1]) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)

def n54_T : Nat := 0x2ec02ec02ec02ec
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n54_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n54_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n54_B n8_B n8_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [4,8,32,64,0x80,0x200]
def n54_QM : List Nat := [1,2,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xaa55a9a00000100]) n54_cfg (LevelN_nil true n54_T 4) rfl rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 6 :=
  lowSearch n54_B n54_l5 (by decide +kernel)

def n55_T : Nat := 0x1a1a1a1a1a1a1a1a
def n55_R : List Nat := [0,1,2]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
def n55_Z : List SliceD := []
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by simp [n55_Z]
def n55_C : List (Nat × List (Nat × Nat × Nat)) := []
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,8,16]
def n55_QM : List Nat := [1,4,32,64,0x80]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 0 0 31 3 5 32 0x421 0x7fff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d1_0 : List (List Nat) := [[w110,w124],[w161,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l1_0 : LevelN true n55_T 1 n55_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n55_cfg (LevelN_nil true n55_T 0) rfl rfl (by decide +kernel)
def n55_d1 : List (List Nat) := n55_d1_0
theorem n55_l1 : LevelN true n55_T 1 n55_d1 := n55_l1_0
def n55_x1 := toC16 n55_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len1 : 2 = n55_d1.length := by decide +kernel
def n55_d2_0 : List (List Nat) := [[w110,w169,w184],[w69,w110,w184],[w110,w134,w184],[w56,w110,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l2_0 : LevelN true n55_T 2 n55_d2_0 :=
  levelStep_fast (nl := 2) (nx := n55_x1) (hintWords 2 64 [2]) n55_cfg n55_l1 n55_len1 rfl (by decide +kernel)
def n55_d2 : List (List Nat) := n55_d2_0
theorem n55_l2 : LevelN true n55_T 2 n55_d2 := n55_l2_0
def n55_x2 := toC16 n55_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len2 : 4 = n55_d2.length := by decide +kernel
def n55_d3_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 4) (nx := n55_x2) (hintWords 4 32 [0xe4]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3 : List (List Nat) := n55_d3_0
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := n55_l3_0
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 1 = n55_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 4 :=
  lowSearch n55_B n55_l3 (by decide +kernel)

def n56_T : Nat := 0x1af81af81af81af8
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n56_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n56_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n56_B n55_B n55_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xcccc,3,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(0,[(2,0,1)]),(0,[(1,0,1)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(3,[(1,0,1)]),(1,[(0,1,2)]),(3,[(3,1,2)]),(3,[(0,1,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[3,4,5,6,7,9,11,12],[0,1,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [8,16,32,64,0x80,0x200,0x800,0x1000]
def n56_QM : List Nat := [1,2,4,0x100,0x400,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 12 12 255 8 8 256 0x101010101010101 0xffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w110,w144,w184,w190],[w33,w163,w184,w228],[w33,w166,w184,w228],[w33,w76,w144,w228],[w110,w166,w175,w184],[w110,w144,w175,w211],[w54,w144,w184,w228],[w110,w152,w175,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 8 = n56_d3.length := by decide +kernel
def n56_d4_0 : List (List Nat) := [[w110,w144,w184,w191,w228],[w110,w144,w156,w184,w228],[w110,w144,w158,w184,w228],[w33,w51,w144,w184,w228],[w33,w94,w144,w184,w228],[w94,w110,w163,w184,w228],[w110,w163,w184,w228],[w72,w94,w110,w184,w228],[w93,w110,w144,w184,w228],[w84,w110,w144,w184,w228],[w32,w110,w144,w184,w228],[w110,w144,w184,w195,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 8) (nx := n56_x3) (hintWords 16 16 [0x21211d54dd1223c1]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4_1 : List (List Nat) := [[w33,w103,w144,w184,w228],[w103,w110,w166,w184,w228],[w110,w166,w184,w228],[w70,w103,w110,w184,w228],[w110,w144,w184,w211,w228],[w76,w110,w144,w184,w228],[w103,w110,w144,w175,w184],[w102,w110,w144,w184,w228],[w110,w144,w184,w218,w228],[w92,w110,w144,w184,w228],[w110,w144,w151,w184,w228],[w90,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_1 : LevelN true n56_T 4 n56_d4_1 :=
  levelStep_fast (nl := 8) (nx := n56_x3) (hintWords 32 12 [0x4402171c2133dc3,0x218820f18221]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4_2 : List (List Nat) := [[w110,w144,w184,w193,w228],[w110,w137,w144,w184,w228],[w59,w110,w144,w175,w184],[w34,w110,w144,w184,w228],[w42,w110,w144,w175,w184],[w96,w110,w144,w184,w228],[w42,w110,w152,w184,w228],[w110,w152,w184,w228],[w42,w110,w136,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_2 : LevelN true n56_T 4 n56_d4_2 :=
  levelStep_fast (nl := 8) (nx := n56_x3) (hintWords 32 12 [0xaa73586620c802]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4 : List (List Nat) := (n56_d4_0 ++ (n56_d4_1 ++ n56_d4_2))
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := (LevelN_append n56_l4_0 (LevelN_append n56_l4_1 n56_l4_2))
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 33 = n56_d4.length := by decide +kernel
def n56_d5_0 : List (List Nat) := [[w51,w110,w144,w184,w228],[w94,w110,w144,w184,w228],[w33,w110,w144,w184,w228],[w103,w110,w144,w184,w228],[w110,w144,w184,w223,w228],[w56,w110,w144,w184,w228],[w59,w110,w144,w184,w228],[w110,w144,w175,w184,w228],[w42,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 33) (nx := n56_x4) (hintWords 64 10 [0xc1341301041001,0x423c0040041381,0x4c1481442010042,0x5430d4000082,0x81042010010,0x103c05c30d6,0x6c1681642003018,0x9000756714082,0xde0c9003000600,0x4108100105f141,0x43060042042041,0xc1081041841001,0x281081041042881,0x9419010418c1001,0xc10410810420c1,0x420de0270140e6,0xc30e80c3983042,0xac1a82a40016a03,0xe80e80c3082b01,0xc3]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 9 = n56_d5.length := by decide +kernel
def n56_d6_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 9) (nx := n56_x5) (hintWords 32 12 [0xc0f0380d03002,0xa0c7390c6288a02]) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6 : List (List Nat) := n56_d6_0
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := n56_l6_0
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 1 = n56_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 7 :=
  lowSearch n56_B n56_l6 (by decide +kernel)

def n57_T : Nat := 0x28c028c028c028c
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n57_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n57_B n8_B n8_L (by decide +kernel)
def n57_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n57_s0
  · exact n57_s1
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[[]],[2,3,7,9],[0,1,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [4,8,0x80,0x200]
def n57_QM : List Nat := [1,2,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 10 10 4095 4 12 4096 0x1001001001 0xffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d2_0 : List (List Nat) := [[w15,w52,w184],[w15,w24,w110],[w15,w110,w201],[w15,w99,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l2_0 : LevelN true n57_T 2 n57_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n57_cfg (LevelN_nil true n57_T 1) rfl rfl (by decide +kernel)
def n57_d2 : List (List Nat) := n57_d2_0
theorem n57_l2 : LevelN true n57_T 2 n57_d2 := n57_l2_0
def n57_x2 := toC16 n57_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len2 : 4 = n57_d2.length := by decide +kernel
def n57_d3_0 : List (List Nat) := [[w53,w144,w184,w228],[w110,w144,w219,w228],[w106,w144,w184,w228],[w45,w110,w144,w228],[w15,w59,w110,w184],[w110,w200,w228,w236],[w15,w110,w200,w228],[w110,w144,w199,w228],[w110,w144,w186,w228],[w15,w86,w110,w184],[w33,w36,w89,w228],[w15,w89,w103,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_0 : LevelN true n57_T 3 n57_d3_0 :=
  levelStep_fast (nl := 4) (nx := n57_x2) (hintWords 2 64 [0]) n57_cfg n57_l2 n57_len2 rfl (by decide +kernel)
def n57_d3_1 : List (List Nat) := [[w45,w89,w110,w228],[w15,w50,w110,w184],[w110,w144,w185,w228],[w110,w144,w225,w228],[w14,w15,w51,w184],[w45,w51,w110,w228],[w110,w144,w149,w184],[w16,w110,w144,w184],[w110,w184,w224,w228],[w31,w110,w184,w228],[w14,w33,w144,w238],[w41,w110,w144,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_1 : LevelN true n57_T 3 n57_d3_1 :=
  levelStep_fast (nl := 4) (nx := n57_x2) (hintWords 16 16 [0x96]) n57_cfg n57_l2 n57_len2 rfl (by decide +kernel)
def n57_d3_2 : List (List Nat) := [[w103,w110,w144,w219],[w15,w110,w146,w184],[w110,w139,w144,w187],[w15,w110,w144,w187],[w14,w110,w144,w219],[w106,w184,w223,w228],[w15,w110,w223,w238],[w15,w23,w110,w184],[w22,w144,w184,w228],[w109,w144,w184,w228],[w100,w184,w228,w236],[w15,w100,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_2 : LevelN true n57_T 3 n57_d3_2 :=
  levelStep_fast (nl := 4) (nx := n57_x2) (hintWords 2 64 []) n57_cfg n57_l2 n57_len2 rfl (by decide +kernel)
def n57_d3_3 : List (List Nat) := [[w101,w144,w184,w228],[w108,w144,w184,w228],[w15,w110,w184,w192],[w36,w106,w184,w228],[w15,w36,w42,w110],[w144,w165,w219,w228],[w58,w144,w165,w228],[w15,w53,w184,w228],[w53,w144,w219,w228],[w53,w58,w144,w228],[w53,w184,w228,w236],[w53,w144,w184,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_3 : LevelN true n57_T 3 n57_d3_3 :=
  levelStep_fast (nl := 4) (nx := n57_x2) (hintWords 2 64 []) n57_cfg n57_l2 n57_len2 rfl (by decide +kernel)
def n57_d3_4 : List (List Nat) := [[w42,w53,w144,w184],[w15,w110,w219,w228],[w110,w219,w228,w236],[w106,w139,w144,w184],[w64,w110,w144,w184],[w45,w110,w139,w144],[w64,w110,w184,w228],[w107,w139,w144,w184],[w106,w144,w182,w228],[w45,w106,w144,w228],[w15,w106,w144,w184],[w81,w144,w182,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_4 : LevelN true n57_T 3 n57_d3_4 :=
  levelStep_fast (nl := 4) (nx := n57_x2) (hintWords 2 64 []) n57_cfg n57_l2 n57_len2 rfl (by decide +kernel)
def n57_d3_5 : List (List Nat) := [[w45,w81,w144,w228],[w15,w45,w110,w144],[w15,w64,w110,w184],[w59,w64,w110,w184],[w15,w90,w110,w184],[w15,w110,w184,w193],[w15,w107,w144,w184],[w15,w62,w110,w184],[w110,w144,w201,w228],[w99,w144,w184,w228],[w91,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_5 : LevelN true n57_T 3 n57_d3_5 :=
  levelStep_fast (nl := 4) (nx := n57_x2) (hintWords 16 16 [0xdcdcba]) n57_cfg n57_l2 n57_len2 rfl (by decide +kernel)
def n57_d3 : List (List Nat) := ((n57_d3_0 ++ (n57_d3_1 ++ n57_d3_2)) ++ (n57_d3_3 ++ (n57_d3_4 ++ n57_d3_5)))
theorem n57_l3 : LevelN true n57_T 3 n57_d3 := (LevelN_append (LevelN_append n57_l3_0 (LevelN_append n57_l3_1 n57_l3_2)) (LevelN_append n57_l3_3 (LevelN_append n57_l3_4 n57_l3_5)))
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 71 = n57_d3.length := by decide +kernel
def n57_d4_0 : List (List Nat) := [[w110,w139,w144,w184,w228],[w110,w144,w184,w228,w236],[w15,w110,w144,w184,w228],[w59,w110,w144,w184,w228],[w51,w89,w144,w184,w228],[w89,w110,w144,w200,w228],[w110,w144,w184,w200,w228],[w110,w144,w200,w228],[w30,w110,w144,w184,w228],[w85,w89,w110,w144,w228],[w88,w110,w144,w184,w228],[w110,w144,w184,w228,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 32 12 [0x101ce6840c0ad40,0x303150884141e3]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_1 : List (List Nat) := [[w13,w110,w144,w184,w228],[w86,w110,w144,w184,w228],[w33,w89,w144,w184,w228],[w89,w103,w144,w184,w228],[w89,w110,w184,w223,w228],[w36,w89,w110,w184,w228],[w89,w110,w184,w228,w236],[w15,w89,w110,w184,w228],[w110,w144,w184,w191,w228],[w21,w110,w144,w184,w228],[w50,w110,w144,w184,w228],[w110,w144,w184,w228,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_1 : LevelN true n57_T 4 n57_d4_1 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 32 12 [0x206a56502198032,0xb90559c01603e80]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_2 : List (List Nat) := [[w12,w110,w144,w184,w228],[w110,w144,w158,w184,w228],[w14,w51,w144,w184,w228],[w51,w110,w184,w223,w228],[w36,w51,w110,w184,w228],[w51,w110,w184,w228,w236],[w15,w51,w110,w184,w228],[w110,w144,w150,w184,w228],[w110,w138,w144,w184,w228],[w32,w110,w144,w184,w228],[w110,w144,w184,w228,w229],[w10,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_2 : LevelN true n57_T 4 n57_d4_2 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 32 12 [0x20342507205070c,0x3f78018757d8040,0xe5]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_3 : List (List Nat) := [[w110,w144,w184,w195,w228],[w14,w33,w144,w184,w228],[w33,w36,w110,w144,w228],[w33,w110,w144,w228,w238],[w14,w103,w144,w184,w228],[w110,w144,w166,w184,w228],[w70,w110,w144,w184,w228],[w110,w144,w184,w211,w228],[w103,w110,w139,w144,w184],[w15,w103,w110,w144,w184],[w103,w110,w144,w184,w238],[w42,w103,w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_3 : LevelN true n57_T 4 n57_d4_3 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 64 10 [0x8010407de048,0x2104c140020014,0x70001555e2005]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_4 : List (List Nat) := [[w110,w144,w146,w184,w228],[w110,w140,w144,w184,w228],[w14,w110,w144,w187,w228],[w110,w144,w184,w187,w228],[w110,w144,w187,w228],[w14,w110,w144,w179,w228],[w14,w110,w139,w144,w184],[w14,w15,w110,w144,w184],[w14,w110,w144,w184,w238],[w14,w42,w110,w144,w184],[w102,w110,w144,w184,w228],[w36,w110,w144,w223,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_4 : LevelN true n57_T 4 n57_d4_4 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 64 10 [0x241c596420a023,0x10706001a963026,4]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_5 : List (List Nat) := [[w110,w184,w223,w228,w236],[w15,w110,w184,w223,w228],[w110,w144,w223,w228,w238],[w110,w144,w184,w218,w228],[w110,w144,w184,w228,w239],[w20,w110,w144,w184,w228],[w23,w110,w144,w184,w228],[w36,w115,w144,w184,w228],[w36,w100,w144,w184,w228],[w100,w110,w144,w184,w228],[w100,w144,w184,w228],[w35,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_5 : LevelN true n57_T 4 n57_d4_5 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 64 10 [0x6a00ba04a68067,0xb6c0040a9340acb,0xbb80]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_6 : List (List Nat) := [[w110,w144,w184,w228,w230],[w11,w110,w144,w184,w228],[w110,w144,w184,w192,w228],[w36,w110,w184,w228,w236],[w15,w36,w110,w184,w228],[w36,w42,w110,w144,w228],[w139,w144,w165,w184,w228],[w53,w110,w144,w184,w228],[w53,w139,w144,w184,w228],[w53,w144,w184,w228],[w15,w110,w139,w184,w228],[w110,w139,w144,w219,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_6 : LevelN true n57_T 4 n57_d4_6 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 64 10 [0xb41071b3006f00d,0xd40d332b21cdcb0,0x3bbd40eb9d78df6,0x7bdb3]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_7 : List (List Nat) := [[w110,w144,w184,w219,w228],[w110,w144,w219,w228],[w58,w110,w139,w144,w228],[w59,w110,w139,w144,w184],[w110,w139,w144,w184,w236],[w110,w139,w184,w228,w236],[w110,w139,w144,w184,w238],[w42,w110,w139,w144,w184],[w106,w110,w144,w184,w228],[w106,w144,w184,w228,w236],[w106,w144,w184,w228],[w81,w144,w184,w228,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_7 : LevelN true n57_T 4 n57_d4_7 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 128 9 [0xe00dda0b76f1322,0x182e603c70fdf3d,0x3d629e2438401d01,0x8d14644]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_8 : List (List Nat) := [[w15,w110,w144,w184,w236],[w59,w110,w184,w228,w236],[w110,w144,w182,w228,w236],[w45,w110,w144,w184,w228],[w45,w110,w144,w228,w236],[w45,w110,w144,w228],[w105,w110,w144,w184,w228],[w110,w144,w184,w188,w228],[w15,w59,w110,w144,w184],[w15,w59,w110,w184,w228],[w15,w59,w110,w184],[w15,w110,w144,w184,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_8 : LevelN true n57_T 4 n57_d4_8 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 128 9 [0xd8b087008e3a200,0x3e8efcd968f1a181,0x4c02a65ca2f26440,0x26a8]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_9 : List (List Nat) := [[w15,w42,w110,w144,w184],[w90,w110,w144,w184,w228],[w110,w144,w184,w193,w228],[w107,w110,w144,w184,w228],[w107,w144,w184,w228,w238],[w107,w144,w184,w228],[w82,w144,w184,w228,w238],[w110,w141,w144,w184,w228],[w62,w110,w144,w184,w228],[w42,w110,w144,w228,w238],[w96,w110,w144,w184,w228],[w110,w144,w152,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_9 : LevelN true n57_T 4 n57_d4_9 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 128 9 [0x96027ca0339929,0x7013408b0e16641,0x11a02807]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4_10 : List (List Nat) := [[w110,w136,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_10 : LevelN true n57_T 4 n57_d4_10 :=
  levelStep_fast (nl := 71) (nx := n57_x3) (hintWords 2 64 []) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4 : List (List Nat) := (((n57_d4_0 ++ n57_d4_1) ++ (n57_d4_2 ++ (n57_d4_3 ++ n57_d4_4))) ++ ((n57_d4_5 ++ (n57_d4_6 ++ n57_d4_7)) ++ (n57_d4_8 ++ (n57_d4_9 ++ n57_d4_10))))
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := (LevelN_append (LevelN_append (LevelN_append n57_l4_0 n57_l4_1) (LevelN_append n57_l4_2 (LevelN_append n57_l4_3 n57_l4_4))) (LevelN_append (LevelN_append n57_l4_5 (LevelN_append n57_l4_6 n57_l4_7)) (LevelN_append n57_l4_8 (LevelN_append n57_l4_9 n57_l4_10))))
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 121 = n57_d4.length := by decide +kernel
def n57_d5_0 : List (List Nat) := [[w89,w110,w144,w184,w228],[w51,w110,w144,w184,w228],[w33,w110,w144,w184,w228],[w103,w110,w144,w184,w228],[w14,w110,w144,w184,w228],[w110,w144,w184,w223,w228],[w36,w110,w144,w184,w228],[w110,w139,w144,w184,w228],[w110,w144,w184,w228,w236],[w15,w110,w144,w184,w228],[w59,w110,w144,w184,w228],[w110,w144,w184,w228,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l5_0 : LevelN true n57_T 5 n57_d5_0 :=
  levelStep_fast (nl := 121) (nx := n57_x4) (hintWords 128 9 [0x122240781000000e,0x5cb152804093,0x1c3668019300000e,0x13e78080000071d,0x2000000e46890a0,0x2a13a64a90000,0x2d58ac000547d492,0x200c2e,0x33280190162c00af,0x1900000ab6a05a20,0x376c019000000280,0x17689d1600c9cb8,0x40bf5af9ebc,0x4000000325e01200,0x8810225350e141,0x4602040c5020401f,0x4c972a48191140c7,0x1a13e7000002692,0x2637529d2a206281,0x1ad540818a05801,0xb76ac80b000a57,0x51bf7ae811972036,0x61b98f10dc2040e0,0x2201a33e64e732e4,0x6bd58f1558c03480,0x6eda06501d80758d,0xab9c00002da866f,0x3750745ea034f881,0x75e9cf96ab95a3c1,0x78022f5f70001076,0x74e7cb5e115840cc,0x2d01efd7984e1881,0x4afbd72019003e00,0x1fe07f810207f53,1]) n57_cfg n57_l4 n57_len4 rfl (by decide +kernel)
def n57_d5_1 : List (List Nat) := [[w42,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l5_1 : LevelN true n57_T 5 n57_d5_1 :=
  levelStep_fast (nl := 121) (nx := n57_x4) (hintWords 256 8 [0x824c81518000002b,0x433907070101017f,0x1017f0176655701]) n57_cfg n57_l4 n57_len4 rfl (by decide +kernel)
def n57_d5 : List (List Nat) := (n57_d5_0 ++ n57_d5_1)
theorem n57_l5 : LevelN true n57_T 5 n57_d5 := (LevelN_append n57_l5_0 n57_l5_1)
def n57_x5 := toC16 n57_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len5 : 13 = n57_d5.length := by decide +kernel
def n57_d6_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l6_0 : LevelN true n57_T 6 n57_d6_0 :=
  levelStep_fast (nl := 13) (nx := n57_x5) (hintWords 32 12 [0x380d0300102c0a,0xb06a1a4e510c1e1]) n57_cfg n57_l5 n57_len5 rfl (by decide +kernel)
def n57_d6 : List (List Nat) := n57_d6_0
theorem n57_l6 : LevelN true n57_T 6 n57_d6 := n57_l6_0
def n57_x6 := toC16 n57_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len6 : 1 = n57_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 7 :=
  lowSearch n57_B n57_l6 (by decide +kernel)

def n59_T : Nat := 0xeac8eac8eac8eac8
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n59_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 4 :=
  lowSearch n59_B n59_l3 (by decide +kernel)

def n60_T : Nat := 0x2e002e002e002e
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
def n60_Z : List SliceD := []
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by simp [n60_Z]
def n60_C : List (Nat × List (Nat × Nat × Nat)) := []
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,4,8,32]
def n60_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d3_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3_0 : LevelN true n60_T 3 n60_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_d3 : List (List Nat) := n60_d3_0
theorem n60_l3 : LevelN true n60_T 3 n60_d3 := n60_l3_0
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 1 = n60_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 4 :=
  lowSearch n60_B n60_l3 (by decide +kernel)

def n61_T : Nat := 0x1afa1afa1afa1afa
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n61_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n61_B n6_B n6_L (by decide +kernel)
def n61_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n61_s0
  · exact n61_s1
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n61_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_0 : LevelN true n61_T 4 n61_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n61_cfg (LevelN_nil true n61_T 3) rfl rfl (by decide +kernel)
def n61_d4 : List (List Nat) := n61_d4_0
theorem n61_l4 : LevelN true n61_T 4 n61_d4 := n61_l4_0
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 1 = n61_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 5 :=
  lowSearch n61_B n61_l4 (by decide +kernel)

def n62_T : Nat := 0x28caf8c028caf8c
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n62_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x33333333,5,[3,0,2,4],false) :=
  mkSlice (w := 0) n62_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n62_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xff00ff00,5,[4,2,1,0],true) :=
  mkSlice (w := 8) n62_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n62_B n57_B n57_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[3,0,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff00,5,[4,2,1,0],true),(0xffff0000,7,[0,1,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[(2,0,1)]),(4,[(2,0,2)]),(4,[(0,0,3)]),(4,[]),(4,[(1,1,2)]),(4,[(3,1,3)]),(4,[(3,2,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[2,3,7,8,9,10,11,13,15,18,19,23,25],[0,1,4,5,6,12,14,16,17,20,21,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [4,8,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x40000,0x80000,0x800000,0x2000000]
def n62_QM : List Nat := [1,2,16,32,64,0x1000,0x4000,0x10000,0x20000,0x100000,0x200000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 11 11 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d7_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l7_0 : LevelN true n62_T 7 n62_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x707030605010402,0xa131727292321281,0x3773777171]) n62_cfg (LevelN_nil true n62_T 6) rfl rfl (by decide +kernel)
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

def n63_T : Nat := 0x2eeec0002eeec0
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n63_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n63_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xffff,4,[1,3,0,2],false) :=
  mkSlice (w := 0) n63_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n63_B n60_B n60_L (by decide +kernel)
def n63_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xffff,4,[1,3,0,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(2,[]),(3,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[6,7,9,10,11,13,14,15,17,18,19,21],[0,1,2,3,4,5,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n63_QM : List Nat := [1,2,4,8,16,32,0x100,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 9 9 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d6_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3200000000000100,0x2332876544444423,0x23322332444444]) n63_cfg (LevelN_nil true n63_T 5) rfl rfl (by decide +kernel)
def n63_d6 : List (List Nat) := n63_d6_0
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := n63_l6_0
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 1 = n63_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 7 :=
  lowSearch n63_B n63_l6 (by decide +kernel)

def n64_T : Nat := 0x1af8fac81af8fac8
def n64_R : List Nat := [0,1,2,3,4]
def n64_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0x55555555,6,[2,1,3,4],false) :=
  mkSlice (w := 0) n64_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0xaaaaaaaa,5,[1,3,2,4],false) :=
  mkSlice (w := 1) n64_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s2 : SliceProp true n64_R n64_T (0x33333333,7,[2,3,0,4],false) :=
  mkSlice (w := 0) n64_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s3 : SliceProp true n64_R n64_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n64_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s4 : SliceProp true n64_R n64_T (0xf0f0f0f0,6,[1,0,3,4],false) :=
  mkSlice (w := 4) n64_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s5 : SliceProp true n64_R n64_T (0xff00ff,4,[1,2,4,0],false) :=
  mkSlice (w := 0) n64_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s6 : SliceProp true n64_R n64_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n64_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s7 : SliceProp true n64_R n64_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n64_B n56_B n56_L (by decide +kernel)
def n64_Z : List SliceD := [(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,5,[1,3,2,4],false),(0x33333333,7,[2,3,0,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0xff00ff,4,[1,2,4,0],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n64_s0
  · exact n64_s1
  · exact n64_s2
  · exact n64_s3
  · exact n64_s4
  · exact n64_s5
  · exact n64_s6
  · exact n64_s7
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,2,3)]),(1,[(2,2,3)]),(1,[]),(3,[]),(5,[]),(4,[]),(6,[]),(0,[]),(7,[]),(2,[]),(2,[(2,0,2)]),(4,[(0,1,2)]),(1,[(1,0,1)]),(4,[(0,1,2),(1,0,4)]),(7,[(3,0,2),(2,3,4)]),(7,[(3,0,2)]),(0,[(0,0,3)]),(2,[(2,0,2),(0,0,3)]),(2,[(1,1,2)]),(4,[(1,1,2)]),(7,[(1,0,3)]),(7,[(1,0,3),(0,2,4)]),(6,[(0,2,3)]),(2,[(0,0,3)]),(2,[(0,0,3),(1,1,2)]),(7,[(3,0,2),(3,3,4)]),(2,[(2,1,2)]),(4,[(3,1,2)]),(7,[(3,0,3),(2,2,4)]),(7,[(3,0,3)]),(2,[(0,0,3),(2,1,2)]),(1,[(0,2,3),(1,0,4)]),(7,[(3,0,2),(0,3,4)]),(0,[(0,0,2)]),(2,[(0,0,1)]),(4,[(2,1,2)]),(7,[(0,2,3)]),(7,[(2,2,3),(1,0,4)]),(2,[(2,0,1)]),(7,[(2,2,3)]),(0,[(2,0,2)]),(4,[(1,1,3)]),(2,[(0,0,3),(1,2,4)]),(7,[(1,0,2)]),(4,[(2,1,3)]),(2,[(0,0,3),(3,2,4)]),(4,[(0,1,3)]),(4,[(3,1,3)]),(7,[(0,0,2)]),(1,[(1,0,1),(0,2,3)]),(4,[(0,2,3)]),(2,[(0,0,3),(0,1,4)]),(7,[(2,2,3),(3,2,3)]),(7,[(3,2,3),(2,2,3)]),(4,[(2,2,3)]),(7,[(1,2,3),(2,2,3)]),(4,[(0,2,3),(1,2,3)]),(6,[(2,2,3)]),(4,[(1,2,3)]),(2,[(0,0,3),(1,1,4)]),(7,[(1,2,3)]),(2,[(0,0,3),(3,1,4)]),(4,[(3,2,3),(1,0,4)]),(7,[(2,2,3),(1,1,4)]),(4,[(3,2,3)]),(7,[(3,2,3),(0,2,3)]),(4,[(2,2,3),(2,0,4)]),(2,[(0,0,3),(2,1,4)]),(4,[(2,2,3),(1,0,4)]),(7,[(3,2,3),(1,1,4)]),(7,[(3,2,3)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[[]],[3,6,7,9,11,12,13,14,15,19,20,21,22,23,25,27,28],[0,1,2,4,5,8,10,16,17,18,24,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [8,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000]
def n64_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x10000,0x20000,0x40000,0x1000000,0x4000000,0x20000000,0x40000000,0x80000000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 71 71 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d3_0 : List (List Nat) := [[w113,w144,w174,w237],[w19,w110,w153,w183],[w110,w155,w174,w184],[w110,w153,w176,w183],[w153,w162,w183,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 2) rfl rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 5 = n64_d3.length := by decide +kernel
def n64_d4_0 : List (List Nat) := [[w75,w110,w144,w174,w237],[w75,w110,w147,w183,w228],[w75,w110,w153,w183,w228],[w110,w164,w183,w184,w228],[w110,w172,w183,w184,w228],[w113,w144,w174,w183,w228],[w19,w110,w144,w174,w237],[w110,w153,w174,w183,w184],[w47,w110,w144,w183,w184],[w61,w110,w144,w174,w184],[w47,w110,w144,w174,w184],[w17,w110,w153,w183,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 5) (nx := n64_x3) (hintWords 128 9 [0x12a4c88f1d89f]) n64_cfg n64_l3 n64_len3 rfl (by decide +kernel)
def n64_d4_1 : List (List Nat) := [[w110,w135,w153,w183,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_1 : LevelN true n64_T 4 n64_d4_1 :=
  levelStep_fast (nl := 5) (nx := n64_x3) (hintWords 128 9 [75]) n64_cfg n64_l3 n64_len3 rfl (by decide +kernel)
def n64_d4 : List (List Nat) := (n64_d4_0 ++ n64_d4_1)
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := (LevelN_append n64_l4_0 n64_l4_1)
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 13 = n64_d4.length := by decide +kernel
def n64_d5_0 : List (List Nat) := [[w110,w171,w184,w228,w242],[w75,w110,w144,w174,w183,w228],[w75,w110,w144,w183,w228,w237],[w17,w75,w110,w144,w183,w228],[w43,w75,w110,w144,w183,w228],[w110,w144,w180,w183,w184,w228],[w44,w110,w144,w183,w184,w228],[w110,w144,w183,w184,w197,w228],[w97,w110,w144,w183,w184,w228],[w110,w144,w183,w184,w202,w228],[w110,w118,w144,w183,w184,w228],[w19,w110,w144,w174,w183,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l5_0 : LevelN true n64_T 5 n64_d5_0 :=
  levelStep_fast (nl := 13) (nx := n64_x4) (hintWords 128 9 [0x101a346841a30183,0x1000008478e40000,0x202f2801923248c8,0x340130bcb009c280,77]) n64_cfg n64_l4 n64_len4 rfl (by decide +kernel)
def n64_d5_1 : List (List Nat) := [[w43,w110,w144,w174,w183,w184],[w110,w144,w174,w183,w184,w237],[w110,w144,w174,w184,w237],[w111,w144,w183,w184,w228],[w110,w147,w183,w184,w228],[w17,w43,w110,w144,w183,w184],[w43,w110,w153,w183,w184,w228],[w110,w153,w183,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l5_1 : LevelN true n64_T 5 n64_d5_1 :=
  levelStep_fast (nl := 13) (nx := n64_x4) (hintWords 128 9 [0x168ee27b76a5804e,0x14a00016a2e66d0,0x52833cb1672fe43e,0x4e89162539312742,0x112252]) n64_cfg n64_l4 n64_len4 rfl (by decide +kernel)
def n64_d5 : List (List Nat) := (n64_d5_0 ++ n64_d5_1)
theorem n64_l5 : LevelN true n64_T 5 n64_d5 := (LevelN_append n64_l5_0 n64_l5_1)
def n64_x5 := toC16 n64_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len5 : 20 = n64_d5.length := by decide +kernel
def n64_d6_0 : List (List Nat) := [[w110,w117,w144,w184,w228,w242],[w75,w110,w144,w183,w228],[w110,w144,w181,w184,w228,w242],[w110,w144,w183,w184,w228,w235],[w98,w110,w144,w184,w228,w242],[w80,w110,w144,w183,w184,w228],[w110,w144,w175,w184,w209,w228,w242],[w112,w144,w184,w228,w242],[w110,w144,w183,w184,w213,w228],[w74,w110,w144,w183,w184,w228],[w110,w144,w174,w183,w184,w228],[w110,w144,w183,w184,w228,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6_0 : LevelN true n64_T 6 n64_d6_0 :=
  levelStep_fast (nl := 20) (nx := n64_x5) (hintWords 128 9 [0x408085820808104,0x60824484071c184,0x41c104040810584,0x2c58b,0x2000000,0,0x1122000000000800,0x4a93208912244891,0x20408104040814b,0x60c101020624189,0x1326183151020a84,0x1700000002c00000,0x4d00026012860000,0x204080160a00013,0x4120c189046c102,0x1c1020e040c18204,0x1b0810102046c102,0x4e005c01e000001b,0x101600d800a02780,0x6c0000040000,0x2308102013a58000,0x204081020408304,0x204081020408102,0x60c18d9b366c102,0x60c183254a95286,0x60c18d9b366cd9b,0x52000100040006,0x2e008000000000,0xa402c02ad500,0x2c028050000000,0x5c00b805a00000,0x28802c0182f,0x10023c02f0000010,0x332eccbc86400800,0x276548b1666cd9b3,0x532d54b546491b53,0x162c5c01600424ba,0x362c5aa96a8e5e3b,0x162c14b167459d16]) n64_cfg n64_l5 n64_len5 rfl (by decide +kernel)
def n64_d6_1 : List (List Nat) := [[w17,w110,w144,w183,w184,w228],[w43,w110,w144,w183,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6_1 : LevelN true n64_T 6 n64_d6_1 :=
  levelStep_fast (nl := 20) (nx := n64_x5) (hintWords 128 9 [0x162040b00ac00b16,0x322c5cb962d5de96,0x3d2d2a0162c92016,0x40b582c59ca7,0x172f0e1da8764b90,0x36654db052cd8b16,0x16b05a9b68d0e1cb,0x1b36]) n64_cfg n64_l5 n64_len5 rfl (by decide +kernel)
def n64_d6 : List (List Nat) := (n64_d6_0 ++ n64_d6_1)
theorem n64_l6 : LevelN true n64_T 6 n64_d6 := (LevelN_append n64_l6_0 n64_l6_1)
def n64_x6 := toC16 n64_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len6 : 14 = n64_d6.length := by decide +kernel
def n64_d7_0 : List (List Nat) := [[w75,w110,w144,w184,w228,w242],[w110,w144,w184,w228,w235,w242],[w80,w110,w144,w184,w228,w242],[w110,w144,w175,w184,w228,w242],[w18,w110,w144,w184,w228,w242],[w110,w144,w183,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l7_0 : LevelN true n64_T 7 n64_d7_0 :=
  levelStep_fast (nl := 14) (nx := n64_x6) (hintWords 128 9 [0x204281020408102,0x604081050408482,0x210081028e08102,0x20408102043c102,0x204081050408102,0xa0a142850408102,0x50a3c78f1e2850a,0x50a1640f0a14285,0x2040878f1e3c285,0x20c081020408102,0x204081020408102,0x60c18312264c902,0x1424081020408482,0x4904183060c50a14,0x1394502820408102,0x60c18106044ca14,0x204201020450106,0x208681020808102,0x204102820410482,0x410081040e0824b,0x204081070474102,0x2041011b0408102,0x1a04081020c08102,0x1d3a103060868d9b,0x1b98742060c10e9d,0x224218206086ce9d,0x40e8414d0e11121,0x60c842050a14282,0x2212112214884221,0x50a142a20825122,0x2448911040c88304,0x2408142840c18324,0x60a192241010424,0x50a142850a10306,0x60c183060818205,0x60e1c306041a702,0x60c243060c98306,0x610183060c18305,0x50a99426509c306,0x280c183065018285,0x60c142850a9d427,0x64e9d3a74c18306,0x50a143050c18306,0x1720183060c14285,0x50a168109e40b90,0x172f3084a2120285,0x172e5c2850a14b97,0x5a94e9510a20297,0x14285]) n64_cfg n64_l6 n64_len6 rfl (by decide +kernel)
def n64_d7 : List (List Nat) := n64_d7_0
theorem n64_l7 : LevelN true n64_T 7 n64_d7 := n64_l7_0
def n64_x7 := toC16 n64_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len7 : 6 = n64_d7.length := by decide +kernel
def n64_d8_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l8_0 : LevelN true n64_T 8 n64_d8_0 :=
  levelStep_fast (nl := 6) (nx := n64_x7) (hintWords 128 9 [0x78e14287121c487,0x512203880f243c8,0x810204891224485,0x80b304059616508,0x4081020288]) n64_cfg n64_l7 n64_len7 rfl (by decide +kernel)
def n64_d8 : List (List Nat) := n64_d8_0
theorem n64_l8 : LevelN true n64_T 8 n64_d8 := n64_l8_0
def n64_x8 := toC16 n64_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len8 : 1 = n64_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 9 :=
  lowSearch n64_B n64_l8 (by decide +kernel)

def n66_T : Nat := 0xacacacacacacacac
def n66_R : List Nat := [0,1,2]
def n66_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
def n66_Z : List SliceD := []
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by simp [n66_Z]
def n66_C : List (Nat × List (Nat × Nat × Nat)) := []
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [4,8,32,0x80]
def n66_QM : List Nat := [1,2,16,64]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 0 0 15 4 4 16 0x1111 0xffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d2_0 : List (List Nat) := [[w110,w144,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l2_0 : LevelN true n66_T 2 n66_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n66_cfg (LevelN_nil true n66_T 1) rfl rfl (by decide +kernel)
def n66_d2 : List (List Nat) := n66_d2_0
theorem n66_l2 : LevelN true n66_T 2 n66_d2 := n66_l2_0
def n66_x2 := toC16 n66_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len2 : 1 = n66_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 3 :=
  lowSearch n66_B n66_l2 (by decide +kernel)

def n67_T : Nat := 0xacf0acf0acf0acf0
def n67_R : List Nat := [0,1,2,3]
def n67_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n67_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s1 : SliceProp true n67_R n67_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n67_B n66_B n66_L (by decide +kernel)
def n67_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n67_s0
  · exact n67_s1
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n67_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l4_0 : LevelN true n67_T 4 n67_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xafa4]) n67_cfg (LevelN_nil true n67_T 3) rfl rfl (by decide +kernel)
def n67_d4 : List (List Nat) := n67_d4_0
theorem n67_l4 : LevelN true n67_T 4 n67_d4 := n67_l4_0
def n67_x4 := toC16 n67_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len4 : 1 = n67_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 5 :=
  lowSearch n67_B n67_l4 (by decide +kernel)

def n71_T : Nat := 0x2cec2cec2cec2cec
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n71_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n71_B n6_B n6_L (by decide +kernel)
def n71_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n71_s0
  · exact n71_s1
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n71_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n71_cfg (LevelN_nil true n71_T 3) rfl rfl (by decide +kernel)
def n71_d4 : List (List Nat) := n71_d4_0
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := n71_l4_0
def n71_x4 := toC16 n71_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len4 : 1 = n71_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 5 :=
  lowSearch n71_B n71_l4 (by decide +kernel)

def n72_T : Nat := 0xaca0aca0aca0aca
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n72_B n6_B n6_L (by decide +kernel)
def n72_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n72_s0
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n72_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d3_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_0 : LevelN true n72_T 3 n72_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n72_cfg (LevelN_nil true n72_T 2) rfl rfl (by decide +kernel)
def n72_d3 : List (List Nat) := n72_d3_0
theorem n72_l3 : LevelN true n72_T 3 n72_d3 := n72_l3_0
def n72_x3 := toC16 n72_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len3 : 1 = n72_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 4 :=
  lowSearch n72_B n72_l3 (by decide +kernel)

def n73_T : Nat := 0xacaf0f00acaf0f0
def n73_R : List Nat := [0,1,2,3,4]
def n73_E : List (Nat × Nat × Nat) := [(0,16,17),(1,20,22),(2,0,4),(3,22,30),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0xcccccccc,5,[0,2,4,3],false) :=
  mkSlice (w := 2) n73_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n73_B n72_B n72_L (by decide +kernel)
def n73_Z : List SliceD := [(0xcccccccc,5,[0,2,4,3],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n73_s0
  · exact n73_s1
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[]),(0,[]),(0,[(0,1,3)]),(0,[(2,1,3)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[],[4,5,6,7,12,13,14,15,17,19,22,23,25,27],[0,1,2,3,8,9,10,11,16,18,20,21,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000]
def n73_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x800,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d5_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x25624db6db488]) n73_cfg (LevelN_nil true n73_T 4) rfl rfl (by decide +kernel)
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

def n74_T : Nat := 0x2ee02ee02ee02ee0
def n74_R : List Nat := [0,1,2,3]
def n74_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n74_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n74_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n74_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n74_B n6_B n6_L (by decide +kernel)
def n74_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000]
def n74_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d3_0 : List (List Nat) := [[w110,w137,w144,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_0 : LevelN true n74_T 3 n74_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n74_cfg (LevelN_nil true n74_T 2) rfl rfl (by decide +kernel)
def n74_d3 : List (List Nat) := n74_d3_0
theorem n74_l3 : LevelN true n74_T 3 n74_d3 := n74_l3_0
def n74_x3 := toC16 n74_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len3 : 1 = n74_d3.length := by decide +kernel
def n74_d4_0 : List (List Nat) := [[w110,w134,w144,w184,w228],[w56,w110,w144,w184,w228],[w110,w144,w175,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_0 : LevelN true n74_T 4 n74_d4_0 :=
  levelStep_fast (nl := 1) (nx := n74_x3) (hintWords 16 16 [0x2683410]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4 : List (List Nat) := n74_d4_0
theorem n74_l4 : LevelN true n74_T 4 n74_d4 := n74_l4_0
def n74_x4 := toC16 n74_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len4 : 3 = n74_d4.length := by decide +kernel
def n74_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_0 : LevelN true n74_T 5 n74_d5_0 :=
  levelStep_fast (nl := 3) (nx := n74_x4) (hintWords 16 16 [0x2703300220010000,0x2329b33a82]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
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

def n75_T : Nat := 0x8fafa0008fafa00
def n75_R : List Nat := [0,1,2,3,4]
def n75_E : List (Nat × Nat × Nat) := [(0,8,9),(1,25,27),(2,8,12),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n75_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s1 : SliceProp true n75_R n75_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n75_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s2 : SliceProp true n75_R n75_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n75_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s3 : SliceProp true n75_R n75_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n75_B n27_B n27_L (by decide +kernel)
def n75_Z : List SliceD := [(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n75_s0
  · exact n75_s1
  · exact n75_s2
  · exact n75_s3
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,2)]),(2,[]),(0,[(3,0,2)]),(0,[(0,0,3)]),(3,[]),(0,[(3,0,3)]),(0,[(0,2,3)])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[],[9,11,12,13,14,15,17,19,20,21,22,23,27],[0,1,2,3,4,5,6,7,8,10,16,18,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def n75_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x400,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 9 9 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d6_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l6_0 : LevelN true n75_T 6 n75_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4332000000111111,0x1133110000007665,0x3800000000116611,54]) n75_cfg (LevelN_nil true n75_T 5) rfl rfl (by decide +kernel)
def n75_d6 : List (List Nat) := n75_d6_0
theorem n75_l6 : LevelN true n75_T 6 n75_d6 := n75_l6_0
def n75_x6 := toC16 n75_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len6 : 1 = n75_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 7 :=
  lowSearch n75_B n75_l6 (by decide +kernel)

def n76_T : Nat := 0x8a008a008a008a0
def n76_R : List Nat := [0,1,2,3]
def n76_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n76_B n8_B n8_L (by decide +kernel)
def n76_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n76_s0
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [32,0x80,0x800]
def n76_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_0 : LevelN true n76_T 4 n76_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n76_cfg (LevelN_nil true n76_T 3) rfl rfl (by decide +kernel)
def n76_d4 : List (List Nat) := n76_d4_0
theorem n76_l4 : LevelN true n76_T 4 n76_d4 := n76_l4_0
def n76_x4 := toC16 n76_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len4 : 1 = n76_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 5 :=
  lowSearch n76_B n76_l4 (by decide +kernel)

def n77_T : Nat := 0x2ac02ac02ac02ac0
def n77_R : List Nat := [0,1,2,3]
def n77_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s0 : SliceProp true n77_R n77_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n77_B n8_B n8_L (by decide +kernel)
def n77_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n77_s0
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n77_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4_0 : LevelN true n77_T 4 n77_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n77_cfg (LevelN_nil true n77_T 3) rfl rfl (by decide +kernel)
def n77_d4 : List (List Nat) := n77_d4_0
theorem n77_l4 : LevelN true n77_T 4 n77_d4 := n77_l4_0
def n77_x4 := toC16 n77_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len4 : 1 = n77_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 5 :=
  lowSearch n77_B n77_l4 (by decide +kernel)

def n79_T : Nat := 0x8f008f008f008f0
def n79_R : List Nat := [0,1,2,3]
def n79_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n79_B n8_B n8_L (by decide +kernel)
def n79_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n79_s0
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [16,32,64,0x80,0x800]
def n79_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n79_cfg (LevelN_nil true n79_T 3) rfl rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len4 : 1 = n79_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 5 :=
  lowSearch n79_B n79_l4 (by decide +kernel)

def n80_T : Nat := 0x8a8f00008a8f000
def n80_R : List Nat := [0,1,2,3,4]
def n80_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n80_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s1 : SliceProp true n80_R n80_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n80_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s2 : SliceProp true n80_R n80_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n80_B n77_B n77_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s3 : SliceProp true n80_R n80_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n80_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s4 : SliceProp true n80_R n80_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n80_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s5 : SliceProp true n80_R n80_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n80_B n28_B n28_L (by decide +kernel)
def n80_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,5,[2,0,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x30303030,4,[0,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n80_s0
  · exact n80_s1
  · exact n80_s2
  · exact n80_s3
  · exact n80_s4
  · exact n80_s5
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(2,[]),(3,[]),(4,[]),(0,[])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[],[12,13,14,15,19,21,23,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000]
def n80_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 6 6 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d6_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_0 : LevelN true n80_T 6 n80_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb49b6491b6c2000,0x4923881200000010,0x84c64b]) n80_cfg (LevelN_nil true n80_T 5) rfl rfl (by decide +kernel)
def n80_d6 : List (List Nat) := n80_d6_0
theorem n80_l6 : LevelN true n80_T 6 n80_d6 := n80_l6_0
def n80_x6 := toC16 n80_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len6 : 1 = n80_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 7 :=
  lowSearch n80_B n80_l6 (by decide +kernel)

def n93_T : Nat := 0x7a807a807a807a8
def n93_R : List Nat := [0,1,2,3]
def n93_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_B : baseOK n93_T n93_R n93_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s0 : SliceProp true n93_R n93_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n93_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s1 : SliceProp true n93_R n93_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n93_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s2 : SliceProp true n93_R n93_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n93_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s3 : SliceProp true n93_R n93_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n93_B n4_B n4_L (by decide +kernel)
def n93_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n93_Z_ok : ∀ s ∈ n93_Z, SliceProp true n93_R n93_T s := by
  simp only [n93_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n93_s0
  · exact n93_s1
  · exact n93_s2
  · exact n93_s3
def n93_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n93_t : Tabs := (n93_C.map (mkCut true n93_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_tp : TabsP true n93_R n93_T n93_t :=
  mkTabsP (cutsGood n93_Z_ok (by decide +kernel)) (by decide +kernel)
def n93_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n93_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n93_C16 := toC16 n93_t.cuts
def n93_K16 := toC16 (n93_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_cfg : DagCfg true n93_R n93_T n93_E n93_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n93_PM n93_QM n93_C16 n93_K16 := mkDagCfg n93_B n93_tp (by decide +kernel)
def n93_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_0 : LevelN true n93_T 5 n93_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff002005555004]) n93_cfg (LevelN_nil true n93_T 4) rfl rfl (by decide +kernel)
def n93_d5 : List (List Nat) := n93_d5_0
theorem n93_l5 : LevelN true n93_T 5 n93_d5 := n93_l5_0
def n93_x5 := toC16 n93_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len5 : 1 = n93_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_L : LowN true n93_R n93_T 6 :=
  lowSearch n93_B n93_l5 (by decide +kernel)

def n94_T : Nat := 0x3cec3cec3cec3cec
def n94_R : List Nat := [0,1,2,3]
def n94_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s0 : SliceProp true n94_R n94_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n94_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s1 : SliceProp true n94_R n94_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n94_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s2 : SliceProp true n94_R n94_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n94_B n41_B n41_L (by decide +kernel)
def n94_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n94_s0
  · exact n94_s1
  · exact n94_s2
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t :=
  mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n94_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_d3_0 : List (List Nat) := [[w110,w144,w178,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l3_0 : LevelN true n94_T 3 n94_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n94_cfg (LevelN_nil true n94_T 2) rfl rfl (by decide +kernel)
def n94_d3 : List (List Nat) := n94_d3_0
theorem n94_l3 : LevelN true n94_T 3 n94_d3 := n94_l3_0
def n94_x3 := toC16 n94_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len3 : 1 = n94_d3.length := by decide +kernel
def n94_d4_0 : List (List Nat) := [[w110,w139,w144,w184,w228],[w110,w144,w184,w228,w236],[w15,w110,w144,w184,w228],[w59,w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_0 : LevelN true n94_T 4 n94_d4_0 :=
  levelStep_fast (nl := 1) (nx := n94_x3) (hintWords 8 21 [0x22e4410c8]) n94_cfg n94_l3 n94_len3 rfl (by decide +kernel)
def n94_d4 : List (List Nat) := n94_d4_0
theorem n94_l4 : LevelN true n94_T 4 n94_d4 := n94_l4_0
def n94_x4 := toC16 n94_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len4 : 4 = n94_d4.length := by decide +kernel
def n94_d5_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_0 : LevelN true n94_T 5 n94_d5_0 :=
  levelStep_fast (nl := 4) (nx := n94_x4) (hintWords 16 16 [0x20010000,0x2222229876222201]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5 : List (List Nat) := n94_d5_0
theorem n94_l5 : LevelN true n94_T 5 n94_d5 := n94_l5_0
def n94_x5 := toC16 n94_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len5 : 1 = n94_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 6 :=
  lowSearch n94_B n94_l5 (by decide +kernel)

def n95_T : Nat := 0x2acc2acc2acc2acc
def n95_R : List Nat := [0,1,2,3]
def n95_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_B : baseOK n95_T n95_R n95_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s0 : SliceProp true n95_R n95_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n95_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s1 : SliceProp true n95_R n95_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n95_B n66_B n66_L (by decide +kernel)
def n95_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n95_Z_ok : ∀ s ∈ n95_Z, SliceProp true n95_R n95_T s := by
  simp only [n95_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n95_s0
  · exact n95_s1
def n95_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n95_t : Tabs := (n95_C.map (mkCut true n95_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_tp : TabsP true n95_R n95_T n95_t :=
  mkTabsP (cutsGood n95_Z_ok (by decide +kernel)) (by decide +kernel)
def n95_PM : List Nat := [4,8,64,0x80,0x200,0x800,0x2000]
def n95_QM : List Nat := [1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n95_C16 := toC16 n95_t.cuts
def n95_K16 := toC16 (n95_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_cfg : DagCfg true n95_R n95_T n95_E n95_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n95_PM n95_QM n95_C16 n95_K16 := mkDagCfg n95_B n95_tp (by decide +kernel)
def n95_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l4_0 : LevelN true n95_T 4 n95_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xc854]) n95_cfg (LevelN_nil true n95_T 3) rfl rfl (by decide +kernel)
def n95_d4 : List (List Nat) := n95_d4_0
theorem n95_l4 : LevelN true n95_T 4 n95_d4 := n95_l4_0
def n95_x4 := toC16 n95_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len4 : 1 = n95_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_L : LowN true n95_R n95_T 5 :=
  lowSearch n95_B n95_l4 (by decide +kernel)

def n96_T : Nat := 0xbf00bf00bf00bf0
def n96_R : List Nat := [0,1,2,3]
def n96_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_B : baseOK n96_T n96_R n96_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s0 : SliceProp true n96_R n96_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n96_B n55_B n55_L (by decide +kernel)
def n96_Z : List SliceD := [(0x5555,4,[2,1,3],false)]
theorem n96_Z_ok : ∀ s ∈ n96_Z, SliceProp true n96_R n96_T s := by
  simp only [n96_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n96_s0
def n96_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n96_t : Tabs := (n96_C.map (mkCut true n96_Z),[],[],[4,5,6,7,8,9,11],[0,1,2,3,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_tp : TabsP true n96_R n96_T n96_t :=
  mkTabsP (cutsGood n96_Z_ok (by decide +kernel)) (by decide +kernel)
def n96_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800]
def n96_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000,0x8000]
def n96_C16 := toC16 n96_t.cuts
def n96_K16 := toC16 (n96_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_cfg : DagCfg true n96_R n96_T n96_E n96_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n96_PM n96_QM n96_C16 n96_K16 := mkDagCfg n96_B n96_tp (by decide +kernel)
def n96_d4_0 : List (List Nat) := [[w110,w144,w184,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_0 : LevelN true n96_T 4 n96_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n96_cfg (LevelN_nil true n96_T 3) rfl rfl (by decide +kernel)
def n96_d4 : List (List Nat) := n96_d4_0
theorem n96_l4 : LevelN true n96_T 4 n96_d4 := n96_l4_0
def n96_x4 := toC16 n96_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len4 : 1 = n96_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_L : LowN true n96_R n96_T 5 :=
  lowSearch n96_B n96_l4 (by decide +kernel)

def n97_T : Nat := 0xbbbf0c00bbbf0c0
def n97_R : List Nat := [0,1,2,3,4]
def n97_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_B : baseOK n97_T n97_R n97_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s0 : SliceProp true n97_R n97_T (0x55555555,6,[2,3,1,4],false) :=
  mkSlice (w := 0) n97_B n93_B n93_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s1 : SliceProp true n97_R n97_T (0xaaaaaaaa,6,[1,4,2,3],false) :=
  mkSlice (w := 1) n97_B n94_B n94_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s2 : SliceProp true n97_R n97_T (0x11111111,4,[4,2,3],false) :=
  mkSlice (w := 0) n97_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s3 : SliceProp true n97_R n97_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n97_B n95_B n95_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s4 : SliceProp true n97_R n97_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n97_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s5 : SliceProp true n97_R n97_T (0xff00ff,5,[0,2,4,1],false) :=
  mkSlice (w := 0) n97_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s6 : SliceProp true n97_R n97_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n97_B n96_B n96_L (by decide +kernel)
def n97_Z : List SliceD := [(0x55555555,6,[2,3,1,4],false),(0xaaaaaaaa,6,[1,4,2,3],false),(0x11111111,4,[4,2,3],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,5,[0,2,4,1],false),(0xff00ff00,5,[0,1,2,4],false)]
theorem n97_Z_ok : ∀ s ∈ n97_Z, SliceProp true n97_R n97_T s := by
  simp only [n97_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n97_s0
  · exact n97_s1
  · exact n97_s2
  · exact n97_s3
  · exact n97_s4
  · exact n97_s5
  · exact n97_s6
def n97_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(5,[]),(6,[]),(1,[]),(2,[]),(4,[])]
def n97_t : Tabs := (n97_C.map (mkCut true n97_Z),[],[],[6,7,12,13,14,15,16,17,19,20,21,23,24,25,27],[0,1,2,3,4,5,8,9,10,11,18,22,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_tp : TabsP true n97_R n97_T n97_t :=
  mkTabsP (cutsGood n97_Z_ok (by decide +kernel)) (by decide +kernel)
def n97_PM : List Nat := [64,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000]
def n97_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x40000,0x400000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n97_C16 := toC16 n97_t.cuts
def n97_K16 := toC16 (n97_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_cfg : DagCfg true n97_R n97_T n97_E n97_t 7 7 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n97_PM n97_QM n97_C16 n97_K16 := mkDagCfg n97_B n97_tp (by decide +kernel)
def n97_d7_0 : List (List Nat) := [[w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l7_0 : LevelN true n97_T 7 n97_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x5849253689261009,0x6db2cde428a18428,0x69a]) n97_cfg (LevelN_nil true n97_T 6) rfl rfl (by decide +kernel)
def n97_d7 : List (List Nat) := n97_d7_0
theorem n97_l7 : LevelN true n97_T 7 n97_d7 := n97_l7_0
def n97_x7 := toC16 n97_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len7 : 1 = n97_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_L : LowN true n97_R n97_T 8 :=
  lowSearch n97_B n97_l7 (by decide +kernel)

def n120_T : Nat := 0x1cfcf8a80454f8a8
def n120_R : List Nat := [0,1,2,3,4,5]
def n120_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,2,18),(5,19,51)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_B : baseOK n120_T n120_R n120_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s0 : SliceProp true n120_R n120_T (0x5555555555555555,8,[5,1,2,4,3],false) :=
  mkSlice (w := 0) n120_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s1 : SliceProp true n120_R n120_T (0xaaaaaaaaaaaaaaaa,5,[5,1,2,3,4],false) :=
  mkSlice (w := 1) n120_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s2 : SliceProp true n120_R n120_T (0xcccccccccccccccc,7,[5,0,2,3,4],false) :=
  mkSlice (w := 2) n120_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s3 : SliceProp true n120_R n120_T (0xf000f000f000f,5,[1,5,0,4],false) :=
  mkSlice (w := 0) n120_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s4 : SliceProp true n120_R n120_T (0xff00ff00ff00ff,6,[5,1,2,0,4],false) :=
  mkSlice (w := 0) n120_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s5 : SliceProp true n120_R n120_T (0xffff,4,[0,2,3,1],false) :=
  mkSlice (w := 0) n120_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s6 : SliceProp true n120_R n120_T (0xffff0000ffff0000,8,[5,1,0,2,3],false) :=
  mkSlice (w := 16) n120_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s7 : SliceProp true n120_R n120_T (0xffffffff,7,[1,2,3,0,4],false) :=
  mkSlice (w := 0) n120_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s8 : SliceProp true n120_R n120_T (0xffffffff00000000,9,[1,0,2,4,3],false) :=
  mkSlice (w := 32) n120_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s9 : SliceProp true n120_R n120_T (0x1111111111111111,5,[2,5,3,4],false) :=
  mkSlice (w := 0) n120_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s10 : SliceProp true n120_R n120_T (0x44444444,4,[4,2,3],false) :=
  mkSlice (w := 2) n120_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s11 : SliceProp true n120_R n120_T (0xa5a5a5a5a5a5a5a5,6,[1,5,0,3,4],false) :=
  mkEqSlice (src := 0) (dst := 2) n120_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s12 : SliceProp true n120_R n120_T (0x5050505050505050,5,[5,1,3,4],false) :=
  mkSlice (w := 4) n120_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s13 : SliceProp true n120_R n120_T (0xaa55aa55aa55aa55,7,[1,5,2,0,4],false) :=
  mkEqSlice (src := 0) (dst := 3) n120_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s14 : SliceProp true n120_R n120_T (0x5500550055005500,6,[5,1,2,4],false) :=
  mkSlice (w := 8) n120_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s15 : SliceProp true n120_R n120_T (0xaa00aa00aa00aa00,4,[1,5,2,4],false) :=
  mkSlice (w := 9) n120_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s16 : SliceProp true n120_R n120_T (0xaaaa5555aaaa5555,7,[5,1,2,3,0],false) :=
  mkEqSlice (src := 0) (dst := 4) n120_B n80_B n80_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s17 : SliceProp true n120_R n120_T (0x5555000055550000,5,[5,1,2,3],false) :=
  mkSlice (w := 16) n120_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s18 : SliceProp true n120_R n120_T (0xaaaa0000aaaa0000,4,[5,1,2,3],false) :=
  mkSlice (w := 17) n120_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s19 : SliceProp true n120_R n120_T (0x55555555,6,[1,2,4,3],false) :=
  mkSlice (w := 0) n120_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s20 : SliceProp true n120_R n120_T (0xaaaaaaaa00000000,4,[1,2,3,4],false) :=
  mkSlice (w := 33) n120_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s21 : SliceProp true n120_R n120_T (0xc000c000c000c,4,[5,0,4],false) :=
  mkSlice (w := 2) n120_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s22 : SliceProp true n120_R n120_T (0xc0c0c0c0c0c0c0c0,6,[5,0,3,4],false) :=
  mkSlice (w := 6) n120_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s23 : SliceProp true n120_R n120_T (0x33003300330033,5,[2,5,0,4],false) :=
  mkSlice (w := 0) n120_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s24 : SliceProp true n120_R n120_T (0xcc00cc00cc00cc00,6,[5,0,2,4],false) :=
  mkSlice (w := 10) n120_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s25 : SliceProp true n120_R n120_T (0xcccc3333cccc3333,8,[5,0,2,3,1],false) :=
  mkEqSlice (src := 1) (dst := 4) n120_B n97_B n97_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s26 : SliceProp true n120_R n120_T (0x3333000033330000,5,[2,5,0,3],false) :=
  mkSlice (w := 16) n120_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s27 : SliceProp true n120_R n120_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n120_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s28 : SliceProp true n120_R n120_T (0xcccccccc,5,[2,3,0,4],false) :=
  mkSlice (w := 2) n120_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s29 : SliceProp true n120_R n120_T (0x3333333300000000,6,[2,0,3,4],false) :=
  mkSlice (w := 32) n120_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s30 : SliceProp true n120_R n120_T (0xcccccccc00000000,5,[0,4,2,3],false) :=
  mkSlice (w := 34) n120_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s31 : SliceProp true n120_R n120_T (0x30003000300030,4,[5,0,4],false) :=
  mkSlice (w := 4) n120_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s32 : SliceProp true n120_R n120_T (0xf000f000f000f00,5,[1,5,0,4],false) :=
  mkSlice (w := 8) n120_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s33 : SliceProp true n120_R n120_T (0xf0f00000f0f00000,5,[3,0,1,5],true) :=
  mkSlice (w := 20) n120_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s34 : SliceProp true n120_R n120_T (0xf000f,4,[1,0,4],false) :=
  mkSlice (w := 0) n120_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s35 : SliceProp true n120_R n120_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n120_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s36 : SliceProp true n120_R n120_T (0xf0f0f0f000000000,6,[0,1,3,4],false) :=
  mkSlice (w := 36) n120_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s37 : SliceProp true n120_R n120_T (0xff00ff,5,[1,2,0,4],false) :=
  mkSlice (w := 0) n120_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s38 : SliceProp true n120_R n120_T (0xff00ff00,6,[1,2,0,4],false) :=
  mkSlice (w := 8) n120_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s39 : SliceProp true n120_R n120_T (0xff00ff0000000000,7,[1,0,2,4],false) :=
  mkSlice (w := 40) n120_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s40 : SliceProp true n120_R n120_T (0xffff00000000,4,[0,2,3,1],false) :=
  mkSlice (w := 32) n120_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s41 : SliceProp true n120_R n120_T (0xffff000000000000,5,[1,0,2,3],false) :=
  mkSlice (w := 48) n120_B n61_B n61_L (by decide +kernel)
def n120_Z : List SliceD := [(0x5555555555555555,8,[5,1,2,4,3],false),(0xaaaaaaaaaaaaaaaa,5,[5,1,2,3,4],false),(0xcccccccccccccccc,7,[5,0,2,3,4],false),(0xf000f000f000f,5,[1,5,0,4],false),(0xff00ff00ff00ff,6,[5,1,2,0,4],false),(0xffff,4,[0,2,3,1],false),(0xffff0000ffff0000,8,[5,1,0,2,3],false),(0xffffffff,7,[1,2,3,0,4],false),(0xffffffff00000000,9,[1,0,2,4,3],false),(0x1111111111111111,5,[2,5,3,4],false),(0x44444444,4,[4,2,3],false),(0xa5a5a5a5a5a5a5a5,6,[1,5,0,3,4],false),(0x5050505050505050,5,[5,1,3,4],false),(0xaa55aa55aa55aa55,7,[1,5,2,0,4],false),(0x5500550055005500,6,[5,1,2,4],false),(0xaa00aa00aa00aa00,4,[1,5,2,4],false),(0xaaaa5555aaaa5555,7,[5,1,2,3,0],false),(0x5555000055550000,5,[5,1,2,3],false),(0xaaaa0000aaaa0000,4,[5,1,2,3],false),(0x55555555,6,[1,2,4,3],false),(0xaaaaaaaa00000000,4,[1,2,3,4],false),(0xc000c000c000c,4,[5,0,4],false),(0xc0c0c0c0c0c0c0c0,6,[5,0,3,4],false),(0x33003300330033,5,[2,5,0,4],false),(0xcc00cc00cc00cc00,6,[5,0,2,4],false),(0xcccc3333cccc3333,8,[5,0,2,3,1],false),(0x3333000033330000,5,[2,5,0,3],false),(0x33333333,5,[2,0,3,4],false),(0xcccccccc,5,[2,3,0,4],false),(0x3333333300000000,6,[2,0,3,4],false),(0xcccccccc00000000,5,[0,4,2,3],false),(0x30003000300030,4,[5,0,4],false),(0xf000f000f000f00,5,[1,5,0,4],false),(0xf0f00000f0f00000,5,[3,0,1,5],true),(0xf000f,4,[1,0,4],false),(0x30303030,4,[0,3,4],false),(0xf0f0f0f000000000,6,[0,1,3,4],false),(0xff00ff,5,[1,2,0,4],false),(0xff00ff00,6,[1,2,0,4],false),(0xff00ff0000000000,7,[1,0,2,4],false),(0xffff00000000,4,[0,2,3,1],false),(0xffff000000000000,5,[1,0,2,3],false)]
theorem n120_Z_ok : ∀ s ∈ n120_Z, SliceProp true n120_R n120_T s := by
  simp only [n120_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n120_s0
  · exact n120_s1
  · exact n120_s2
  · exact n120_s3
  · exact n120_s4
  · exact n120_s5
  · exact n120_s6
  · exact n120_s7
  · exact n120_s8
  · exact n120_s9
  · exact n120_s10
  · exact n120_s11
  · exact n120_s12
  · exact n120_s13
  · exact n120_s14
  · exact n120_s15
  · exact n120_s16
  · exact n120_s17
  · exact n120_s18
  · exact n120_s19
  · exact n120_s20
  · exact n120_s21
  · exact n120_s22
  · exact n120_s23
  · exact n120_s24
  · exact n120_s25
  · exact n120_s26
  · exact n120_s27
  · exact n120_s28
  · exact n120_s29
  · exact n120_s30
  · exact n120_s31
  · exact n120_s32
  · exact n120_s33
  · exact n120_s34
  · exact n120_s35
  · exact n120_s36
  · exact n120_s37
  · exact n120_s38
  · exact n120_s39
  · exact n120_s40
  · exact n120_s41
def n120_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(9,[]),(1,[]),(3,[]),(11,[]),(18,[]),(20,[]),(17,[]),(36,[]),(32,[]),(30,[]),(27,[]),(23,[]),(7,[]),(29,[]),(2,[]),(14,[]),(8,[(3,1,2)]),(38,[]),(8,[(1,1,3)]),(8,[(3,1,3)]),(8,[(0,2,4)]),(8,[(2,2,4)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(8,[(0,3,4)]),(8,[(3,3,4)]),(8,[]),(0,[]),(22,[]),(21,[]),(24,[]),(28,[]),(40,[]),(6,[(1,1,2)]),(8,[(1,0,1),(0,3,5)]),(6,[]),(9,[(0,1,3)]),(22,[(0,0,3)]),(34,[]),(37,[]),(41,[]),(21,[(0,0,2)]),(38,[(1,0,2)]),(35,[]),(8,[(1,0,1)]),(26,[]),(10,[]),(36,[(3,0,1)]),(9,[(0,0,2)]),(26,[(0,0,3)]),(10,[(0,1,2)]),(27,[(0,0,2)]),(29,[(0,0,2)]),(15,[]),(30,[(0,2,3)]),(17,[(0,2,3)]),(7,[(0,1,2)]),(36,[(3,0,1),(2,3,4)]),(29,[(2,0,2)]),(31,[]),(26,[(2,0,3)]),(9,[(2,0,2)]),(30,[(2,2,3)]),(17,[(2,2,3)]),(27,[(2,0,2)]),(7,[(2,1,2)]),(19,[]),(7,[(1,0,1)]),(38,[(1,0,1)]),(12,[(2,0,1)]),(7,[(0,1,2),(1,0,1)]),(19,[(0,1,3)]),(29,[(2,0,1)]),(3,[(2,0,2)]),(23,[(2,0,2)]),(12,[]),(27,[(2,0,1)]),(32,[(2,0,2)]),(4,[(1,1,2)]),(33,[]),(0,[(0,2,4)]),(29,[(0,0,3)]),(33,[(3,1,2)]),(9,[(0,0,3)]),(23,[(0,1,3)]),(38,[(2,0,2)]),(7,[(1,1,3),(0,2,5)]),(36,[(3,2,3)]),(3,[(0,1,3)]),(4,[(0,0,4)]),(39,[]),(16,[]),(38,[(1,1,2)]),(7,[(1,1,3)]),(17,[(3,0,2)]),(38,[(2,1,2)]),(8,[(3,1,2),(0,4,5)]),(36,[(0,0,2)]),(8,[(3,1,2),(2,4,5)]),(8,[(3,1,2),(0,3,5)]),(36,[(0,0,3)]),(6,[(3,2,3)]),(8,[(3,1,2),(2,3,5)]),(36,[(0,1,3)]),(12,[(0,1,3)]),(38,[(0,0,3)]),(7,[(2,1,3)]),(3,[(0,0,3)]),(12,[(0,0,3)]),(32,[(0,1,3)]),(8,[(3,1,3),(0,4,5)]),(13,[]),(36,[(3,0,2)]),(27,[(3,1,2)]),(6,[(0,3,4),(3,2,4)]),(7,[(2,2,3)]),(8,[(3,1,4),(0,2,4)]),(8,[(3,1,4),(0,3,4)]),(14,[(0,0,3)]),(31,[(0,0,2)]),(14,[(3,0,3)]),(8,[(3,1,4)]),(36,[(3,0,3)]),(2,[(3,1,4)]),(22,[(3,1,3)]),(29,[(3,1,3)]),(36,[(1,0,3)]),(16,[(1,1,2)]),(24,[(3,1,3)]),(16,[(0,2,3),(1,1,2)]),(2,[(0,2,3),(3,1,4)]),(30,[(0,2,3),(1,0,4)]),(2,[(3,1,4),(0,2,3)]),(32,[(0,0,3)]),(16,[(2,1,2)]),(4,[(3,1,2)]),(6,[(3,1,3),(0,3,4)]),(8,[(3,0,2),(3,1,3)]),(36,[(0,1,2)]),(16,[(0,2,3)]),(36,[(3,1,2)]),(8,[(3,0,4),(3,1,3)]),(14,[(1,2,3)]),(6,[(0,3,4)]),(8,[(3,1,3),(0,2,4)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(0,3,5)]),(6,[(0,3,4),(1,2,5)]),(7,[(0,1,2),(1,3,5)]),(4,[(0,0,3)]),(4,[(3,0,3)]),(38,[(3,2,3)]),(6,[(2,3,4)]),(8,[(2,2,4),(3,1,3)]),(7,[(3,1,2)]),(38,[(1,0,1),(3,2,4)]),(36,[(0,1,3),(1,0,4)]),(33,[(1,1,2)]),(30,[(1,0,1)]),(30,[(1,0,1),(0,2,3)]),(0,[(0,1,3)]),(2,[(0,2,3)]),(36,[(1,0,2)]),(28,[(0,0,1)]),(36,[(0,1,2),(1,0,4)]),(36,[(0,1,2),(2,3,4)]),(38,[(2,0,1)]),(4,[(0,0,4),(1,1,2)]),(4,[(1,1,2),(0,0,4)]),(23,[(3,1,3)]),(27,[(0,0,3)]),(38,[(1,0,1),(0,3,4)]),(24,[(0,0,3)]),(24,[(3,2,3)]),(27,[(1,1,2)]),(8,[(3,0,2),(1,1,5)]),(29,[(3,0,3)]),(29,[(3,0,3),(1,1,4)]),(8,[(3,0,2),(2,3,5)]),(6,[(3,1,3)]),(28,[(0,0,1),(1,2,4)]),(3,[(0,1,2)]),(6,[(0,3,4),(3,1,3)]),(8,[(3,0,2),(0,2,4)]),(8,[(3,0,2)]),(8,[(3,0,4),(1,1,5)]),(2,[(1,1,4)]),(22,[(1,1,3)]),(6,[(3,1,4)]),(8,[(3,0,4),(2,3,5)]),(8,[(3,0,4)]),(23,[(0,0,3)]),(29,[(2,0,3)]),(0,[(3,1,3)]),(25,[]),(8,[(3,0,3)]),(14,[(0,2,3)]),(8,[(0,2,4),(1,1,5)]),(21,[(0,0,1)]),(23,[(0,1,2)]),(7,[(3,1,3)]),(32,[(0,1,2)]),(8,[(0,2,4),(2,3,5)]),(8,[(0,2,3),(0,4,5)]),(14,[(3,2,3)]),(39,[(3,2,3)]),(6,[(0,3,4),(3,2,5)]),(39,[(1,1,3)]),(6,[(0,3,4),(1,2,4)]),(36,[(0,2,3)]),(14,[(2,2,3)]),(6,[(2,3,4),(0,3,4)]),(38,[(2,1,3)]),(8,[(0,2,4),(0,3,4)]),(36,[(3,2,3),(1,0,4)]),(12,[(0,0,2)]),(41,[(0,2,3)]),(4,[(0,0,3),(2,4,5)]),(3,[(0,1,2),(2,3,4)]),(4,[(0,0,4),(2,3,5)]),(21,[(0,0,2),(2,1,3)]),(3,[(0,1,3),(2,2,4)]),(41,[(2,2,3)]),(7,[(0,1,2),(3,3,5)]),(8,[(0,2,4),(3,1,5)]),(36,[(2,1,2)]),(8,[(0,2,4),(0,3,5)]),(0,[(0,2,3)]),(38,[(0,1,3)]),(36,[(2,2,3)]),(38,[(1,2,3)]),(8,[(0,3,4),(1,1,5)]),(17,[(0,0,3)]),(6,[(1,2,4)]),(8,[(0,3,4),(2,2,5)]),(36,[(3,1,3)])]
def n120_t : Tabs := (n120_C.map (mkCut true n120_Z),[],[[]],[3,5,7,11,12,13,14,15,18,20,22,26,35,37,39,43,44,45,46,47,50,51,52,53,54,55,58,59,60],[0,1,2,4,6,8,9,10,16,17,19,21,23,24,25,27,28,29,30,31,32,33,34,36,38,40,41,42,48,49,56,57,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_tp : TabsP true n120_R n120_T n120_t :=
  mkTabsP (cutsGood n120_Z_ok (by decide +kernel)) (by decide +kernel)
def n120_PM : List Nat := [8,32,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x100000,0x400000,0x4000000,0x800000000,0x2000000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000]
def n120_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x10000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x1000000000000,0x2000000000000,0x100000000000000,0x200000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n120_C16 := toC16 n120_t.cuts
def n120_K16 := toC16 (n120_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_cfg : DagCfg true n120_R n120_T n120_E n120_t 238 238 34359738367 29 35 34359738368 0x100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n120_PM n120_QM n120_C16 n120_K16 := mkDagCfg n120_B n120_tp (by decide +kernel)
def n120_d5_0 : List (List Nat) := [[w83,w160,w175,w223,w242,w247],[w65,w83,w110,w175,w242,w247],[w6,w83,w144,w175,w184,w207],[w49,w160,w175,w223,w242,w247],[w110,w114,w144,w175,w242,w247],[w56,w110,w144,w175,w208,w242],[w6,w48,w110,w144,w184,w207],[w27,w110,w144,w175,w184,w205],[w110,w144,w175,w184,w205,w241],[w28,w110,w144,w175,w184,w242],[w6,w27,w110,w144,w175,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l5_0 : LevelN true n120_T 5 n120_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n120_cfg (LevelN_nil true n120_T 4) rfl rfl (by decide +kernel)
def n120_d5 : List (List Nat) := n120_d5_0
theorem n120_l5 : LevelN true n120_T 5 n120_d5 := n120_l5_0
def n120_x5 := toC16 n120_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len5 : 11 = n120_d5.length := by decide +kernel
def n120_d6_0 : List (List Nat) := [[w110,w132,w175,w223,w242],[w110,w144,w175,w196,w223,w242,w247],[w26,w110,w144,w175,w223,w242,w247],[w83,w144,w175,w209,w223,w242,w247],[w83,w110,w133,w175,w223,w242,w247],[w39,w83,w110,w144,w175,w242,w247],[w110,w144,w184,w192,w198,w242,w247],[w25,w110,w144,w184,w192,w242,w247],[w83,w144,w184,w192,w217,w242,w247],[w56,w110,w144,w175,w196,w242,w247],[w26,w56,w110,w144,w175,w242,w247],[w56,w83,w144,w175,w209,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_0 : LevelN true n120_T 6 n120_d6_0 :=
  levelStep_fast (nl := 11) (nx := n120_x5) (hintWords 256 8 [0xd320d3235324832,0x3332313132383132,0x48350d0d0d0d4732,0x3548483531483538,0xd0d0d310d0d3648,0x323831313831310d,0x5050853538323838,0x38380d3734efee83,0x893538000c]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6_1 : List (List Nat) := [[w38,w56,w83,w110,w175,w242,w247],[w83,w144,w175,w184,w205,w209,w247],[w83,w144,w175,w184,w207,w209,w242],[w2,w83,w144,w175,w184,w209,w242],[w83,w144,w160,w175,w184,w242,w247],[w110,w168,w175,w223,w242,w247],[w48,w110,w144,w209,w223,w242,w247],[w110,w144,w175,w205,w223,w242,w247],[w110,w160,w175,w223,w242,w247],[w160,w175,w223,w242,w247],[w65,w110,w175,w242,w247],[w67,w110,w175,w223,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_1 : LevelN true n120_T 6 n120_d6_1 :=
  levelStep_fast (nl := 11) (nx := n120_x5) (hintWords 256 8 [0x3232ee0098f097ef,0x32a19f329e32320d,0x353238329e325050,0x9e9f9e9e9e9e3f0d,0x5050383538321f32,0xa632853250505050,0x35328532ee323332,0x35328332a6325050,0xa62da6a6a6a63f50,0x3285a63250505050,0x8532f1323332a6a6,0x505050a650503532,0x85a6a65050505050,0xa68585a63585a6a6,0x3235a685852d3535,0x505050322d2d2d2d,0x382d352d33332d50,0x3250505050358c38,0x5035323832ef3233,0x3550505050505050,0x508333358c38382d,0x4835335050a7a750,0x5050a750a7a735a7,0xa733a7a7a7a7]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6_2 : List (List Nat) := [[w68,w110,w175,w223,w242],[w39,w110,w144,w175,w240,w242],[w110,w123,w144,w175,w223,w242,w247],[w40,w110,w144,w184,w217,w242,w247],[w110,w144,w184,w192,w216,w242,w247],[w110,w116,w144,w184,w192,w242,w247],[w48,w56,w110,w144,w209,w242,w247],[w56,w110,w144,w175,w205,w242,w247],[w2,w56,w110,w144,w175,w209,w242],[w3,w56,w110,w144,w175,w209,w242],[w56,w110,w123,w144,w175,w242,w247],[w2,w110,w144,w174,w184,w209,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_2 : LevelN true n120_T 6 n120_d6_2 :=
  levelStep_fast (nl := 11) (nx := n120_x5) (hintWords 256 8 [0x5050505032354832,0x48358c4835384835,0x5050505036483548,0x33328c8c32388c32,0x5050508c50503432,0xa8388c8c388c8c50,0x56a55642a95a1356,0x5156a856aa5656aa,0xc0238f23238ab38,0x4f338b738353238,0x383233]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6_3 : List (List Nat) := [[w123,w144,w175,w184,w209,w242,w247],[w48,w110,w144,w175,w184,w205,w247],[w48,w123,w144,w184,w209,w242,w247],[w48,w110,w144,w184,w205,w209,w247],[w48,w110,w144,w184,w207,w209,w242],[w2,w48,w110,w144,w184,w209,w242],[w110,w144,w175,w184,w205,w207,w242],[w2,w110,w144,w175,w184,w205,w242],[w110,w144,w175,w184,w204,w205,w242],[w0,w110,w144,w175,w184,w205,w242],[w26,w110,w144,w175,w184,w207,w242],[w2,w26,w110,w144,w175,w184,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_3 : LevelN true n120_T 6 n120_d6_3 :=
  levelStep_fast (nl := 11) (nx := n120_x5) (hintWords 256 8 [0xf4d9008dd88d0004,0x38f63538f53835da,0xd8f7daf635f5]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6_4 : List (List Nat) := [[w27,w110,w144,w175,w184,w209,w242],[w110,w144,w175,w184,w207,w242,w246],[w6,w110,w144,w175,w184,w207,w242],[w27,w110,w144,w175,w184,w242],[w7,w110,w144,w175,w184,w209,w242],[w7,w110,w144,w175,w184,w242],[w49,w144,w160,w175,w184,w242,w247],[w1,w110,w144,w175,w184,w206,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_4 : LevelN true n120_T 6 n120_d6_4 :=
  levelStep_fast (nl := 11) (nx := n120_x5) (hintWords 256 8 [0xb7a5c9f8f529a438,0xf4f035a4d997f7a4,0xdb4313a5a53535f8,0xdadadadd35dcdcdb,0xdfdddddededa38da,0xdae05e3434dadadf,0x97f1da]) n120_cfg n120_l5 n120_len5 rfl (by decide +kernel)
def n120_d6 : List (List Nat) := ((n120_d6_0 ++ n120_d6_1) ++ (n120_d6_2 ++ (n120_d6_3 ++ n120_d6_4)))
theorem n120_l6 : LevelN true n120_T 6 n120_d6 := (LevelN_append (LevelN_append n120_l6_0 n120_l6_1) (LevelN_append n120_l6_2 (LevelN_append n120_l6_3 n120_l6_4)))
def n120_x6 := toC16 n120_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len6 : 56 = n120_d6.length := by decide +kernel
def n120_d7_0 : List (List Nat) := [[w110,w124,w144,w175,w242,w247],[w71,w110,w144,w184,w228,w242,w247],[w110,w130,w144,w175,w184,w242,w247],[w18,w110,w130,w144,w184,w242,w247],[w110,w132,w184,w223,w228,w242],[w110,w132,w144,w175,w184,w242],[w69,w110,w175,w223,w242,w247],[w110,w144,w184,w228,w242,w243],[w29,w110,w144,w184,w228,w242,w247],[w29,w110,w144,w184,w203,w242,w247],[w110,w144,w184,w203,w240,w242],[w8,w110,w144,w184,w228,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_0 : LevelN true n120_T 7 n120_d7_0 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 256 8 [0x3232323204040404,0x3432333204040404,0xd04040435323132,0x404040404040404,0x404040404040404,0x404040404040404,0xd320d320d320d32,0x404040404040404,0x301353631312d35,0x40102010d010203,0x101000106030401,0x404060601010101,0x3332010100010400,0x3932343339393832,0x904000d0d00320d,0x383a353332320409,0x3b0d0d0d35093836,0x333c0d32320d0d34,0xd3c3d3d043e0436,0x374141403f373f0d,0x909043f40413f37,0x3c4043423e3f3f04,0x3e3f3f3b3b420940,0x231020c0245023c,0x23131020b310231,0xc47022f020d0246,0x450c0b450c450c45,0x45450c0d0c450d31,0x310d0202020f450c,0x310d0d313131ee0d,0x31310b310d313131,0xd0b31310b31310d,0x3235323a32460d2f,0x320d320d32323232,0x32493233322d3231,0x350d0d0d0d320d0d,0x3a353a3a353a353a,0x320d0d320d0d3236,0xd0d0d32ee310d0d,0xd430d0d0d320d32,0x323133312d0d0d0d,0x500d320d5032380d,0xd320d0d32310d0d,0xd0d320d0d0d3234,0x31320d320d32ee48,0x4d32333231313238,0xd310d0d35323832,0x310d0d0d0d0d0d0d,0x3831353831313831,0x3138382d35353138,0x26060c260c062635,0x2606262d0626062d,0x2606260606060606,0x2656260c260c2606,0x260c260c06062656,0x2a562d57572d560c,0x560c0c0c0c2a0606,0xc0c560c562a0606,0x30301060b0c060c,0x1040102010d0102,0x10106010304,0x606010101010101,0x101010001010400,0x320d0d3232030332,0x60604040404,0x400060658070737,0x639595106000600,0x65b0639065a0639,0x606063906390639,0x565b5a56095a0606,0x65658562d565b56,0x5b435a5a3a5b5106,0x906065a585a095a,0x5106065b585b2d5b,0x2a60060660090909,0x2a2a602a2a2a2a2a,0x2a06060b2a2a2a2a,0x60960066006602a,0x606600660090660,0x2d09090909060606,0x92a06062a2d5e5e,0x6062a0909090909,0x2a06062a2a]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_1 : List (List Nat) := [[w110,w122,w144,w184,w228,w242,w247],[w48,w80,w110,w144,w184,w242,w247],[w78,w83,w144,w184,w228,w242,w247],[w83,w110,w144,w175,w223,w242,w247],[w83,w110,w144,w184,w218,w242,w247],[w83,w110,w144,w184,w221,w228,w247],[w83,w110,w144,w184,w192,w228,w242,w247],[w83,w110,w144,w184,w192,w242,w247],[w56,w83,w110,w144,w175,w242,w247],[w83,w110,w139,w144,w175,w184,w242,w247],[w83,w128,w144,w184,w228,w242,w247],[w110,w144,w175,w184,w196,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_1 : LevelN true n120_T 7 n120_d7_1 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 256 8 [0x601030303060301,0x601060106010601,0x101010103030601,0x101060106010400,0x404020200000039,0x4000a0073730000,0x303742904040039,0x306030303030803,0x3090302030b0303,0x306034b034f034b,0x330606377c070307,0x383884380d328380,0x38387c50f0ef5032,0x4d3538383532327c,0x3233327c7c4df14d,0x7c51517c8686f233,0x517c7c7c7c7cf37c,0x4320b0b3280337c,0x3200202000040909,0x323332350b0b3532,0x180017c51413933,0x16d01090155010b,0x8701010101020101,0x101010101016d01,0x80301017c7c0102,0x203000a0a000003,0x90402020202022f,0x20200f5f4000409,0x2f0202f60c38380c,0x7c2f413902020202,0x37117c7c2d042d04,0xf789323838323333,0x35383835323289f8,0xfa863332333234f9,0x7c7c008d39008a34,0xb00030303038282,0x306030003040303,0x7d03030603030307,0x90030606377e7e,0xa39]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_2 : List (List Nat) := [[w26,w110,w144,w175,w184,w228,w242,w247],[w83,w144,w175,w184,w209,w228,w242,w247],[w83,w144,w184,w209,w228,w242,w247],[w110,w144,w175,w184,w196,w242,w247],[w26,w110,w144,w175,w184,w242,w247],[w83,w144,w175,w184,w209,w242,w247],[w83,w110,w133,w144,w175,w184,w242,w247],[w38,w83,w110,w144,w175,w184,w242,w247],[w77,w78,w144,w184,w228,w242,w247],[w78,w144,w184,w228,w240,w242],[w110,w168,w184,w223,w228,w242,w247],[w110,w142,w175,w223,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_2 : LevelN true n120_T 7 n120_d7_2 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 256 8 [0x373a09000a390008,0x1f37020000000003,0x3030303040303,0x703060300030303,0x603030303033752,0x606070706060303,0xf7ef390039003939,0x398d419038323932,0x39090439043939,0x3939393839353200,0x393932383832938d,0x8d35948d04093904,0xf8f03a358d380938,0x39001f1f95953737,0x39390004040039,0x37f9f196964d4d00,0xfb49499595393937,0x9595fdfc399539,0x497c8239fe008d39,0x32117c1f323932f2,0x2030b030303fa1f,0x4b034f034b030903,0x603070307030603,0xb060606377c0303,0x9d06090609064e06,0x6064e0621066e06,0xb4e0b4e0b4e0606,0x64e4e4e4e4e0b4e,0x909090909090b06,0x90606094e09094e,0x9d0606514e9d9d4e,0x2020202020b0b0b,0x2040402a09f029e,0xb0250509e020202,0x9eff0d9e02020c02,0x9f9e9e9e9e9e9e0d,0x320d3232ff32329e,0x69323869320d320d,0x3238325132333269,0xd500d320d503235,0xd0d32380d0d690d,0xd0d690d0d480d32,0x69690d0d0d0d0d0d,0x3838693538696938,0x3569383851353569]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_3 : List (List Nat) := [[w110,w144,w175,w209,w223,w242,w247],[w110,w133,w175,w223,w242,w247],[w39,w110,w144,w175,w242,w247],[w48,w110,w144,w175,w223,w242,w247],[w110,w144,w175,w223,w240,w242],[w110,w144,w184,w218,w240,w242],[w110,w144,w184,w221,w228,w240],[w77,w110,w144,w184,w221,w228,w247],[w110,w144,w184,w220,w221,w228],[w9,w110,w144,w184,w228,w242],[w110,w115,w144,w184,w228,w240,w242],[w110,w144,w184,w217,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_3 : LevelN true n120_T 7 n120_d7_3 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 512 7 [0x140640d0687c1a4d,0x13548a428140a032,0x3464502829148f1,0x10701f068c81a0d,0xc864a40687c1a04,0x291480d80035480d,0x3c0663380a906438,0xe070a41c2946a34,0x29068a4522914835,0x140a10328408a050,0xc8a05028140a050,0xcc648c460c8708c,0x1406a321c0c9e432,0x142088c28140a050,0x140a10528140a050,0x418905028140a050,0x140a05028230a050,0xe1188c28140a050,0xe0708c1a8e1188c,0x2307038168d46a8c,0x341a4d0f87c9a35,0x140a0040204c1a1f,0x7ca2510f834700d,0x7c1a0d048e07009,0x1401a0d280341a0d,0xe0700979944a24d,0x1401a0d06940a009,0x341a0d06834a00d,0x241a0d068341a1f,0x1401a50069401a50,0x2412381c41c120d,0x343e32193c21032,0x34660d190341a38,0xd4a0502c8e07059,0x36000d0f8d47038,0x34080428140b259,0xcca059069641a51,0x144b2592c9641a50,0xb4ac38528e0ac59,0xe012092b1b86856,0xd54aa51a8241238,0x1585a56288cc6651,0x15812a51c294ac56,0x144ac481a9586a48,0x260e09288e0ac38,0x15866561a9594a56,0xd412091c0246a51,0xe07009048e01209,0x168ac0b059587038,0x16cdc302d9681209,0xcc66511a8844235,0x158b65a2b02cb451,0x1586a561a958b656,0x168b43a2d82cac0b,0x1686a5a04968b643,0xd4b6212d824b409,0x2c160b2896c665b,0x2412095602c16ac,0x2b4dc01289440209,0x2b002211080456ad,0x5580b0082d580b,0x2b1580105ab016ac,0x241201048240201,0x241201048241209,0x24025100ab40201,0x4020b058045401,0x2c0280008055aad,0x4da0104804aa01,0x4026d00a1c0201,0x1f00255008040201,0x2b0160b56004027c,0x844201048241209,0x2b4dc01289440201,0x416ac05ab056ad,0x5580b0080558ac,0x24120105ab016ac,0x241201048240201,0x2c1601048241209,0x55a01568055a01,0x2c182a150a85451,0x30542a15030162a,0x2c162a150a8540c,0x30542a150a8160b,0x24120904830160b,0xa8542a159188c6e,0x2c180b0602c182a,0x2c180b15030160c,0x24120904824122a,0xa8542a150a8542a,0x980c06130180c2a,0x1680c26030984c06,0x184c062d8184c06,0x180c01008980c01,0x80606038241201,0xc00030180c0604,0xc04030380c0c03,0x803018100403,0x603000000604,0x406030300c0203,0x18060b0380c060c,0x60301c0e06]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_4 : List (List Nat) := [[w40,w110,w144,w184,w228,w242,w247],[w110,w144,w184,w192,w217,w242,w247],[w40,w110,w144,w184,w192,w242,w247],[w110,w144,w184,w192,w240,w242],[w110,w144,w173,w184,w228,w242,w247],[w56,w110,w144,w175,w209,w242,w247],[w38,w56,w110,w175,w242,w247],[w48,w56,w110,w144,w175,w242,w247],[w56,w110,w144,w175,w240,w242],[w110,w144,w148,w170,w184,w228,w242,w247],[w110,w144,w170,w184,w228,w242,w247],[w110,w144,w168,w175,w184,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_4 : LevelN true n120_T 7 n120_d7_4 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 512 7 [0x41a010100c0601,0x40204008100202,0x40200000040206,0xaf008040201,0x40001008100204,0x804010080201,0x3d80400000000400,0x80402020096002,0x100804020100002,0x4296000848000400,0xe0180c14bd45e2f,0x948290602470a4,0x81a0d01009eb0b,0x2f020100804,0x2120c1c0e01800,0x80402000080d,0x984c5917800002f,0x16cb426049684c26,0x304c0c1316c4c29,0x30185a178985e26,0x16c4c562d830b426,0x981826060981826,0x16c865a2d0e8b60c,0x168125a06168185a,0xbcb60c2d830b609,0xd6609060305e5b,0x80e03018040603,0x278060b0180c0403,0xc00030400c089e,0x4060601804060a,0x180c371680c0e03,0x100804068100804,0x224080d068100804,0x2d9f23444a251232,0x34640d1901008b6,0x4356c04860106404,0xe14a351a3e06633,0x121e341a8e0710e,0xc8643219410080d,0x34640d190101a04,0x100804068c81a32,0x100889020111204,0x2240804020100804,0x3e86433192240804,0x22408891a8c87032,0xb46a04448111204,0x1008041a8d87038,0x3464327c4406404,0xd51289020cc640d,0x10080d020d47038,0x224668902010090c,0x294b4a52d2e05004,0x168265a2d0241238,0x1686a5a52968b413,0x15870382b294b433,0x2954a352d0d0685a,0x158b434198cc6835,0x1586a562d0b4aca5,0x294b4382b0e0ac35,0xe0505a199686a5a,0x8160d018047038,0x80e03018040603,0x2f0060b0180c0403,0xc00030480c08bd,0x40606018040608,0x180c375e80c0e03,0x346432190c86432,0xc864324f2346432,0xc81a32190c8640d,0x340032193fd3c32,0xc80832048100032,0xd46438190e06439,0x1b0b47e0d]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_5 : List (List Nat) := [[w18,w110,w144,w168,w184,w242,w247],[w57,w110,w144,w175,w242,w247],[w110,w129,w144,w184,w228,w242,w247],[w48,w110,w144,w184,w209,w228,w242,w247],[w110,w144,w175,w184,w205,w228,w242,w247],[w110,w144,w184,w205,w228,w242,w247],[w110,w144,w184,w207,w209,w228,w242],[w110,w144,w184,w209,w226,w242,w247],[w110,w144,w184,w209,w228,w240,w242],[w110,w144,w184,w206,w228,w242,w247],[w110,w123,w144,w175,w184,w228,w242,w247],[w48,w110,w123,w144,w184,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_5 : LevelN true n120_T 7 n120_d7_5 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 256 8 [0x320d3f0437043f37,0x373f3f3f3f3f3f3f,0x3f3f3f3c3f3f3f37,0x3f043f37043f9e3f,0x2d423f403f403f41,0x40404040404043c,0x40404040404040d,0x404040404040404,0x432323232040404,0x328a323332040404,0x404040404353269,0x320d320d320d3204,0x40404040404040d,0x3353669692d3504,0x403020302030003,0x103000300030403,0x3030c0103030603,0x604000404030b07,0x303014d03060606,0x10a000000000651,0x106060100220151,0x3a00320a00c60106,0x103030306030109,0x9401060601010606,0x1030306010601c6,0x1010b0101010c01,0x3030703b7c80301,0xc903060303970303,0x29ca0303b7210303,0x60607070b030737,0x103cb03032d9703,0x40d060606030603,0x606060006060606,0x604000604065e06,0x6060606000606,0x5a2b060606960006,0x9606065b06060606,0x5a0b060626060606,0x95b065e29260606,0x60c010606260606,0x1060601012a2a06,0xd03060706069696,0x301030003030304,0x3040d0303020301,0x300030004000503,0x30c010303060301,0xce030606030b0703,0x3900090403510300,0x39d002030137000a,0]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_6 : List (List Nat) := [[w110,w123,w144,w184,w228,w242,w247],[w110,w144,w175,w184,w234,w242,w247],[w19,w110,w144,w175,w242,w247],[w110,w144,w174,w184,w209,w242,w247],[w48,w110,w144,w175,w184,w209,w242,w247],[w48,w110,w144,w184,w209,w242,w247],[w110,w144,w175,w184,w205,w209,w242,w247],[w110,w144,w175,w184,w205,w242,w247],[w26,w110,w144,w175,w184,w209,w242,w247],[w110,w144,w175,w184,w207,w209,w242],[w110,w144,w175,w184,w207,w242],[w110,w144,w175,w184,w209,w240,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_6 : LevelN true n120_T 7 n120_d7_6 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 512 7 [0x80e03018040603,0xc10030200c1603,0x180601018200600,0xdd26030380c0203,0x351a11000000c06,0x10000d190346404,0x100804000000000,0xd4520a190e41404,0xa46a091c344703a,0x1008040201008d2,0x1008040228c1a04,0x100000000000000,0x100804020100804,0x68341a0d,0x34dacd528945a800,0x34000000001acd3,0x341a0d068341a0d,0,0x34da6296b0000000,0xc8000006835acd5,0x2552800000100800,0x800020345229,0x1008960024c0039,0x4492a29888a47239,0x51468e4644d,0x4506459149462600,0x1447232020106493,0x7d2c9600000a24d,0x255260000010081f,0x100804864005229,0x45e2c394a8e62a04,0xc800fb001352a95,0x4611a95520a47315,0x2352800190006519,0x31870321c0ca1b01,0x44d2a320013400c6,0x4691a8d190101204,0xd412388d8e07435,0xa548391cc492a95,0x36590c88ec712a8d,0x25d2cb75ba5db297,0x32468347e1252e97,0x2592c371ba9592a5,0x2dd48b78b0a5b2d9,0x4623c2904a9148a4,0x3254aa564c72411f,0x29148b74bb645297,0x125b2971d0e86ab7,0x2dd2ec964a5c92d9,0xd592a55bb254aa4,0x2dd4ac952b246ac9,0x25c6a971d25c8613,0xd56e3a5b8a52e29,0xe87435522dd48b7,0x16c722b15c847435,0x258b65b2d168b639,0x294ac341a2549296,0x25872392f1794a56,0xe4b4092d2545296,0x48db5226d0e86a29,0x29148951c8e52a35]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_7 : List (List Nat) := [[w110,w122,w144,w175,w184,w242,w247],[w48,w73,w110,w144,w184,w242,w247],[w110,w144,w160,w175,w184,w242,w247],[w144,w160,w175,w184,w242,w247],[w67,w110,w144,w175,w184,w242,w247],[w68,w110,w144,w175,w184,w242],[w110,w144,w175,w184,w206,w242,w247],[w48,w110,w123,w144,w175,w184,w242,w247],[w110,w123,w144,w175,w184,w242,w247],[w26,w48,w110,w144,w175,w184,w242,w247],[w110,w119,w144,w184,w228,w240,w242],[w110,w144,w184,w210,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_7 : LevelN true n120_T 7 n120_d7_7 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 512 7 [0x24c0000468c92632,0x3206834648d,0x804020100000,0x101a351c0e06a00,0xa40804000000800,0x1008321900072d0,0x1260070b840000,0x100804068007204,0x6432190c9a029,0x100800000000000,0xc9fc32198c80804,0xc86432190d464a6,0x100902020c80000,0x100804000000000,0xe0648d190e46404,0xc86c2d020006a32,0xc86432,0x40c080d020100000,0xc81a32020100804,0xd19034640d,0xc80804020100000,0xd464a6194906433,0x100000,0x100804000000000,0xb46a04020100804,0x23466321a8d94ca6,0x32068e46432,0x804020100000,0xe06c381d0d46600,0x414080d000006a09,0x800190c80804,0xe86436198100800,0x640d068c86435,0x100804020000000,0xc86c3a1a8e87435,0xc86432,0xc86632020100804,73,0x100906020340804,0x1a32068c80804,0x100000000000800,0xd068100804,0xa51a94000000804,0x34640d190101a29,0x100000000000800,0x23464394a0100804,0x2471251c0e86a29,0x450648d49a545235,0x4491a8d2c8100039,0xe064d86c2352693,0x33800511c8006438,0x101209680e40804,0xe07035000c87200,0x341a0371bc421035,0x24d1a292cc4c7232,0x16cde06031580c06,0x181606131840c06,0x980c5b031bc0c5a,0x180201150180206,0xc0c07379bc0206,0xc0403018000603,0x803018101a03,0x603000000604,0x406030300c0203,0x18060b0380c060c,0x60301c0e06]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7_8 : List (List Nat) := [[w110,w144,w177,w184,w210,w242,w247],[w110,w144,w184,w228,w233,w234,w242],[w110,w144,w184,w227,w240,w242],[w110,w145,w184,w228,w240,w242],[w110,w143,w184,w228,w240,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l7_8 : LevelN true n120_T 7 n120_d7_8 :=
  levelStep_fast (nl := 56) (nx := n120_x6) (hintWords 256 8 [0xd0d000000390000,0x9500390004000d0d,0x390104040404a400,0x22a4222d01290139,0x3030397a4290109,0x3729210303c90301,0xea0303972d0303b7,0x6030106060b0307,0x9095a56a5a55603,0x2a2a355b6e295b5a,0x56095a2a2a2a2a35,0x5635565b56565b5a,0x5a3a5b2a562a5635,0x5a355a2a5a5b435a,0x5b355b2a5b2a5a2a,0xb212a2a2a2a5b2a,0x6f5a5aeded5a210b,0xc2a2a2a450c5a6f,0x5a0c0b5a2a2a2a2a,0x2a0b450c5a6f0b5a,0xb2a2a0b212a0c2a,0x2a5a5a465a5a2d5a,0x6f5a2a5a2a5a0c5a,0xb0b6f5a6f5a0c5a,0x26695a262626260b,0x260c265a266f5a5a,0x260c5a2a262a260c,0x260c265a26565a5a,0x5a2d5a0c260c260c,0x5a0c5a0c5a5aa85a,0x5a0c5a0c5a2a5a2a,0x2a0c0c6f5a6f]) n120_cfg n120_l6 n120_len6 rfl (by decide +kernel)
def n120_d7 : List (List Nat) := (((n120_d7_0 ++ n120_d7_1) ++ (n120_d7_2 ++ n120_d7_3)) ++ ((n120_d7_4 ++ n120_d7_5) ++ (n120_d7_6 ++ (n120_d7_7 ++ n120_d7_8))))
theorem n120_l7 : LevelN true n120_T 7 n120_d7 := (LevelN_append (LevelN_append (LevelN_append n120_l7_0 n120_l7_1) (LevelN_append n120_l7_2 n120_l7_3)) (LevelN_append (LevelN_append n120_l7_4 n120_l7_5) (LevelN_append n120_l7_6 (LevelN_append n120_l7_7 n120_l7_8))))
def n120_x7 := toC16 n120_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len7 : 101 = n120_d7.length := by decide +kernel
def n120_d8_0 : List (List Nat) := [[w110,w144,w167,w184,w228,w242,w247],[w110,w144,w169,w184,w228,w240,w242],[w110,w124,w144,w184,w228,w242,w247],[w110,w127,w144,w184,w228,w242,w247],[w110,w130,w144,w184,w228,w242,w247],[w110,w132,w144,w184,w228,w242],[w69,w75,w144,w184,w228,w242,w247],[w69,w110,w184,w223,w228,w242,w247],[w69,w110,w144,w175,w184,w242,w247],[w18,w69,w110,w144,w184,w242,w247],[w69,w110,w144,w183,w184,w228,w242,w247],[w69,w110,w144,w184,w228,w240,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_0 : LevelN true n120_T 8 n120_d8_0 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 256 8 [0x201060202060202,0x602020102060206,0x601060206020602,0x122060102010602,0x201020602060201,0x202020202100202,0x201060206010202,0x906040101222201,0xa06000104060201,0x10b020100060201,0x1f0c0102010b0102,0x61f011f1e1f1f1e,0x101222201011f06,0x101222201010606,0xc08260124010123,0x260c0c060c060826,0x2606260626062606,0x606060621262106,0x26210b2608082606,0xc260b260b260b27,0x28260b0606260c26,0x2926210609260906,0xc26210613261306,0x23060c062a262a06,0x272b210608060806,0xc21210c2d272c2c,0xc2c2c0c2d06062b,0x40b0b0b2c06062b,0x2040402042d0404,0x4042d0404020202,0x22f020404040404,0x404040c02310230,0xf02040404040b04,0x404040004040404,0x408040404000404,0x40b0404042d0404,0x4040404040c0404,0x204040404040402,0x40c020c020f020f,0x404040404ee0404,0x404040404040404,0x404040404040404,0xc0f31312d0c,0x202000002001000,0x40404040202,0x3702370200000030,0xd0000000c023702,0x400000002000000,0x4000000,0xef000000080000,0x40c0000000b0000,0x404040404,0x20d020d02000200,0x4000000000d020d,0x404040404040400,4,0x10c0f0f0f300c00,0x20b0102062f0602,0x206020608020608,0x2f06010602060206,0x101220601300106,0x102060b01080602,0x104060901090604,0x100060a010a0600,0xb010e0c2f010202,0xf020c01090b0f01,0xd020d020f0f0230,0x2201010206060201,0xdf13d2df00d0122,0x122220101060601,0x122220101060601,0xe02010f01012f01,0x2d02020202020c02,0x2f020d0213022802,0xe0c020c0c024402,0xe0c0d0c0e0d0e0c,0x2f20f020f0e0c0e,0xf020d020d020f0f,0xd131313f30d0f02,0x130d2f0d2d2f2f28,0x3090309094a0303,0x94a31034a4a020b,0x4b034c034a4b0903,0x34a070306030603,0xb030b4d4a034a07,0x34b0302024b4a02,0x30703060306034b,0x4b4b310231314b07,0x24a0606024b024c,0x2d4b4b2d4b4e0707,0x7074b3106064b4b,0x7074b4f06064b4e,0x2064a07062d4e4e,0x431023104020b0b,0xd020d0402310f31,0x2300f020f0f0204,0xf2450f0c02310c45,0x202313102313102,0x2313102020b1131,0x24d022f020d024d,0x310d0202020c020b,0x310d0d313131f40d,0xd0c0b0b0c313131,0xb31310d31310b31,0x310b0b310c0b3131,0xd0b0d3d0d2f0d0c,0x320c310b0b2d0c0c,0xd00320d0d321f0d,0xd0432000d0d320d,0x40d0d0d3209090d,0xd0d32510d0d32ee,0x3209090d0d0d32f0,0x320d32f33a0d0d0d,0xd320d320d4d320d,0x33322d2d32312d32,0xd32353231325232,0x310d0d320d0d320d,0x320d320d0d0d32f4,0x3c0d0d0d320d320d,0xd0d0d0d0d0d0d0d,0x353131353133312d,0x43f353631312d35,0x373f3c3f04373d37,0x3c3f373d3c3f3f37,0x423d373e370d0d0d,0x3c3f1f3c3f423731,0x3c093f0931043f3c,0x3c3c3f513c3c3f04,0x3f09093c42433ff1,0x3f3c3f13433c4209,0x3f372d3f3c4d3f3c,0x373f373f373f2d37,0x3c313f31313f423f,0x423f423f3c3f3c3f,0x42313142313e312d,0x1f53423c31312d42,0x5151530401030808,0x904040153025303,0x801040a0a040409,0x5322092253010108,0x302530853082801,0x10540b024b4b0302,0x555531310b025302,0x31310d37370d0606,0x6312d2d0c07070c,0x26210c06532f3106,0xc06090c0c060808,0xc0613560c062d0c,0xf50c0c0c0c063056,0xc060e0c0c0c0c06,0x8262f0608060806,0x62d260c08260c06,0x26062606262d0626,0x2606060606062606,0x2656260c0c262d0c,0x606260c260c2656,0xc562d57572d560c,0x562f06062f0c0c0c,0xc2f0606560c560c,0xf0c]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_1 : List (List Nat) := [[w110,w144,w184,w203,w228,w242,w247],[w110,w144,w184,w203,w242,w247],[w110,w144,w184,w212,w228,w242,w247],[w110,w144,w184,w214,w228,w242],[w110,w144,w184,w215,w228,w240,w242],[w73,w110,w144,w184,w228,w242,w247],[w110,w117,w144,w184,w228,w242,w247],[w74,w110,w144,w184,w228,w242,w247],[w110,w120,w144,w184,w228,w242,w247],[w75,w110,w142,w144,w184,w228,w242,w247],[w75,w110,w144,w175,w184,w242,w247],[w18,w75,w110,w144,w184,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_1 : LevelN true n120_T 8 n120_d8_1 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 256 8 [0x40404040d0d0d0d,0x20011000000,0x4d0011000000,0x370937093751374d,0xd00000004040404,0xd00000000000200,0xd0d0d0d00000d00,0x40000000d0d0d0d,0x400000000000400,0x404040400000400,0x4040404,0xf6000000080000,0xc0000000b0000,0x11000000510000,0x909000000090000,0x4d1f0d0909090929,0x4d5200040909040d,0x909095251514d00,0xd0d00040d090409,0xd090d1f0d510d00,0x400090404090009,0x9040904090409,0x909000900f70051,0x8060809090909f8,0x602010608060806,0x806080401020651,0x15d010651060106,0x109090909012206,0x2d0b0102060b0602,0x5106062d013d2d3d,0x604010122220101,0x909090201040609,0x106090601090909,0x600010122220109,0x9090100060a010a,0x9010b010e0c5101,0x10606010c01090b,0x101510101222201,0x9090c21210c0109,0x13130c0e0e0c0909,0x90c4451514d1313,0x130c0c0c0c0c090c,0xe0c210c510c130c,0x909090909090c0e,0xe0c0e0c09090909,0x1313090e0c0e0e0c,0x808060806081313,0x928060906080809,0x608060806080608,0x909090906060606,0x21090c0609060c09,0x5f2d2d5f2d5e5e2d,0x908080851060651,0x9095f0909090909,0x290909090606095f,0x6131309090906f8,0x92a060e0c095f09,0x651060c06f92a09,0x5e5e5f0906080608,0x909095e0606515f,0x30d000003110003,0x40000020000,0x600030806000300,0x700030b070003fa,0x50304030d030d0c,0x6030a0003000003,0x403070307030603,0xd00000000040404,0xd07070d0d0606,0x606040004000000,0x600000407070404,0x70700000a0006,0x662070629610a,0xd000002000a0000,0x40404040d0d0d,0x4d374d0000000a00,0x3763376137,0x20000000d,0x400000004,0xa00000008000000,0xc0000000b000000,0x4040404,0xd0d0d0d0d0d0d0d,0x404000400000000,0x40404040404,0x2961000000000000,0x351040361646363,0x4020404030b0404,0x403040400030404,0x104034d04010004,0x803080c0104030b,0x403040305030403,0x703010306030103,0x404040404040403,0x707010106060104,0x104040404040401,0x101070701010606,0x101070701010606,0x602010165010128,0x806080901020609,0x806040608060406,0x14d01064d060106,0x10b060201012206,0x10806040102060b,0x10a060001040609,0xc0104040100060a,0x66040c010b010b01,0x601040a0a040466,0x4d04012222010106,0x6060401044d0404,0x601012222010104,0x6701012222010106,0x103026901680101,0x20402034d024d04,0x20210026a020201,0xd6b6b0d02020202,0x122220101080801,0x24a020203020302,0x406060202690202,0x204020a04040209,0x202696c0707021f,0x2d6d6d2d2d020606,0x4d0404040904044a,0x40400040d040404,0x404040400040404,0x44d040404510404,0x2d3a040404090404,0x404042d2d4d4d2d,0x404040404040404,0x9094d51514d0409,0x404040404040909,0x1f51512d04040409,0x404040409090909,0x404040404040404,0x904040404040404,0x404040909090928,0x404040404040404,0x404040404040404,0x404040404040404,0x409040404040404,0x43c0404044d0404,0x404510404040404,0x404090404044d04,0x2d374d372d2d4304,0x4d04090404040404,0x437093709375137,0x91f51512d040404,0x404040404090909,0x909092809040404,9]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_2 : List (List Nat) := [[w75,w110,w144,w184,w228,w240,w242],[w79,w110,w144,w184,w228,w242,w247],[w80,w110,w144,w175,w184,w242,w247],[w80,w110,w144,w184,w226,w242,w247],[w80,w110,w144,w184,w228,w240,w242],[w95,w110,w144,w184,w228,w242,w247],[w104,w110,w144,w184,w228,w242,w247],[w83,w110,w134,w144,w184,w228,w242,w247],[w83,w110,w144,w184,w223,w228,w242,w247],[w36,w83,w110,w144,w184,w228,w242,w247],[w56,w83,w110,w144,w184,w228,w242,w247],[w83,w110,w139,w144,w184,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_2 : LevelN true n120_T 8 n120_d8_2 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 512 7 [0x84dc0c030241206,0x20105a060b44206,0x1682606099685206,0xa80c2a370300c29,0x18100614018186c,0x200c2d0419c0c08,0x201206041685a06,0x200c08031681208,0x180c06140205006,0x168b409049680c06,0x1b05a2d36168de6f,0x168505a158180c2d,0x1b0b4092d168505a,0x168de5a048180c5a,0x24126f03018b46f,0x3088000609,0x60200000060d,0x8000000c0800,0x611000040000,0x2018010000c1601,0xc08030200c1003,0x180601018000600,0x1008030380c0203,0x40000000000804,0x40e07008040c06,0x40004000000000,0x40e07008040c06,0x1c0e01008180c01,0x4e001008a40201,0x340000000280000,0x68000000,0x240000,0x800000000000,0x11020000000,0x220000000a200,0xe80000000240000,0x68341a0d,0x100800000080000,0x4c224d089340804,0x4ce472,0x340804020340804,0x341a0d068341a0d,0x100000,0x1f600,0x100804020100875,0x1d8e4721484c0804,0x180006098000c13,0x100006000000c00,0xc11000000006,0x181000030180000,0xc00030000c00,0x100c04030200c08,0x80000030000006,0x200c06030180c00,0x100804020181006,0x180c0d000000000,0xd068341a0d,0x180c04000100000,0x4020100804,0x1d40000000000013,0x180c77148185213,0x184256060182613,0x24b42903030ac21,0x20105b141681206,0x1d454061504c1806,0x200c08030a40c0c,0x1680c0803020f006,0x4c0c082d8181006,0x2026060404c1008,0x1680c06030180c13,0x16cac562d968ac2b,0x180c563a9582656,0x16c265a2d0a4b62b,0x180c5a3a968265a,0x1d4ea5b099d4b679,0x4c261303018525b,0x10100402010f413,0x100804020080804,0x8080402010200b,0x10000402010080f,0x100800020100804,0x101004020101004,0x3008040202c0804,0x200804040201008,0x100804020100804,0x201008040201008,0x100804020100808,0x7c1008040200804,0x1008040207cf87c,0x100804020100804,0x100804020100808,0x200804020100804,0x8040201008,0x400000001000,0x80000000340000,0x20000000,4,0x8000000008,0x201800000001600,0x100804020201008,0x200000000200000,0x201008040201008,0x20100804,0x341a08040201000,0x100000000001a0d,0x100804020100800,0x804,0x201000000000008,0xc042f040201008,0x80608010200804,0x8040202010045d,0x280804048240802,0x2c160c01008080a,0xbc04030100c040c,0x8fa02010080402,0x40c06009f80437,0x8f8020081c0e01,0x2005e7f179f8fc02,0x2c167d0583c0481,0x1f00604048240802,0x2c16030402c105d,0x10140a02020f808,0x134180b058300402,0xc0403041f0044d,0x85e0217809f87c,0x1f5047c3e9f0047c,0x1f004023e1f0a251,0x3f9047c3e1f1fa82,0x4f87c088dcf837,0x1f00208031f00cff,0x42a073e01c8801,0x20040201808f851,0x7c0602010080408,0x804020100c0602,0x804111b808047c,0x40206030060300,0x80402178040e07,0x10041f012200402,0x10140a020101209,0x8180b058300402,0x80402010bc0402,0x85e023f008f802,0xc087c179f0f87c,0x101004040205a04,0x80603010b4062d,0xdc6e7d01008f87c,0x1c0201030180282,0x2c1602178bc0207,0x280804048240802,0x2c160c01008080a,0x1f0042f010bc040c,0x1f8fd02411f8f802,0x3010bd1630,0x8ba02018200408,0x100402010080000,0x140a00011188c,0x8180b058300402,0x8042f0100c0403,0x904023e0080402,0x1c020103018027d,0x86e02012080207,0x7f17a0a0602]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_3 : List (List Nat) := [[w59,w83,w110,w144,w184,w228,w242,w247],[w83,w110,w144,w175,w184,w228,w242,w247],[w83,w110,w144,w175,w184,w242,w247],[w18,w83,w110,w144,w184,w242,w247],[w42,w83,w110,w144,w184,w228,w242,w247],[w110,w134,w144,w184,w228,w240,w242],[w78,w110,w144,w184,w228,w242,w247],[w78,w144,w184,w228,w242,w247],[w110,w142,w184,w223,w228,w242,w247],[w110,w144,w175,w223,w242,w247],[w110,w144,w184,w218,w242,w247],[w110,w144,w184,w221,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_3 : LevelN true n120_T 8 n120_d8_3 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 512 7 [0x10083e8000600,0x1f4045d019f40008,0xdc10023e80e0803,0x8047e3e1f0fa37,0x1c0e01008180c01,0x8160b010bc5e01,0x281400022391c04,0x30160b060080400,0x8fc7d178085e02,0x23c607e3f0dc0437,0xc1a1f0f834a251,0x4180608828200000,0x24120400000105d,0x281439000011a04,0x13400001c828148d,0xc043a04824744d,0xe406080880a1107,0x1449a51268447211,0x40d04823e808fa02,0x1f0f8371b9f8227e,0x1c0e01008180c01,0x1f02237088dcf801,0x1f0f849088e47291,0x234a2511ca492211,0x34721f4687c720d,0xe6148d848e4008d,0x24f8091c8111a00,0xe91a4d268e40839,0xe47439049f01239,0xe616521c948727e,0xe49a393e0e4a452,0xe4a24d1c944724d,0x1fa1a7e86124727c,0x246047e3e3f4f87e,0x1f8f87c249f87239,0x2447239488442211,0xe47251249f0f849,0x244927c3e1f0f87c,0x10408371ca48f839,0xdc823d1b810823d,0x2086e113f0dc8237,0x1048237490442211,0x14482991b9f06e11,0x7c6e1f208f06e51,0xdc1241020dc7841,0xdc9a4d208108209,0x10c82091b8248243,0x1046e411b9046e41,0x1348251209348237,0x1f0fc37208dc8251,0x264fc4120a68fc7c,0x1f0824128a64f87c,0x10534993e1f0f87c,0x28000300105367c,0xc1400040001008,0x1f404020180c040a,0x248227c1b8dc047c,0x1c0e01008180c01,0x343e1f06a00a201,0x281400020241204,0x27012094e1989a00,0x1f0fc7c28944a24d,0x20b47c288dcf837,0x98185a040984e26,0x1684c092d0984c26,0x9818262d098de5a,0x304c2f130bc4c0c,0x168185a10830b40c,0x30b4292d030b413,0x168180c06168180c,0xbc18082d020180c,0x30b40c13024180c,0x9818262d098ac5a,0xb4b40c130304c0c,0x168185a2d0b4b45a,0x30b4092d024b40c,0x30de5a37968185a,0x8060b0580c120c,0xc04020200c160b,0x100402018241204,0xdc1403050dc0003,0x200608031740600,0xc16070600c9a06,0x2c064a010300e0b,0xc12022500c1602,0x1340409018240409,0x183e03268084003,0x3f0065103144064d,0xc16070580c1207,0x2c040b0102c0409,0x81606030081602,0xdc6e090482c0e07,0x241206030241209,0xdc0c060f8240e07,0x1860091b81c0e09,0x128160b250181207,0x809a1f048241209,0x2c124d289461c4d,0x128160905824120b,0x2c940b2502c940b,0x2412090582c160b,0x241209048241209,0x144a21f0482c1609,0x43c12090582c1220,0x440040204824160b,0x1a404690103c0402,0x8040b511a40402,0x81a021e808d269,0x30040b01144042f,0x1a40869011a40802,0x34040d02008d20f,0x308a020582c1604,0x340402011141802,0x34d26934c441a69,0x1a4d269349a4d20d,0x2cd20d0602c160c,0x20166934834d269,0x1a4180b12820d269,0x345e0d061a4160b,0x144180c0682c1a51,0x28c700d061a4160b,0x349b1206bd01a38,0x13412091c0e01209,0x24703804bf4a251,0xe1460d06836260d,0xe01a388883412a3,0x24700d1c0241aa3,0x4541a51068262809,0xe0120904834700d,0xe070091c0e01209,0x2470388b0247009,0x24080d0582c1a09,0x134004d100000809,0x24160b04bf8a251,0x341a00020341604,0x2c1a0b0682c1a00,0x24080404800160d,0x2c0809020240800,0x4000288001204,0x2c171704824000b,0x24a60b0594c1209,0x144a202008241209,0x134404d2e8040451,0x1445e5117934021f,0x24022211005fe01,0x2c16020082c120b,0x14c1653020040453,0x14ca60b0594c020b,0x40222110041601,0x80204048241204,0x41209048241209,0x240209048241209,0x1440001008884401,0x2c020028828020a,0x2c020e06144020b,0x418010482c1201,0x800251179445e1f,0x24a201008884401,0x2416090082c0318,0x1201]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_4 : List (List Nat) := [[w110,w144,w184,w221,w228,w247],[w110,w144,w184,w222,w228,w242],[w110,w144,w184,w223,w228,w240,w242],[w110,w115,w144,w184,w228,w242,w247],[w110,w144,w184,w192,w228,w242,w247],[w110,w144,w184,w192,w242,w247],[w110,w144,w184,w194,w228,w242,w247],[w36,w110,w144,w184,w228,w240,w242],[w110,w126,w144,w184,w228,w242,w247],[w110,w144,w154,w184,w228,w242,w247],[w56,w110,w144,w175,w242,w247],[w56,w110,w144,w184,w228,w240,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_4 : LevelN true n120_T 8 n120_d8_4 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 512 7 [0x2412092982c1653,0x809b19289449a09,0x24120b058243e4d,0x2ca60b2982c120b,0x2c160b0594c1653,0x24120904824120b,0x2c1609048241209,0x4681251101443e09,0x2c160904824160b,0x24120c0582c1809,0x4c180b058301209,0x110a2512684c2613,0x30180c05830160c,0x2c180b0602c180c,0x24180b05830160c,0x241209048241209,0x30160c058301209,0x4c260905830160e,0x301621058302613,0x20120904824122d,0x24100b0482c8809,0xac8c463743c1230,0xbc5e5106084420c,0x2c180c048301851,0x2c5a0c048841609,0x30184506084160c,0x2c180b288308a0c,0x2b81209060301851,0x301209048241316,0x241209048301209,0x24120b8b8a41209,0x2418090584c2609,0xa812091502c1c0c,0x460a20904830191b,0x2c4a0804824100b,0xbca20c231181809,0x8060b0582c8c2f,0x80602018080402,0x80602010240602,0xc0c030300c0403,0xc04020181c0607,0x100404018080402,0x80803010081603,0x602010280600,0xc04060400c0406,0x80e0b018080e1f,0x80402010081803,0x80c06010080402,0xdc120d0101c0e02,0x240c06048341237,0x180c0d0601c0e0c,0x470180c0381c1a37,0x80402030240e06,0x4020100802,0x10023a00,0x2000800000,0x81202800085e02,0x10080406810080c,0x400068000000,0x8000d000000000,0x81a02068080000,0x10000000034040d,0x800,0x100800000100004,0x804020100804,0x1000000000000,0x2c0000004780000,0x60000000,0x2000000002f,0x301800000001200,0x8040c048241229,0x802048100402,0x404042f01000051f,0x241204060081202,0x40d0003c0802,0x81802078081e02,0x120402024000c,0x101204048101204,0x240120000bc000c,0x241209908301800,0x24040201008040c,0x85e2f010041202,0x34041f0107c0202,0x884401008085e01,0x100209010240401,0x8160101008100f,0x81e0200834040d,0x40222110040202,0x2c0204048241204,0x41a0904824120d,0x880209008241209,0x4142f000040222,0x40402008001a0a,0x30020b0082c020c,0x884401008345e01,0x41201008bc0201,0x9818268e0981026,0x24180c060304c08,0x982613061581826,0x304d2114830ac0c,0x98180c06098180c,0xbc180813020180c,0x9818261309c4c26,0x1584ca8130244c09,0x985e26060981826,0x30180c060304c2f,0xa0ac262b0304c09,0x98180c130301826,0x24ac2f06098180c,0x30180c2b0241209,0x30ac0904824120c,0x305e56179581856,0xc04040200c120c,0xc08040182c040b,0xc0403020100602,0x1c0607018180606,0x2c160b018080403,0x81203020100403,0x280600020100602,0xc60060000c140a,0xb40e2d018200c08,0x2c5a070580c1c0c,0x8620b020300609,0x80802058100831,0x2c0e070102c0c06,0x10082d020105a04,0xc40e07020c40c06,0x1c0e04050180c04,0x196207030b4420a,0xb404015902c16b2,0x1a4082d008085b22,0x4080a050100869,0x44422008045e2f,0x404b20582c0401,0x10d2693482c080b,0x2c1601020281604,0x444220082c02b2,0x101201041a40801,0x28020a050000204,0x300204020040004,0x101801058041601,0x10020416810082d,0x884401008100869,0x880201020280201,0x2d00201168040222,0x24702d020b40801,0x1026042e0100809,0x107004168105a04,0x48c080d1c0e01a38,0x2960434450d00834,0x35460d022947038,0x34700d1c0340924,0x494088a020e01a38,0xe24ca5528107004,0xb442082d2957238,0x24120b04084425a,0x4cb4212d030185a,0x84185a16968265a,0x84b40c060a8b42a,0x305a2104168102f,0x16812092d030160b,0x84420c2d1bcde5a,0x30b430178bc600c,0x2cb40906030120b,0x30180c06030b40c,0x498502d2d02c180b,0x24b42d2d0b4b45a,0x168125a04968185a,0x1bcb46f2d030b46f,0x2c160b]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_5 : List (List Nat) := [[w110,w139,w144,w175,w184,w242,w247],[w110,w139,w144,w184,w228,w240,w242],[w110,w128,w144,w184,w228,w242,w247],[w110,w144,w148,w184,w228,w242,w247],[w59,w110,w144,w184,w228,w240,w242],[w110,w144,w168,w184,w228,w242,w247],[w57,w110,w144,w184,w228,w242,w247],[w60,w110,w144,w184,w228,w242,w247],[w110,w142,w144,w175,w184,w242,w247],[w18,w110,w142,w144,w184,w242,w247],[w110,w142,w144,w183,w184,w228,w247],[w110,w131,w144,w184,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_5 : LevelN true n120_T 8 n120_d8_5 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 512 7 [0x9a00100000000,0x32190c86400,0xc80804020100000,0xd4648c1940c6433,0x340000,0x1200,0x1204000000000,0x20020000000,0x400000000a200,0xe80000000240000,0x340000,0x104004068100800,0x34640d190100804,0x100000068c81a32,0,0x100804020100800,0xd9188c168d40804,0x204cae13020b635,0x1684c2613098185b,0x16c4c132d9684c2d,0x985e26060981826,0x168185b060304c2f,0x30b62d2d030b609,0x30b60c06030b613,0x16c100c0616c180c,0x985a0c2d0bc1808,0x304c1306158b40c,0x98182606098185b,0x168b42d2d8304c0c,0x168185a06168b613,0x30b60c2d8bcb42f,0x3c180c1796c5e5b,0x81603010000003,0xc040302010060b,0x602018000004,0x1e08030300c6006,0x804570181c0657,0x1004030582c1603,0x1006091e8240604,0xc04020500c0000,0x200c08018c00c00,0xc1c0c1801cba03,0x300609058c00e0b,0x81e010401604,0x2c0c0601000040d,0x103c000581c0e02,0xf40c06020003c04,0x180c002b81c0e04,0xc0ae370381c0037,0x2c160d032ec0e06,0x8612893808020d,0x83d1e810ba01,0x45e2f00800d66b,0x2c0401008884401,0x2c080b008081a0b,0x341a00020781a10,0x2c020d0582c0200,0xf40801008884401,0x204020240209,0x4000005004102f,0x41601060040000,0x10081e00030020b,0x10082f02004001e,0x201110880201,0x88440100800002f,0x57e0100af80201,0x84425b18084105b,0x168425b0984cac08,0x30b6282d024b609,0xa8b62a09830b60c,0x16c102f1096c180c,0x158160b2b2f84208,0x4c265b2d0b45a5a,0xbc600c0984c185b,0xa0ac2105968602f,0x30ac132b030b65a,0x2cac0c2b030ac13,0x4cb45a1496c1656,0xbcb40c2d04cb45b,0x16c185b0996c5a5a,0x8160b0584cb62f,0x806020100c0402,0xc0403010080403,0xc0406018080602,0x1c1e03039740606,0xc1e02010080602,0x80402010080602,0x804020100a2002,0x80406030080402,0x240604010080e07,0xc00020200c0402,0x80c0001808040a,0x1c1603010181003,0x3006020382c0602,0x8c1b2a1b8de520d,0x300e07060b40c06,0x1c0e0d1b8180c0d,0x181e070308c180c,0x100804168100804,0x101604020100802,0x10080f010100804,0x100804020000804,0x101004020100004,0x2c0804020b40804,0x80402060100804,0x100804020100802,0x96a02178080804,0x100804020300469,0x100804020100404,0x30040f0103c0404,0x125604020101802,0x100804020100804,0x100804020b40804,0x100804020100804,0x301e69348b41804,0x960000000,0xd000000002,0x800000000400,0x100000,0x400000000200000,0x58000000,0x10080201008040c,0x80000000000804,0x30040f012f8042f,0x804020100804,0x340400010000000,0x1a02068081a02,0x100800020000000,0x804020100804,0x20000000000,0x3c1e0f148300000,0x134652919034640c,0x786432068c81a32,0x1a4640d190346432,0xc92232198c85a32,0xc81a0d190d46469,0x1a0d190341a00,0xc81209068340832,0x341b2b020341a0d,0x34640906834641f,0x34640d068c8740d,0xca226906834640d,0xc8a20d068341a0d,0x34640d190341a0d,0x341a0d068f01a0d,0x1a45a51068341a0d,0xd4d2691a9a45a33,0xfc6a36349a45a35,0xf478041f8fcd63d,0xf4783f1e0fc083c,0x1ac1a0d068f07e3c,0x108d269210f47c3e,0xfc9a3f950fc783f,0xfc3c3f1f8f07e3c,0xfc7c3f168fcd23f,0xf07e421f9a47e9a,0x247e09348107e3c,0x10c7e1f1e0f0083c,0xfc8642048fc1242,0xf0783c348fcd269,0x1087e3c1e0f07e51,0xb47c6916944843f,0xb48442349a48469,0x154aa01210f0d269,0x1543e552a94caa01,0x154d26d00954a201,0x88026d2aa1cda6d,0x40253299540222,0x2c0209008241253,0x1b412010494cd201,0x4026d00b040253,0x154a20b298040201,0x154d2693682c0253,0x4da55609b4da69,0x5842f368044422,0x40201009b4026d,0x4da2d369b45a6d,0x44422008044422,0x2c06080102c1603,0xc3e020182c1002,0xc04030107c0602,0x1c5e030300c5e06,0xc04080100c0e03,0x80610058bc1608,0xc122f0480c082f,0x286e0a018006e04,0x181003078180003,0x38182f038080602,0xc120b1781c1603,0x2c5e020802c040c,0x180c02058081602,0x783e0b0381c040b,0x180c2f0f8786e37,0x185e210381c422f,0xbc6e07038846e06,0x61781c0c2f]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_6 : List (List Nat) := [[w110,w144,w175,w184,w209,w228,w242,w247],[w110,w144,w184,w209,w228,w242,w247],[w110,w144,w174,w184,w228,w242,w247],[w48,w110,w144,w175,w184,w228,w242,w247],[w48,w110,w144,w184,w228,w242,w247],[w110,w144,w175,w184,w226,w242,w247],[w110,w144,w175,w184,w228,w240,w242],[w110,w144,w175,w184,w209,w242,w247],[w73,w110,w144,w175,w184,w242,w247],[w110,w133,w144,w175,w184,w242,w247],[w38,w110,w144,w175,w184,w242,w247],[w110,w144,w174,w175,w184,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_6 : LevelN true n120_T 8 n120_d8_6 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 512 7 [0xc9a00000001a0d,0x20100000,0x50280000,0x341a002f17a0e11,0x341a0d068101a00,0x800000341a00,0x180c0000000044d,0x10085e0381c012d,0x440004000100804,0x28000a000000000,0x4b8000000028000a,0x24263a14c18a251,0x14001d02412c7,0x31c520a00028000a,0x10061f2687c060d,0x60401a900604,0x1341403001340000,0xc0c03088180003,0x1780607019780f08,0xc040d020354804,0x34000b0f808060b,0x343e0603034000d,0x240604021780e07,0x118e00012900803,0x2900c06020002204,0xa4005201c0e04,0xc044d050280609,0x200c0801cbc0c00,0xc1c0c9801cba03,0x30060905b1c0e0b,0x220a0301a6200,0x4c8bc110501c0e49,0x341a0d0331c0e06,0x8013300000020d,0x804020100001,0x1440200000001400,0x40222110040251,0x202000340000,0x20100804,0x880201068340200,0x4000000222,0x40001660000200,0xc00800020b,0x100801000100000,0x201110880201,0x88440100800000a,0x59a01008a40201,0x341a0d26c1a684d,0x10080404000a20d,0x28000a000000004,0x28000a,0x4b4003a048247400,0xa0500000ce,0x340004068001a0d,0x2000000d,0x40000001440001,0x800020044422,0x201000cf,0x28000a00000000a,0x4d40401660a41400,0x80202671740336,0x4040d05804161f,0x10080900820b204,0x280208288280001,0x1048012200,0x41601058041801,0x164080d0f87c1a0c,0x14cf050000859,0x8802012894402fb,0x80d2c8100222,0x41a51008001a0d,0x119800008884401,0x10b204008019e04,0x40222110040204,0x4a200001441400,0x52201008884401,0x341a0d068059801,0x100000004c40000,0x4dc0000000100804,0x144a211000009a00,0x1369b4c2691,0x10080d020100000,0x34000d000000004,0x341a0d068340000,0x800000341a0d,0x9000000000,0x200000000000000,0,0x4000000000,0x100800004e00004,0x804020100804,0x1200000001400,0x34da629098e80000,0x16cac2b1595826d7,0xa4b60814cc85208,0x1bc525b2d024125a,0x4c74292d84cde13,0x16d2251289e07413,0x84b60c2b084ac0c,0x16c505a2b2b8125a,0xa4b6132b04cac2d,0x158a2561d1582656,0x24125b0984cb42b,0xe8545b1504c185b,0x20b608288a4b60c,0x4cb413049692229,0x168125a0496c2613,0xe8b6092d024b43a,0x16c746f0996c266f,0x4cde512d84cde29,0x1343e1f068241209,0x1349a00268001a1f,0x1148a4020100000,0x148a44d000000004,0x291482926c2ca44d,0x10000d068005229,0x341b230203624a4,0x343e1f068343e1f,0x7c1aa40687c1a1f,0x9a4d268442204,0x124013b9d0012b39,0x2900804248a400a4,0x2900809520100809,0x4f14804520114804,0x42a7c514a9452b3d,0x29012a4a00ea7e29,0x504523a1482412c7,0x31c000014b1d48a4,0x68000000,0x10000000000000d,0x51000000011,0x1200000028400,0x341a0d068e80000,0x9a00000000000,0x134a44d020100804,0x29391c89a52,0x10080d020100000,0x341a0d068341a04,0x4000001a0d,0xa18000000,0x100804020a40000,0x1c85229020100804,0x5100000000a5c472,0xa400268028a00,0x32190c86400,0xc80804020100000,0xd4648c194306433,0x340000,0x1440000000800800,0xa30000000,0x241200,0x68028e3a,0x44c080d020100000,0xc81a32020100804,0xd19034640d,4,0x100804020100000,0x231182d1a8100804,0xc83e32068c86a36,0x34000000134640d,0x241a0d020101a0d,0x170080d020346409,0x341a32288341a32,0x34640906834641f,0xc8641f190c8740d,0x38c080019034000d,0xca1a32198c80832,0x341a00000d464e3,0x341a04020001a00,0x346524020340832,0x341a320f834640d,0x780d020d81a32,0x34000d00034000d,0x11c60471811c604,0xd46ce3718b46a35,0x68341a0d,0x1340148,0x100804000000139,0x34c5291289452804,0x1a000000052d3,13,0x340804020340804,0x341a0d068341a0d,0x4e00800000000000,0x240000003300000,0x1000001d0000000,0x1440000,0x100804000000000,0xa45204020100804,0x28b91a6d3]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_7 : List (List Nat) := [[w48,w110,w144,w175,w184,w242,w247],[w110,w144,w175,w183,w184,w242,w247],[w110,w144,w175,w184,w240,w242],[w18,w110,w144,w183,w184,w242,w247],[w18,w110,w144,w184,w240,w242],[w110,w119,w144,w184,w228,w242,w247],[w110,w144,w184,w189,w228,w242,w247],[w42,w110,w144,w184,w228,w240,w242],[w110,w144,w184,w213,w228,w242,w247],[w43,w110,w144,w184,w228,w242,w247],[w110,w121,w144,w184,w228,w242,w247],[w110,w144,w177,w184,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_7 : LevelN true n120_T 8 n120_d8_7 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 512 7 [0x24e154ba55249a93,0x7c3e1f0f8341a4d,0x100851289441a0d,0x804049641259,0x16412591d0a40000,0x343e1f068e85209,0x12860049cee7400,0x244a25149810b259,0x341a0014964b229,0x494080d8a9640800,0x34b20d0f834a20d,0x144000067b3c081f,0xb200288000051,0x16408042c8100829,0x16522292c810b204,0xb49a1f169459859,0x100804020100804,0x100804021440851,0x144a251020240804,0x100809048241251,0x10a204020100804,0x10120402010080d,0x144a251169440804,0x809048241251,0x100804000100804,0x100804020100804,0x100804020100804,0x100804048100804,0x10083a020100809,0x100804020100809,0x241209288240804,0x504522d1389c5a09,0xe85009048a05249,0x244a251248e89249,0x458122d148b44e2d,0xe85a2d1d4985a09,0x4c261313944a22d,0x144a2291d0a4523a,0x24a23a168247491,0x100809048241251,0x100804020100804,0x100804020100804,0x100804020100804,0x100804020100804,0x10082d2687c5a04,0x10080428810a204,0x144a251288100804,0x100804048241209,0x100804020f00851,0x144a251169440804,0x100809048241251,0x100804048100804,0x100843020100809,0x100804020100809,0x241209288240804,0x4c26130984c2609,0x5826130984c2613,0x4c26132184c2643,0x24502d1389c5a13,0x1e086130990c5009,0xb4120916a68a251,0x144a22d2184c2643,0x24a243098248627,0x609048241251,0x34064d018341a00,0x60a050280604,0xc0c00018280600,0x3406070181c0606,0x8060b0502c0602,0xc140a0500c0804,0x8140a018000004,0x181003268180003,0x2c060c038280608,0x3414040600c1607,0x181a00068340004,0x1207038343e06,0x18080005010080a,0x1407038101406,0x280e07000280c06,0x340c090381a9809,0x10140a020349a1f,0x4040a288280401,0x144020005028000a,0x100222110040251,0x2c1402008101a0a,0x341a0005804040d,0x41a0d288340200,0x280801008884401,0x28000a00810080a,0x281401000280804,0x44422008280204,0x1401040280001,0x41801000000200,0x20c0082c020b,0x88440100800000a,0x41201009440201,0x1bc125ba61bc105b,0x24b6212b030b608,0x24b609049681856,0x16c546f0616c2c13,0x20de092d830de2a,0xb45a56289bc105b,0x1bcb65a04824b456,0x145381309a70b66f,0x15812092d144a251,0x158b6562b16c5a5a,0x144ac512b270ac13,0x4c125a04968125b,0x168125a4e168125a,0x1bcb66f2d9bcb609,0xc100904824de5b,0xc1003020100608,0x200604020100604,0x1440606019440c03,0x20100040181c0607,0x8060b01808a204,0x144080a050101651,0x7c0e07141440c06,0x2008030480c0804,0x10a204021440802,0x1c0e04400180c04,0x28140a018000880,0x181003048180003,0x381851038240602,0xc120b2881c1603,0x1c080a03018080c,0x1440e06289441407,0xa000000006,0x1a00000000400,0x100000000080000,0x20000000,0x40000000,0xb00000000a,0x101a0d068341800,0x100804,0x39dcee628944a251,0x40201008e6,0x341a0d068340000,0x341a0d,0x100804020100004,0x100804,0x3980000000001400,0x2406e628b9dce51,0xb40608018b41009,0x200609040240608,0x18064d0300c1003,0x240e090181cba03,0x2c9a0b018085a03,0x241003020200403,0x2806001b8100609,0xc9a060000c1437,0x300e04018080c08,0x2418030581c1603,0xf46e37168241209,0x1c0e090f0180c2d,0x2412371b8241209,0x1c0e09048180c09,0x1c1237030187a09,0x240e06338246e07,0xd068341a06,0x100000010029a00,0x33c0000000100804,0x144a24d000009a00,0x9048241291,0x100000010001a00,0x340000000100804,0x341a0d000001a00,0xd068341a0d,0x800000000800,0x1000000000000,0x2c0000003300000,0x60000000,0x100800000100004,0x804020100804,0x2440000001440000,0x48000000,0x241209048a41209]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8_8 : List (List Nat) := [[w110,w144,w177,w184,w242,w247],[w110,w144,w184,w226,w228,w234,w242,w247],[w110,w144,w184,w228,w234,w242,w247],[w19,w110,w144,w184,w228,w242,w247],[w110,w144,w184,w228,w240,w242,w244],[w4,w110,w144,w184,w228,w240,w242],[w110,w144,w184,w228,w240,w242,w245],[w5,w110,w144,w184,w228,w240,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l8_8 : LevelN true n120_T 8 n120_d8_8 :=
  levelStep_fast (nl := 101) (nx := n120_x7) (hintWords 512 7 [0x1369c00069343e0d,0x1449a04048240800,0x1209048252251,0x101a09020001a0d,0x34120d0f834a20d,0x240800020240009,0x120048800a200,0x240809020240809,0x241209488241204,0x40608000040009,0x40000030180000,0x1a0d000040201,0x100800068341a0d,0x100804020100000,0xdc0002040000c06,0x1800007401c0e00,0x180000000180013,0xa40208040040006,0x43422748882601,0x10060801821d229,0x2006000000c1003,0x440c000000c0003,0x1c06072e80c0c03,0x3400040687c0803,0xc160301034000d,0x7c0c060682c3e02,0x126e007401c0e0d,0x240604020002204,0x180c04048f40803,0xe80381c083d,0x4080000c1403,0xdc0e07000dc0c06,0xc04060400c2606,0x2c060e0653c0e0a,0x3a018030482dd207,0x1008067481c0ceb,0x100404020107a04,0x100810058100804,0x78080804,0x100804020000800,0x100804000001204,0x100813020100808,0x341804020101604,0x100804020343e1f,0x3500800020280800,0x359a6d36b268a251,0x100800020100804,0x34c1a1f069441a00,0x12700002001ac0d,0x100804000000804,0x100804020f40804,0x804000280800,0x34da6286b0100004,0xb4180c06031acec,0x4c2613098b45a2d,0xa8182a06030180c,0xa81808060a8542a,0x30180c06030100c,0x30180c06030180c,0x30180c06030180c,0x30180c15030180c,0x3026130984c5a13,0xa8542a15030180c,0x30540c15030180c,0xa8540c06030180c,0x30540c06030542a,0x30160c06030182a,0x30100c06030180c,0x844c0813020182a,0x301826040981826,0x301826048301826,0x304c132b0304c21,0x304c0c060302656,0x98540c04098100c,0xb44c2d130984c26,0x9818262b0982626,0x304c2a130a84c0c,0x98ac262b0981826,0x98180c06030180c,0xb4ac2a06098180c,0x30180c2b04c2613,0xa8542a15030540c,0x1585456061581856,0x84420c15030182a,0x4c260904824120c,0xa8182a150302613,0xa85408150a8542a,0x30120c140a8102a,0x3018130604c1809,0x30540c15030180c,0x84540c060a8540c,0x301209048241209,0xa8180c150a8180e,0x30182a150a8542a,0xa8540c150a8180c,0xaaa02a098a8542a,0x4c5413150a8542a,0xa8542a150a8542a,0x20542a15020542a,0xa8545a168a8105a,0x544422a15030b408,0x16aa40c15030545a,0x168265a15168180c,0x168542a1504cb42a,0xa854082d020542a,0x24125a06084420c,0x38185a379bcb45a,0xa8542a060a8542a,0x1bcb45a06024b42a,0xa8180c07030b40c,0xb4b42a060a8180c,0xa8185a2d04cb45a,0xa8545a06038182a,0x30b46f2d0a8545a,0xa8542a37968de5a]) n120_cfg n120_l7 n120_len7 rfl (by decide +kernel)
def n120_d8 : List (List Nat) := (((n120_d8_0 ++ n120_d8_1) ++ (n120_d8_2 ++ n120_d8_3)) ++ ((n120_d8_4 ++ n120_d8_5) ++ (n120_d8_6 ++ (n120_d8_7 ++ n120_d8_8))))
theorem n120_l8 : LevelN true n120_T 8 n120_d8 := (LevelN_append (LevelN_append (LevelN_append n120_l8_0 n120_l8_1) (LevelN_append n120_l8_2 n120_l8_3)) (LevelN_append (LevelN_append n120_l8_4 n120_l8_5) (LevelN_append n120_l8_6 (LevelN_append n120_l8_7 n120_l8_8))))
def n120_x8 := toC16 n120_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len8 : 104 = n120_d8.length := by decide +kernel
def n120_d9_0 : List (List Nat) := [[w110,w144,w169,w184,w228,w242,w247],[w69,w110,w144,w184,w228,w242,w247],[w110,w144,w184,w215,w228,w242,w247],[w75,w110,w144,w184,w228,w242,w247],[w80,w110,w144,w184,w228,w242,w247],[w83,w110,w144,w184,w228,w242,w247],[w110,w134,w144,w184,w228,w242,w247],[w110,w144,w184,w223,w228,w242,w247],[w36,w110,w144,w184,w228,w242,w247],[w56,w110,w144,w184,w228,w242,w247],[w110,w139,w144,w184,w228,w242,w247],[w59,w110,w144,w184,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l9_0 : LevelN true n120_T 9 n120_d9_0 :=
  levelStep_fast (nl := 104) (nx := n120_x8) (hintWords 512 7 [0x3c04100103c2202,0x7c041e0103c1e02,0x83a020f8084002,0x4004210102c041d,0x2c3c020802c0410,0x81602058081602,0x78040b0102c040b,0x8200b04808120b,0x4016130104c1620,0x2c4a020802ddc02,0x240409058380410,0x783e1f0f07c1c0b,0x2c421e0f8783e1f,0x84401f1007c420b,0x2c16ef10884160b,0x3c041007808422e,0x2404090783c040f,0x8260d07809e00f,0x941e0f013c41a0f,0x301c027903c1e02,0x3c180901070120f,0x81e0207809e60e,0x74042d0e8081e11,0xbc040d0108004f4,0x81802078083a02,0x34040f07809ea0f,0x81e02078081a02,0xf45af606830040c,0x305a2f17be01af7,0x801a2f068301e0f,0x3df20c060341e0d,0xb49a1e168301e0f,0x241209048242209,0xf49a11268242409,0x2412090e944a24d,0x3c1209048241209,0xb42009048241209,0x78a251168f45a3d,0x241209048241209,0x241209048241209,0x241209048241209,0x2412097dbe81209,0x3f01209049702609,0x241209128241209,0x24120904bf41c09,0x144a23d070243809,0x3f81209048241211,0x241209048241209,0x1342004081341e04,0x11fe0408844080f,0x40409000204c0813,0x12044d128104a4d,0x389a0902024120e,0x11e81d2687c3a4d,0x101211048241211,0x749a1d26810140a,0x24120414024124d,0x7e0604050280804,0x103e09048a03e67,0x240804828100904,0x101204048101204,0x28080a02028080a,0x4c5012048260c28,0x200d078002613,0x2408ff0003c1a10,0x442200088101200,0x444a00088460e00,0x240009148380011,0x101a1f0f8341c13,0x4c2611000107a3d,0x4422110884ce213,0x343e04098442213,0x7c1a00068340004,0x260d0f8343e0d,0xf40800088100908,0x26041e8107a04,0x1100011098002709,0x1ee14130884c0013,0x17428250404cf67b,0x3c10102e840100f,0x20125d04822025d,0x4cba130441cbb0b,0x38ba11088221808,0x201c08049741208,0x74101d04074101d,0x202208088202208,0x2088082e9741025,0x46231087c3a1a44,0x1104a08040962411,0x442314899102a15,0x1104a08040962d15,0x441008129102a15,0x204a44088542244,0x78040f020202a15,0x80402078103c02,0x280804010240802,0xa1a02178080802,0x101209010300409,0x10260407810200f,0x781e0f02078080f,0x301c040f03c1e04,0x3c120e060240809,0x34080f020240409,0x81e02078080802,0x10081e02030040c,0x10120404810081e,0x28080a020300809,0x262e0c060101404,0x2c200b078301e09,0x24120904825ea0f,0x241609058741211,0x134404d8c8263009,0x2c130e289449a1f,0x24120907824120b,0x801e090802c120b,0x2e340f0802c1e0b,0x2c160905840160f,0x24120904824120b,0x241209048263620,0x2c1609048241209,0x24171c100241209,0x24120b2e04c1209,0x24120905c7a3a09,0x38120b0482c4a25,0x70120905824171f,0x2440512887c1c0b,0x2c172004824160b,0xa4202048081209,0x241e09010440409,0x4c120d048081209,0x48e440906824045c,0x241202128241202,0x240409060380524,0x8041e010081c0c,0x80040901024040f,0xa1e02178081a02,0x241209010300409,0x81a0f010241e09,0x3c040f078083c0d,0x24180206024041e,0x241a0904824120d,0x301209060241209,0x34120d100345e0d,0x30120904c94180c,0xb42004930b42004,0x3c1e04048241611,0x102604098102004,0x400825168400820,0x10120b070124e2d,0x3c160b078381609,0x281404020241204,0x2c4310182d46004,0x24120b07810420b,0x3c080a05810120f,0x2c160b0582c1e0b,0x780804940803c04,0x101204048103c04,0x28080a02024080b,0x2e5221050101604,0x80040f00085740b,0x80402078004002,0x4c0004010b40802,0xa2202178080002,0x1e0f01030040f,0x80080900024080f,0x801e0f000401e00,0x301c001003c1e00,0x3c080e060240009,0x4c1e0d0203c0420,0x81e02078001e02,0x4a8000c01030040f,0x105e04000800804,0xbc000c0203c082d,0x301800078002600,0x40000c0783c1f2b,0x342210080025810,0x1204080002613,0x1e0f000780809,0x4b42010000942010,0x2c12000482c1c00,0xf4080d0582c1a0e,0xc0001309800083d,0x4c160b09c4860be,0x81e068401604,0x34260f0684c1a0f,0x2c1a0b0682c1a0b,0x10001e020103c00,0x4c080b020f4083d,0x1600098002600,0x4d800b05cb82613]) n120_cfg n120_l8 n120_len8 rfl (by decide +kernel)
def n120_d9_1 : List (List Nat) := [[w110,w142,w144,w184,w228,w242,w247],[w63,w110,w144,w184,w228,w242,w247],[w110,w144,w175,w184,w228,w242,w247],[w110,w144,w175,w184,w242,w247],[w18,w110,w144,w184,w242,w247],[w42,w110,w144,w184,w228,w242,w247],[w110,w144,w183,w184,w228,w242,w247],[w46,w110,w144,w184,w228,w242,w247],[w110,w144,w184,w226,w228,w242,w247],[w110,w144,w184,w228,w240,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l9_1 : LevelN true n120_T 9 n120_d9_1 :=
  levelStep_fast (nl := 104) (nx := n120_x8) (hintWords 512 7 [0x82202978081e02,0x944020103c040f,0x84002818085a02,0x3c0425010bc040d,0x3c040f078081802,0xa600f04808120f,0x4c41a0f0104c1a0f,0x24180e010401e0f,0x4681e02070301202,0x34040d0103c1e02,0x3c1e0f010941e0f,0xb6640d060081802,0xbc5f3412836663d,0x34180f078305a25,0x301a0f068801a2f,0x2c180f0783c4a0c,0x445e1005cd45e10,0x245e1005840200b,0xbc200b0f0bc120b,0x3c1e201784c1613,0x24160905838160f,0x40160b6183c1c0b,0x803e1f180783e0f,0x844a2f178c03e30,0x3c200b07884160b,0x3c160f0583c161e,0x2d880f07840160f,0x7c3e1e0f82c160b,0x843c2f1787c3e1e,0x805e2f0f884160b,0x2c4a211082c1621,0x343e1f068bd8a0b,0x22119bcd82200,0x14800040482408ff,0x46100029028b80a,0x4c120909c4c2291,0x1e0d080341e00,0x80080d100240810,0xb80d0f0365400,0x241a1f0687c1a1e,0x24001309810260d,0x94002548ce00009,0x1209070027539,0x102609020382609,0x24080900170265c,0x1204048101204,0x170149100244153b,0x281200048282c00,0x4c2c0904cf02616,0x14a7a527b0783c52,0x244a50404824a53e,0x4fc2c090485a2852,0x2636090f07a801e,0x583c910f4ca501e,0x5042e5c2e0781209,0x5812090b5092291,0x24120904a441343,0x582c0904d102c09,0x1703c130884c2213,0x4c2c5c2e1704013,0x4c120909970269a,0x2412117b8783c11,0x24271508a682305,0x4cc3c09048782609,0x4c120909879341e,0x24120904a681345,0x4c2e0904d182609,0x281200a38281200,0x240010068240011,0x240009048101e0d,0x4a0a048002c16,0x24140e005201409,0x1343e0d070281200,0x28000404824080d,0x262c5128934000a,0x341209020241209,0x34000d068003c04,0x241a090687c1a51,0x4c1204048101200,0x101204048101204,0x28000a000280009,0x241209a48241400,0x4408f80f87dca09,0x120204089469451,0x10140a020101209,0x24122812944a2e5,0x3ca2102883c0828,0x100809048102004,0x144a33412810140a,0x103e09048a03e25,0x1026049c0103225,0x10120904d2c0813,0x38a20902024120e,0x240945020128604,0x101209128104a09,0x28080a020240809,0x244a28050101404,0x5301209049443009,0x241209088241209,0x24120f048241210,0x1702609048241209,0x269d4d048241209,0x241209070243009,0xb49a1e168381209,0x1359e4d048241209,0x241225289449a3d,0xb41209048241209,0x78a251168f45a3d,0x241209048241209,0x241209048241209,0x241209048941209,0x24120912944a23d,0x241209048941209,0xf47a040687c3e0d,0x442350a78440004,0x265c098020e00,0x682625088942309,0x80d0f8102611,0x40000f068401a0f,0x343e0d000341a00,0x4e000130687c1a1f,0x1200a88101204,0xf408002e010093b,0x26041e8107a04,0x3800130984c3625,0x4c1c13048001229,0x2613128004a13,0x6834250984c0013,0x111f24477910261a,0x42826132241888fe,0x1104a4407110880e,0x4e572992c822e25,0x941d53a903a5c13,0x4c27449e0944a25,0x941d55aa03a9346,0x382613070944a25,0x70381c098942625]) n120_cfg n120_l8 n120_len8 rfl (by decide +kernel)
def n120_d9 : List (List Nat) := (n120_d9_0 ++ n120_d9_1)
theorem n120_l9 : LevelN true n120_T 9 n120_d9 := (LevelN_append n120_l9_0 n120_l9_1)
def n120_x9 := toC16 n120_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len9 : 22 = n120_d9.length := by decide +kernel
def n120_d10_0 : List (List Nat) := [[w110,w144,w184,w228,w242,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l10_0 : LevelN true n120_T 10 n120_d10_0 :=
  levelStep_fast (nl := 22) (nx := n120_x9) (hintWords 512 7 [0x75e01d77875dc1d,0x943af20e9703af1,0x3d0381c0e071e61d,0x3e4b85c7c3ddecf5,0x70381c7d8944afa,0x3fdfc5c2e3f5f81c,0x70381c808944b00,0x70385c12896041c,0x70381c81870381c,28]) n120_cfg n120_l9 n120_len9 rfl (by decide +kernel)
def n120_d10 : List (List Nat) := n120_d10_0
theorem n120_l10 : LevelN true n120_T 10 n120_d10 := n120_l10_0
def n120_x10 := toC16 n120_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len10 : 1 = n120_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_L : LowN true n120_R n120_T 11 :=
  lowSearch n120_B n120_l10 (by decide +kernel)


def raw : Nat := 16357926346005612375
def wit : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n120_T) (V := 13) (p0 := 0) (p1 := 3) (p2 := 19) (p3 := 51)
    (by decide +kernel) (by decide +kernel) n120_B n120_L h hlt

end PEqualNP.Outside.V_meta_127778__k13

theorem PEqualNP.Outside.V_meta_127778__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16357926346005612375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16357926346005612375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127778__k13.upper, PEqualNP.Outside.V_meta_127778__k13.lower⟩
