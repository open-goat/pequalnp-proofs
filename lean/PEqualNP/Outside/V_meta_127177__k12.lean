import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127177__k12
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

theorem levelZero {T : Nat} {l : List (List Nat)}
    (h : l.all (fun s => decide (W T ∉ (s.map W).toFinset)) = true) : LevelN true T 0 l := by
  intro s hs k hk run
  have eq : k = 0 := by omega
  subst k
  have hmem : W T ∈ (s.map W).toFinset := run.1.symm ▸ Finset.mem_singleton_self _
  have hnot : W T ∉ (s.map W).toFinset := of_decide_eq_true (List.all_eq_true.mp h s hs)
  exact hnot hmem


def w0 : Nat := 0x3f2a00003f2a

def w1 : Nat := 0x50f0000050f0

def w2 : Nat := 0xaa000000aa00

def w3 : Nat := 0xaaaa0000aaaa

def w4 : Nat := 0xbfaa0000bfaa

def w5 : Nat := 0xeac00000eac0

def w6 : Nat := 0xf0a00000f0a0

def w7 : Nat := 0xff000000ff00

def w8 : Nat := 0x20303000203030

def w9 : Nat := 0x2a002a002a002a

def w10 : Nat := 0x2a2a2a002a2a2a

def w11 : Nat := 0x2aaaaa002aaaaa

def w12 : Nat := 0x2aeaea002aeaea

def w13 : Nat := 0x30303000303030

def w14 : Nat := 0x3f0000003f0000

def w15 : Nat := 0x44cccc0044cccc

def w16 : Nat := 0x50505000505050

def w17 : Nat := 0x55000000550000

def w18 : Nat := 0x80c0c00080c0c0

def w19 : Nat := 0x88aaaa0088aaaa

def w20 : Nat := 0x88cccc0088cccc

def w21 : Nat := 0xa000f000a000f0

def w22 : Nat := 0xa0a0a000a0a0a0

def w23 : Nat := 0xa0f0f000a0f0f0

def w24 : Nat := 0xaa000000aa0000

def w25 : Nat := 0xaa00aa00aa00aa

def w26 : Nat := 0xaaaaaa00aaaaaa

def w27 : Nat := 0xbb000000bb0000

def w28 : Nat := 0xc000c000c000c0

def w29 : Nat := 0xc0c0c000c0c0c0

def w30 : Nat := 0xc0f0f000c0f0f0

def w31 : Nat := 0xcc00cc00cc00cc

def w32 : Nat := 0xcccccc00cccccc

def w33 : Nat := 0xd500c000d500c0

def w34 : Nat := 0xea00ea00ea00ea

def w35 : Nat := 0xeaeaea00eaeaea

def w36 : Nat := 0xf0f0f000f0f0f0

def w37 : Nat := 0xff000000ff0000

def w38 : Nat := 0x50a050a050a050a

def w39 : Nat := 0xa0a0a0a0a0a0a0a

def w40 : Nat := 0xaaa0aaa0aaa0aaa

def w41 : Nat := 0xc0c0c0c0c0c0c0c

def w42 : Nat := 0xc4c0c4c0c4c0c4c

def w43 : Nat := 0xccc0ccc0ccc0ccc

def w44 : Nat := 0xe0e0e0e0e0e0e0e

def w45 : Nat := 0xf5f00000f5f0000

def w46 : Nat := 0x1030101010301010

def w47 : Nat := 0x1030103010301030

def w48 : Nat := 0x1030303010303030

def w49 : Nat := 0x10f050f010f050f0

def w50 : Nat := 0x1100550011005500

def w51 : Nat := 0x1122112211221122

def w52 : Nat := 0x1155000011550000

def w53 : Nat := 0x1500000015000000

def w54 : Nat := 0x1500150015001500

def w55 : Nat := 0x15003f0015003f00

def w56 : Nat := 0x1500ff001500ff00

def w57 : Nat := 0x1515000015150000

def w58 : Nat := 0x152a152a152a152a

def w59 : Nat := 0x153f0000153f0000

def w60 : Nat := 0x153f1500153f1500

def w61 : Nat := 0x15ea15ea15ea15ea

def w62 : Nat := 0x15ff000015ff0000

def w63 : Nat := 0x2020303020203030

def w64 : Nat := 0x2030303020303030

def w65 : Nat := 0x20a0f0f020a0f0f0

def w66 : Nat := 0x2200aa002200aa00

def w67 : Nat := 0x2222222222222222

def w68 : Nat := 0x2222aaaa2222aaaa

def w69 : Nat := 0x22aa000022aa0000

def w70 : Nat := 0x22aa22aa22aa22aa

def w71 : Nat := 0x2a0000002a000000

def w72 : Nat := 0x2a002a002a002a00

def w73 : Nat := 0x2a002a2a2a002a2a

def w74 : Nat := 0x2a003f002a003f00

def w75 : Nat := 0x2a00aaaa2a00aaaa

def w76 : Nat := 0x2a00ff002a00ff00

def w77 : Nat := 0x2a2a00002a2a0000

def w78 : Nat := 0x2a2a2a2a2a2a2a2a

def w79 : Nat := 0x2a3f00002a3f0000

def w80 : Nat := 0x2a3f2a2a2a3f2a2a

def w81 : Nat := 0x2aaa00aa2aaa00aa

def w82 : Nat := 0x2aff00002aff0000

def w83 : Nat := 0x2aff2a2a2aff2a2a

def w84 : Nat := 0x3020302030203020

def w85 : Nat := 0x3030303030303030

def w86 : Nat := 0x3070307030703070

def w87 : Nat := 0x30f0f0f030f0f0f0

def w88 : Nat := 0x3300330033003300

def w89 : Nat := 0x3300ff003300ff00

def w90 : Nat := 0x3322ffaa3322ffaa

def w91 : Nat := 0x33ff000033ff0000

def w92 : Nat := 0x3f0000003f000000

def w93 : Nat := 0x3f003f003f003f00

def w94 : Nat := 0x3f1500003f150000

def w95 : Nat := 0x3f2a00003f2a0000

def w96 : Nat := 0x3f2a15003f2a1500

def w97 : Nat := 0x3f2a2a2a3f2a2a2a

def w98 : Nat := 0x3f2a3f003f2a3f00

def w99 : Nat := 0x3f2a3f2a3f2a3f2a

def w100 : Nat := 0x3f3f00003f3f0000

def w101 : Nat := 0x3fbf00aa3fbf00aa

def w102 : Nat := 0x4000550040005500

def w103 : Nat := 0x4055000040550000

def w104 : Nat := 0x4055404040554040

def w105 : Nat := 0x4080408040804080

def w106 : Nat := 0x40c0404040c04040

def w107 : Nat := 0x40c040c040c040c0

def w108 : Nat := 0x40c0c0c040c0c0c0

def w109 : Nat := 0x40c0cccc40c0cccc

def w110 : Nat := 0x40c0e0c040c0e0c0

def w111 : Nat := 0x40c0eac040c0eac0

def w112 : Nat := 0x40f0404040f04040

def w113 : Nat := 0x40f040f040f040f0

def w114 : Nat := 0x40f0f0f040f0f0f0

def w115 : Nat := 0x4400440044004400

def w116 : Nat := 0x4400ff004400ff00

def w117 : Nat := 0x4400ffaa4400ffaa

def w118 : Nat := 0x4444000044440000

def w119 : Nat := 0x4444444444444444

def w120 : Nat := 0x4444cccc4444cccc

def w121 : Nat := 0x4488448844884488

def w122 : Nat := 0x44c4c4c444c4c4c4

def w123 : Nat := 0x44cc444444cc4444

def w124 : Nat := 0x44cc44cc44cc44cc

def w125 : Nat := 0x44cccccc44cccccc

def w126 : Nat := 0x44ff000044ff0000

def w127 : Nat := 0x44ff444444ff4444

def w128 : Nat := 0x4c4c0c0c4c4c0c0c

def w129 : Nat := 0x4c4c4c4c4c4c4c4c

def w130 : Nat := 0x5000500050005000

def w131 : Nat := 0x5050505050505050

def w132 : Nat := 0x50a050a050a050a0

def w133 : Nat := 0x50a0f0a050a0f0a0

def w134 : Nat := 0x50c0c0c050c0c0c0

def w135 : Nat := 0x50d050d050d050d0

def w136 : Nat := 0x50d0f0f050d0f0f0

def w137 : Nat := 0x50f0000050f00000

def w138 : Nat := 0x50f0505050f05050

def w139 : Nat := 0x50f050f050f050f0

def w140 : Nat := 0x50f0f0f050f0f0f0

def w141 : Nat := 0x5500000055000000

def w142 : Nat := 0x5500400055004000

def w143 : Nat := 0x5500550055005500

def w144 : Nat := 0x55007f0055007f00

def w145 : Nat := 0x5500aaaa5500aaaa

def w146 : Nat := 0x5500ff005500ff00

def w147 : Nat := 0x5500ffaa5500ffaa

def w148 : Nat := 0x5511000055110000

def w149 : Nat := 0x552aeaaa552aeaaa

def w150 : Nat := 0x5540000055400000

def w151 : Nat := 0x5540404055404040

def w152 : Nat := 0x5540554055405540

def w153 : Nat := 0x5540c0c05540c0c0

def w154 : Nat := 0x5540ffc05540ffc0

def w155 : Nat := 0x5555000055550000

def w156 : Nat := 0x5555404055554040

def w157 : Nat := 0x557f0000557f0000

def w158 : Nat := 0x557f4040557f4040

def w159 : Nat := 0x55aa55aa55aa55aa

def w160 : Nat := 0x55aaaaaa55aaaaaa

def w161 : Nat := 0x55aaff0055aaff00

def w162 : Nat := 0x55aaffaa55aaffaa

def w163 : Nat := 0x55c040c055c040c0

def w164 : Nat := 0x55c0c0c055c0c0c0

def w165 : Nat := 0x55cccccc55cccccc

def w166 : Nat := 0x55dd000055dd0000

def w167 : Nat := 0x55dd00cc55dd00cc

def w168 : Nat := 0x55ff000055ff0000

def w169 : Nat := 0x55ff550055ff5500

def w170 : Nat := 0x5f000f005f000f00

def w171 : Nat := 0x5f005f005f005f00

def w172 : Nat := 0x7050705070507050

def w173 : Nat := 0x70f0505070f05050

def w174 : Nat := 0x70f070f070f070f0

def w175 : Nat := 0x7700000077000000

def w176 : Nat := 0x7700770077007700

def w177 : Nat := 0x7722332277223322

def w178 : Nat := 0x7777000077770000

def w179 : Nat := 0x7f0055007f005500

def w180 : Nat := 0x7f3f55007f3f5500

def w181 : Nat := 0x7f5500007f550000

def w182 : Nat := 0x7f553f007f553f00

def w183 : Nat := 0x8000aa008000aa00

def w184 : Nat := 0x8080aaaa8080aaaa

def w185 : Nat := 0x8080c0c08080c0c0

def w186 : Nat := 0x8080f0f08080f0f0

def w187 : Nat := 0x80aa000080aa0000

def w188 : Nat := 0x80aa808080aa8080

def w189 : Nat := 0x80aa80aa80aa80aa

def w190 : Nat := 0x80aaaaaa80aaaaaa

def w191 : Nat := 0x80c0c0c080c0c0c0

def w192 : Nat := 0x80ccc0cc80ccc0cc

def w193 : Nat := 0x80d0c0c080d0c0c0

def w194 : Nat := 0x80d0c0d080d0c0d0

def w195 : Nat := 0x80d5c0c080d5c0c0

def w196 : Nat := 0x80f0f0f080f0f0f0

def w197 : Nat := 0x8800880088008800

def w198 : Nat := 0x8800aaaa8800aaaa

def w199 : Nat := 0x8800ff008800ff00

def w200 : Nat := 0x8888000088880000

def w201 : Nat := 0x8888888888888888

def w202 : Nat := 0x8888cccc8888cccc

def w203 : Nat := 0x88aa00aa88aa00aa

def w204 : Nat := 0x88aa88aa88aa88aa

def w205 : Nat := 0x88c8c8c888c8c8c8

def w206 : Nat := 0x88cc88cc88cc88cc

def w207 : Nat := 0x88cccccc88cccccc

def w208 : Nat := 0x88ddcccc88ddcccc

def w209 : Nat := 0x88ff000088ff0000

def w210 : Nat := 0x88ff888888ff8888

def w211 : Nat := 0x8a8a8a8a8a8a8a8a

def w212 : Nat := 0x8c0c8c0c8c0c8c0c

def w213 : Nat := 0x9595aaaa9595aaaa

def w214 : Nat := 0x95aa95aa95aa95aa

def w215 : Nat := 0xa000a000a000a000

def w216 : Nat := 0xa000f000a000f000

def w217 : Nat := 0xa0a0a0a0a0a0a0a0

def w218 : Nat := 0xa0a0f0f0a0a0f0f0

def w219 : Nat := 0xa0c0c0c0a0c0c0c0

def w220 : Nat := 0xa0c0e0c0a0c0e0c0

def w221 : Nat := 0xa0e0f0f0a0e0f0f0

def w222 : Nat := 0xa0f0a0f0a0f0a0f0

def w223 : Nat := 0xa0f0f0f0a0f0f0f0

def w224 : Nat := 0xa2a2a2a2a2a2a2a2

def w225 : Nat := 0xaa000000aa000000

def w226 : Nat := 0xaa00aa00aa00aa00

def w227 : Nat := 0xaa00aaaaaa00aaaa

def w228 : Nat := 0xaa00ff00aa00ff00

def w229 : Nat := 0xaa0a0a0aaa0a0a0a

def w230 : Nat := 0xaa220000aa220000

def w231 : Nat := 0xaa22aa22aa22aa22

def w232 : Nat := 0xaa55ff00aa55ff00

def w233 : Nat := 0xaa800000aa800000

def w234 : Nat := 0xaa808080aa808080

def w235 : Nat := 0xaa80aa80aa80aa80

def w236 : Nat := 0xaa80ffc0aa80ffc0

def w237 : Nat := 0xaaaa0000aaaa0000

def w238 : Nat := 0xaaaa00aaaaaa00aa

def w239 : Nat := 0xaaaaaaaaaaaaaaaa

def w240 : Nat := 0xaaaaffaaaaaaffaa

def w241 : Nat := 0xaabf0000aabf0000

def w242 : Nat := 0xaac080c0aac080c0

def w243 : Nat := 0xaac0aac0aac0aac0

def w244 : Nat := 0xaac0c0c0aac0c0c0

def w245 : Nat := 0xaaccccccaacccccc

def w246 : Nat := 0xaacceeccaacceecc

def w247 : Nat := 0xaaee0000aaee0000

def w248 : Nat := 0xaaee00ccaaee00cc

def w249 : Nat := 0xaaeeaaeeaaeeaaee

def w250 : Nat := 0xaafafafaaafafafa

def w251 : Nat := 0xaaff0000aaff0000

def w252 : Nat := 0xaaffaaaaaaffaaaa

def w253 : Nat := 0xaeaeaeaeaeaeaeae

def w254 : Nat := 0xaf00af00af00af00

def w255 : Nat := 0xaf0f0000af0f0000

def w256 : Nat := 0xb0a0f0a0b0a0f0a0

def w257 : Nat := 0xb0b0f0f0b0b0f0f0

def w258 : Nat := 0xba00ba00ba00ba00

def w259 : Nat := 0xbabababababababa

def w260 : Nat := 0xbb000000bb000000

def w261 : Nat := 0xbb00bb00bb00bb00

def w262 : Nat := 0xbbaabbaabbaabbaa

def w263 : Nat := 0xbbaaffaabbaaffaa

def w264 : Nat := 0xbbbb0000bbbb0000

def w265 : Nat := 0xbbff0000bbff0000

def w266 : Nat := 0xbbffaaaabbffaaaa

def w267 : Nat := 0xbf00aa00bf00aa00

def w268 : Nat := 0xbf3faa00bf3faa00

def w269 : Nat := 0xbfaa0000bfaa0000

def w270 : Nat := 0xbfaa3f00bfaa3f00

def w271 : Nat := 0xbfaaaaaabfaaaaaa

def w272 : Nat := 0xbfaabfaabfaabfaa

def w273 : Nat := 0xbfbfaaaabfbfaaaa

def w274 : Nat := 0xc000ff00c000ff00

def w275 : Nat := 0xc03fff00c03fff00

def w276 : Nat := 0xc080c080c080c080

def w277 : Nat := 0xc080ccccc080cccc

def w278 : Nat := 0xc080ffaac080ffaa

def w279 : Nat := 0xc0c0c0c0c0c0c0c0

def w280 : Nat := 0xc0c0eaeac0c0eaea

def w281 : Nat := 0xc0d50000c0d50000

def w282 : Nat := 0xc0d5c0c0c0d5c0c0

def w283 : Nat := 0xc0ea0000c0ea0000

def w284 : Nat := 0xc0eac0eac0eac0ea

def w285 : Nat := 0xc0eaeaeac0eaeaea

def w286 : Nat := 0xc0f0c0f0c0f0c0f0

def w287 : Nat := 0xc0ff0000c0ff0000

def w288 : Nat := 0xc0ffc0c0c0ffc0c0

def w289 : Nat := 0xc8c0c8c0c8c0c8c0

def w290 : Nat := 0xc8c4c8c4c8c4c8c4

def w291 : Nat := 0xc8c8c8c8c8c8c8c8

def w292 : Nat := 0xcc000000cc000000

def w293 : Nat := 0xcc00cc00cc00cc00

def w294 : Nat := 0xcc0c0c0ccc0c0c0c

def w295 : Nat := 0xcc80ccc0cc80ccc0

def w296 : Nat := 0xcc880000cc880000

def w297 : Nat := 0xcc88cc00cc88cc00

def w298 : Nat := 0xcc88cc88cc88cc88

def w299 : Nat := 0xcc88cccccc88cccc

def w300 : Nat := 0xccc0c0c0ccc0c0c0

def w301 : Nat := 0xcccc0000cccc0000

def w302 : Nat := 0xcccccccccccccccc

def w303 : Nat := 0xccee00aaccee00aa

def w304 : Nat := 0xcf00cf00cf00cf00

def w305 : Nat := 0xd080c0c0d080c0c0

def w306 : Nat := 0xd0c05000d0c05000

def w307 : Nat := 0xd0c0c0c0d0c0c0c0

def w308 : Nat := 0xd0d05050d0d05050

def w309 : Nat := 0xd0d0c0c0d0d0c0c0

def w310 : Nat := 0xd0d0d0d0d0d0d0d0

def w311 : Nat := 0xd0f050f0d0f050f0

def w312 : Nat := 0xd5000000d5000000

def w313 : Nat := 0xd500c000d500c000

def w314 : Nat := 0xd500d500d500d500

def w315 : Nat := 0xd500ff00d500ff00

def w316 : Nat := 0xd52ad52ad52ad52a

def w317 : Nat := 0xd580c080d580c080

def w318 : Nat := 0xd580c0c0d580c0c0

def w319 : Nat := 0xd5aad5aad5aad5aa

def w320 : Nat := 0xd5c00000d5c00000

def w321 : Nat := 0xd5c0c0c0d5c0c0c0

def w322 : Nat := 0xd5c0d5c0d5c0d5c0

def w323 : Nat := 0xd5c0ffc0d5c0ffc0

def w324 : Nat := 0xd5d50000d5d50000

def w325 : Nat := 0xd5d5c0c0d5d5c0c0

def w326 : Nat := 0xd5ff0000d5ff0000

def w327 : Nat := 0xd5ffc0c0d5ffc0c0

def w328 : Nat := 0xdd005500dd005500

def w329 : Nat := 0xdd00dd00dd00dd00

def w330 : Nat := 0xdd550000dd550000

def w331 : Nat := 0xdd55cc00dd55cc00

def w332 : Nat := 0xdd88ccccdd88cccc

def w333 : Nat := 0xddcc5500ddcc5500

def w334 : Nat := 0xddccccccddcccccc

def w335 : Nat := 0xddccddccddccddcc

def w336 : Nat := 0xddddccccddddcccc

def w337 : Nat := 0xe0a0c000e0a0c000

def w338 : Nat := 0xe0a0e0a0e0a0e0a0

def w339 : Nat := 0xe0a0f0f0e0a0f0f0

def w340 : Nat := 0xe0c040c0e0c040c0

def w341 : Nat := 0xe0c0c0c0e0c0c0c0

def w342 : Nat := 0xe0c0e0c0e0c0e0c0

def w343 : Nat := 0xe0c0e0e0e0c0e0e0

def w344 : Nat := 0xe0d0e0d0e0d0e0d0

def w345 : Nat := 0xe0e0e0e0e0e0e0e0

def w346 : Nat := 0xea000000ea000000

def w347 : Nat := 0xea00c000ea00c000

def w348 : Nat := 0xea00ea00ea00ea00

def w349 : Nat := 0xea00eaeaea00eaea

def w350 : Nat := 0xea00ff00ea00ff00

def w351 : Nat := 0xea80ea80ea80ea80

def w352 : Nat := 0xeaaaffaaeaaaffaa

def w353 : Nat := 0xeac00000eac00000

def w354 : Nat := 0xeac04040eac04040

def w355 : Nat := 0xeac040c0eac040c0

def w356 : Nat := 0xeac0c0c0eac0c0c0

def w357 : Nat := 0xeac0eac0eac0eac0

def w358 : Nat := 0xeac0eaeaeac0eaea

def w359 : Nat := 0xeac0ffc0eac0ffc0

def w360 : Nat := 0xeaea0000eaea0000

def w361 : Nat := 0xeaeac0c0eaeac0c0

def w362 : Nat := 0xeaeaeaeaeaeaeaea

def w363 : Nat := 0xeaff0000eaff0000

def w364 : Nat := 0xeaffaaaaeaffaaaa

def w365 : Nat := 0xeaffc0c0eaffc0c0

def w366 : Nat := 0xeaffeaeaeaffeaea

def w367 : Nat := 0xecececececececec

def w368 : Nat := 0xee00aa00ee00aa00

def w369 : Nat := 0xee00ee00ee00ee00

def w370 : Nat := 0xeeaa0000eeaa0000

def w371 : Nat := 0xeeaacc00eeaacc00

def w372 : Nat := 0xeeaaeeaaeeaaeeaa

def w373 : Nat := 0xeeccaa00eeccaa00

def w374 : Nat := 0xeecccccceecccccc

def w375 : Nat := 0xeecceecceecceecc

def w376 : Nat := 0xeecceeeeeecceeee

def w377 : Nat := 0xeeeeaaaaeeeeaaaa

def w378 : Nat := 0xeeeeeeeeeeeeeeee

def w379 : Nat := 0xf000c000f000c000

def w380 : Nat := 0xf000f000f000f000

def w381 : Nat := 0xf080c080f080c080

def w382 : Nat := 0xf0a00000f0a00000

def w383 : Nat := 0xf0a0f000f0a0f000

def w384 : Nat := 0xf0a0f0a0f0a0f0a0

def w385 : Nat := 0xf0a0f0f0f0a0f0f0

def w386 : Nat := 0xf0b0f000f0b0f000

def w387 : Nat := 0xf0c00000f0c00000

def w388 : Nat := 0xf0c0c0c0f0c0c0c0

def w389 : Nat := 0xf0d0c0c0f0d0c0c0

def w390 : Nat := 0xf0f00000f0f00000

def w391 : Nat := 0xf0f0f0f0f0f0f0f0

def w392 : Nat := 0xf4f4f4f4f4f4f4f4

def w393 : Nat := 0xf5f0f0f0f5f0f0f0

def w394 : Nat := 0xf5f5f0f0f5f5f0f0

def w395 : Nat := 0xf8f8f8f8f8f8f8f8

def w396 : Nat := 0xfaa0faa0faa0faa0

def w397 : Nat := 0xfaaafaaafaaafaaa

def w398 : Nat := 0xfaf0f0f0faf0f0f0

def w399 : Nat := 0xfaf0faf0faf0faf0

def w400 : Nat := 0xfaf0fafafaf0fafa

def w401 : Nat := 0xfcccfcccfcccfccc

def w402 : Nat := 0xfcfcfcfcfcfcfcfc

def w403 : Nat := 0xff000000ff000000

def w404 : Nat := 0xff005000ff005000

def w405 : Nat := 0xff005500ff005500

def w406 : Nat := 0xff00c000ff00c000

def w407 : Nat := 0xff00ea00ff00ea00

def w408 : Nat := 0xff00ff00ff00ff00

def w409 : Nat := 0xff2a2a2aff2a2a2a

def w410 : Nat := 0xff2aff2aff2aff2a

def w411 : Nat := 0xff330000ff330000

def w412 : Nat := 0xff3fff00ff3fff00

def w413 : Nat := 0xff444444ff444444

def w414 : Nat := 0xff550000ff550000

def w415 : Nat := 0xff55ff00ff55ff00

def w416 : Nat := 0xff80c080ff80c080

def w417 : Nat := 0xff80ffaaff80ffaa

def w418 : Nat := 0xff888888ff888888

def w419 : Nat := 0xff88cc88ff88cc88

def w420 : Nat := 0xffa00000ffa00000

def w421 : Nat := 0xffa0f0a0ffa0f0a0

def w422 : Nat := 0xffa0fff0ffa0fff0

def w423 : Nat := 0xffaa0000ffaa0000

def w424 : Nat := 0xffaa5500ffaa5500

def w425 : Nat := 0xffaaaaaaffaaaaaa

def w426 : Nat := 0xffaaeaaaffaaeaaa

def w427 : Nat := 0xffaaff00ffaaff00

def w428 : Nat := 0xffaaffaaffaaffaa

def w429 : Nat := 0xffbbaaaaffbbaaaa

def w430 : Nat := 0xffbbff00ffbbff00

def w431 : Nat := 0xffc00000ffc00000

def w432 : Nat := 0xffc0c0c0ffc0c0c0

def w433 : Nat := 0xffc0ffc0ffc0ffc0

def w434 : Nat := 0xffccccccffcccccc

def w435 : Nat := 0xffd50000ffd50000

def w436 : Nat := 0xffd5c0c0ffd5c0c0

def w437 : Nat := 0xffd5eac0ffd5eac0

def w438 : Nat := 0xffd5ffc0ffd5ffc0

def w439 : Nat := 0xffddccccffddcccc

def w440 : Nat := 0xffea0000ffea0000

def w441 : Nat := 0xffeaaaaaffeaaaaa

def w442 : Nat := 0xffeac0c0ffeac0c0

def w443 : Nat := 0xffeaeaeaffeaeaea

def w444 : Nat := 0xffeaffeaffeaffea

def w445 : Nat := 0xfff0f0f0fff0f0f0

def w446 : Nat := 0xfff5f0f0fff5f0f0

def w447 : Nat := 0xffff0000ffff0000

def w448 : Nat := 0xffff3f2affff3f2a

def w449 : Nat := 0xffff50f0ffff50f0

def w450 : Nat := 0xffff5500ffff5500

def w451 : Nat := 0xffffaa00ffffaa00

def w452 : Nat := 0xffffaaaaffffaaaa

def w453 : Nat := 0xffffc0c0ffffc0c0

def w454 : Nat := 0xffffeac0ffffeac0

def w455 : Nat := 0xfffff0a0fffff0a0

def w456 : Nat := 0xffffffff00000000

def n26_T : Nat := 0x6a6a6a6a6a6a6a6a
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,32,64]
def n26_QM : List Nat := [1,4,16,0x80]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 15 4 4 16 0x1111 0xffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d1_0 : List (List Nat) := [[w239,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l1_0 : LevelN true n26_T 1 n26_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 0) rfl rfl (by decide +kernel)
def n26_d1 : List (List Nat) := n26_d1_0
theorem n26_l1 : LevelN true n26_T 1 n26_d1 := n26_l1_0
def n26_x1 := toC16 n26_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len1 : 1 = n26_d1.length := by decide +kernel
def n26_d2_0 : List (List Nat) := [[w239,w279,w302],[w239,w279],[w41,w239,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2_0 : LevelN true n26_T 2 n26_d2_0 :=
  levelStep_fast (nl := 1) (nx := n26_x1) (hintWords 2 64 [0]) n26_cfg n26_l1 n26_len1 rfl (by decide +kernel)
def n26_d2 : List (List Nat) := n26_d2_0
theorem n26_l2 : LevelN true n26_T 2 n26_d2 := n26_l2_0
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 3 = n26_d2.length := by decide +kernel
def n26_d3_0 : List (List Nat) := [[w239,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 3) (nx := n26_x2) (hintWords 8 21 [0x5458]) n26_cfg n26_l2 n26_len2 rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)

def n28_T : Nat := 0x4a4a4a4a4a4a4a4a
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,64]
def n28_QM : List Nat := [1,4,16,32,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 31 3 5 32 0x421 0x7fff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d1_0 : List (List Nat) := [[w239,w345],[w259,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l1_0 : LevelN true n28_T 1 n28_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 0) rfl rfl (by decide +kernel)
def n28_d1 : List (List Nat) := n28_d1_0
theorem n28_l1 : LevelN true n28_T 1 n28_d1 := n28_l1_0
def n28_x1 := toC16 n28_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len1 : 2 = n28_d1.length := by decide +kernel
def n28_d2_0 : List (List Nat) := [[w239,w378,w391],[w119,w239,w391],[w239,w279,w391],[w85,w239,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 2) (nx := n28_x1) (hintWords 2 64 [2]) n28_cfg n28_l1 n28_len1 rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 4 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w239,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 4) (nx := n28_x2) (hintWords 4 32 [0xe4]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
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

def n31_T : Nat := 0x4aaa4aaa4aaa4aaa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n31_B n26_B n26_L (by decide +kernel)
def n31_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,5,7,9,11,14],[0,2,4,6,8,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x4000]
def n31_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x2000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w239,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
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

def n36_T : Nat := 0x4e4e4e4e4e4e4e4e
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,64]
def n36_QM : List Nat := [1,16,32,0x80]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 15 4 4 16 0x1111 0xffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d2_0 : List (List Nat) := [[w239,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 1) rfl rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 1 = n36_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 3 :=
  lowSearch n36_B n36_l2 (by decide +kernel)

def n42_T : Nat := 0x4242424242424242
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[],[1]],[1,6],[0,2,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,64]
def n42_QM : List Nat := [1,4,8,16,32,0x80]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 63 2 6 64 65 0xfff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d2_0 : List (List Nat) := [[w239,w302,w395],[w129,w239,w391],[w239,w291,w391],[w44,w239,w302],[w39,w131,w302],[w239,w279,w402],[w253,w302,w391],[w211,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2_0 : LevelN true n42_T 2 n42_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 1) rfl rfl (by decide +kernel)
def n42_d2 : List (List Nat) := n42_d2_0
theorem n42_l2 : LevelN true n42_T 2 n42_d2 := n42_l2_0
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 8 = n42_d2.length := by decide +kernel
def n42_d3_0 : List (List Nat) := [[w201,w239,w302,w391],[w239,w302,w378,w391],[w39,w239,w302,w391],[w119,w239,w302,w391],[w239,w279,w302,w391],[w239,w302,w391,w402],[w41,w239,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 8) (nx := n42_x2) (hintWords 16 16 [0xf655c43a90]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 7 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w239,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 7) (nx := n42_x3) (hintWords 16 16 [0xd654a2873910]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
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

def n44_T : Nat := 0x42ea42ea42ea42ea
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n44_B n42_B n42_L (by decide +kernel)
def n44_Z : List SliceD := [(0xff00,5,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,5,6,7,9,14],[0,2,4,8,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,32,64,0x80,0x200,0x4000]
def n44_QM : List Nat := [1,4,16,0x100,0x400,0x800,0x1000,0x2000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d5_0 : List (List Nat) := [[w239,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa900000087654321,0xcb]) n44_cfg (LevelN_nil true n44_T 4) rfl rfl (by decide +kernel)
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

def n47_T : Nat := 0x5e5e5e5e5e5e5e5e
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[],[1,0,1]],[1,2,3,4,6],[0,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,16,64]
def n47_QM : List Nat := [1,32,0x80]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 7 5 3 8 0x1249 0x7fff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d1_0 : List (List Nat) := [[w239,w392]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l1_0 : LevelN true n47_T 1 n47_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n47_cfg (LevelN_nil true n47_T 0) rfl rfl (by decide +kernel)
def n47_d1 : List (List Nat) := n47_d1_0
theorem n47_l1 : LevelN true n47_T 1 n47_d1 := n47_l1_0
def n47_x1 := toC16 n47_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len1 : 1 = n47_d1.length := by decide +kernel
def n47_d2_0 : List (List Nat) := [[w239,w378,w391],[w41,w239,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 1) (nx := n47_x1) (hintWords 2 64 [1]) n47_cfg n47_l1 n47_len1 rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 2 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w239,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 2) (nx := n47_x2) (hintWords 4 32 [0x6c]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)

def n49_T : Nat := 0x5252525252525252
def n49_R : List Nat := [0,1,2]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,16,64]
def n49_QM : List Nat := [1,4,8,32,0x80]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 0 31 3 5 32 0x421 0x7fff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d1_0 : List (List Nat) := [[w239,w395],[w224,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l1_0 : LevelN true n49_T 1 n49_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 0) rfl rfl (by decide +kernel)
def n49_d1 : List (List Nat) := n49_d1_0
theorem n49_l1 : LevelN true n49_T 1 n49_d1 := n49_l1_0
def n49_x1 := toC16 n49_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len1 : 2 = n49_d1.length := by decide +kernel
def n49_d2_0 : List (List Nat) := [[w201,w239,w391],[w67,w239,w391],[w239,w391,w402],[w41,w239,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l2_0 : LevelN true n49_T 2 n49_d2_0 :=
  levelStep_fast (nl := 2) (nx := n49_x1) (hintWords 2 64 [2]) n49_cfg n49_l1 n49_len1 rfl (by decide +kernel)
def n49_d2 : List (List Nat) := n49_d2_0
theorem n49_l2 : LevelN true n49_T 2 n49_d2 := n49_l2_0
def n49_x2 := toC16 n49_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len2 : 4 = n49_d2.length := by decide +kernel
def n49_d3_0 : List (List Nat) := [[w239,w302,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 4) (nx := n49_x2) (hintWords 4 32 [0xe4]) n49_cfg n49_l2 n49_len2 rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 4 :=
  lowSearch n49_B n49_l3 (by decide +kernel)

def n52_T : Nat := 0x52ea52ea52ea52ea
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n52_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n52_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n52_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n52_B n49_B n49_L (by decide +kernel)
def n52_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(2,[(1,0,1)]),(3,[(2,0,1)]),(2,[(1,1,2)]),(3,[(1,1,2)]),(0,[(0,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[1,3,5,6,7,9,12,14],[0,2,4,8,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,8,32,64,0x80,0x200,0x1000,0x4000]
def n52_QM : List Nat := [1,4,16,0x100,0x400,0x800,0x2000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 9 9 255 8 8 256 0x101010101010101 0xffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d3_0 : List (List Nat) := [[w131,w239,w367,w408],[w40,w131,w302,w408],[w131,w239,w401,w408],[w226,w239,w335,w391],[w226,w302,w391,w397],[w226,w239,w391,w401],[w239,w258,w302,w391],[w172,w239,w302,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 8 = n52_d3.length := by decide +kernel
def n52_d4_0 : List (List Nat) := [[w239,w302,w345,w391,w408],[w239,w302,w369,w391,w408],[w239,w302,w310,w391,w408],[w239,w302,w329,w391,w408],[w217,w239,w367,w391,w408],[w239,w367,w391,w408],[w129,w217,w239,w391,w408],[w131,w217,w239,w302,w408],[w215,w239,w302,w391,w408],[w171,w239,w302,w391,w408],[w130,w239,w302,w391,w408],[w239,w254,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 8) (nx := n52_x3) (hintWords 16 16 [0x303904949054]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_d4_1 : List (List Nat) := [[w85,w131,w239,w302,w408],[w131,w239,w302,w380,w408],[w139,w239,w302,w391,w408],[w143,w226,w239,w302,w391],[w88,w226,w239,w302,w391],[w226,w239,w302,w380,w391],[w143,w239,w335,w391,w408],[w239,w335,w391,w408],[w143,w206,w239,w391,w408],[w222,w239,w302,w391,w408],[w239,w259,w302,w391,w408],[w211,w239,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_1 : LevelN true n52_T 4 n52_d4_1 :=
  levelStep_fast (nl := 8) (nx := n52_x3) (hintWords 16 16 [0x155cc0ed10c0ba20,47]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_d4_2 : List (List Nat) := [[w239,w302,w304,w391,w408],[w239,w262,w302,w391,w408],[w204,w239,w302,w391,w408],[w239,w286,w302,w391,w408],[w239,w302,w391,w397,w408],[w40,w239,w302,w391,w408],[w239,w380,w391,w401,w408],[w239,w391,w401,w408],[w43,w239,w380,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_2 : LevelN true n52_T 4 n52_d4_2 :=
  levelStep_fast (nl := 8) (nx := n52_x3) (hintWords 32 12 [0x72cc05082d80440,0xc8320e7]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_d4 : List (List Nat) := (n52_d4_0 ++ (n52_d4_1 ++ n52_d4_2))
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := (LevelN_append n52_l4_0 (LevelN_append n52_l4_1 n52_l4_2))
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 33 = n52_d4.length := by decide +kernel
def n52_d5_0 : List (List Nat) := [[w239,w302,w378,w391,w408],[w67,w239,w302,w391,w408],[w217,w239,w302,w391,w408],[w131,w239,w302,w391,w408],[w226,w239,w302,w391,w408],[w143,w239,w302,w391,w408],[w85,w239,w302,w391,w408],[w88,w239,w302,w391,w408],[w239,w302,w380,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 33) (nx := n52_x4) (hintWords 64 10 [0x40c0000003000,0xc208a0c10490c0,0x832c1043003000,0x50c00000c0302,0x3c3383340041,0x401041482091050,0x930500030c0041,0x56541041050502,0x5c10510030c0082,0x9a642602082098,0x7437036c0082,0x82098098781053,0x830000018037c3,0x405410c0842,0x430028c38830c0,0xc0099003000901,0x5814e6951000080,0xc0a40a270c009a,0x41041042208208,66]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 9 = n52_d5.length := by decide +kernel
def n52_d6_0 : List (List Nat) := [[w239,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_0 : LevelN true n52_T 6 n52_d6_0 :=
  levelStep_fast (nl := 9) (nx := n52_x5) (hintWords 32 12 [0x7084d6042b02920,0x88318004078020]) n52_cfg n52_l5 n52_len5 rfl (by decide +kernel)
def n52_d6 : List (List Nat) := n52_d6_0
theorem n52_l6 : LevelN true n52_T 6 n52_d6 := n52_l6_0
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 1 = n52_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 7 :=
  lowSearch n52_B n52_l6 (by decide +kernel)

def n58_T : Nat := 0x50ea50ea50ea50ea
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n58_B n28_B n28_L (by decide +kernel)
def n58_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,3,5,6,7,12,14],[0,2,4,8,9,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,8,32,64,0x80,0x1000,0x4000]
def n58_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 3 3 511 7 9 512 0x40201008040201 0x7fffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d4_0 : List (List Nat) := [[w239,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x90]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)

def n62_T : Nat := 0x502a502a502a502a
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n62_B n42_B n42_L (by decide +kernel)
def n62_Z : List SliceD := [(0xcccc,5,[0,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n62_s0
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,3,5,12,14],[0,2,4,6,7,8,9,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,8,32,0x1000,0x4000]
def n62_QM : List Nat := [1,4,16,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 13 13 2047 5 11 2048 0x100200400801 0x7fffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d5_0 : List (List Nat) := [[w239,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87654321000000,0xcba90000000000]) n62_cfg (LevelN_nil true n62_T 4) rfl rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)

def n65_T : Nat := 0x502aeaaa502aeaaa
def n65_R : List Nat := [0,1,2,3,4]
def n65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,7,23)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n65_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n65_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s2 : SliceProp true n65_R n65_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n65_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s3 : SliceProp true n65_R n65_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n65_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s4 : SliceProp true n65_R n65_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n65_B n62_B n62_L (by decide +kernel)
def n65_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n65_s0
  · exact n65_s1
  · exact n65_s2
  · exact n65_s3
  · exact n65_s4
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(3,0,3)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(1,[]),(0,[]),(3,[]),(2,[(2,0,1),(0,2,4)]),(2,[(3,1,2),(2,0,4)]),(2,[(3,0,1),(0,2,4)]),(2,[(3,0,2),(2,1,4)]),(2,[(0,0,1),(2,2,4)]),(2,[(0,0,1),(0,2,4)]),(2,[(0,2,3),(1,1,4)]),(4,[(3,0,3),(2,1,4)]),(0,[(0,2,3)]),(4,[]),(0,[(3,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)]),(1,[(2,0,3),(2,2,4)]),(4,[(0,0,1)]),(2,[(2,0,1),(0,3,4)]),(2,[(3,1,3),(2,0,4)]),(2,[(3,0,1),(0,3,4)]),(1,[(3,0,3)]),(2,[(3,0,3),(2,1,4)]),(2,[(0,0,1),(2,3,4)]),(1,[(3,0,3),(2,1,4)]),(4,[(0,0,1),(0,2,4)]),(0,[(2,1,3)]),(0,[(2,2,3)]),(2,[(0,0,1),(0,3,4)]),(0,[(0,0,3)]),(2,[(1,1,2),(0,0,4)]),(2,[(0,0,1),(3,2,4)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,3,4)]),(2,[(2,0,1),(3,2,4)]),(1,[(1,0,2)]),(0,[(3,0,2)]),(2,[(1,1,3),(0,0,4)]),(2,[(0,0,1),(3,3,4)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(0,[(3,0,3)]),(4,[(0,0,1),(1,3,4)]),(1,[(1,0,2),(0,3,4)]),(2,[(3,1,2),(1,0,4)]),(2,[(1,0,1),(2,2,4)]),(1,[(0,0,2)]),(2,[(0,0,2),(2,1,4)]),(2,[(3,0,1),(2,2,4)]),(1,[(0,0,2),(2,1,4)]),(0,[(2,1,2)]),(4,[(0,0,3),(2,1,4)]),(4,[(3,0,1)]),(2,[(3,1,3),(1,0,4)]),(2,[(1,0,1),(2,3,4)]),(2,[(3,0,1),(2,3,4)]),(2,[(0,0,3),(2,1,4)]),(1,[(3,0,2),(2,3,4)]),(0,[(1,0,2),(3,3,4)]),(0,[(1,2,3)]),(1,[(2,0,2)]),(4,[(0,0,3)]),(4,[(0,0,3),(2,2,4)]),(2,[(1,0,1),(1,2,4)]),(2,[(3,0,1),(3,2,4)]),(4,[(1,0,3)]),(4,[(1,0,3),(0,2,4)]),(1,[(2,0,3)]),(4,[(2,0,3)]),(2,[(1,1,2),(3,0,4)]),(4,[(3,0,3)]),(2,[(1,1,3),(3,0,4)]),(2,[(3,0,1),(3,3,4)]),(2,[(3,0,1),(1,3,4)]),(1,[(2,0,3),(1,2,4)]),(3,[(1,0,1)]),(2,[(0,0,2),(1,1,4)]),(4,[(0,0,3),(1,1,4)]),(3,[(0,1,2),(1,0,4)]),(3,[(1,0,1),(0,2,4)]),(3,[(3,0,1),(0,2,4)]),(0,[(2,0,3),(2,2,4)]),(3,[(3,0,1)]),(4,[(0,0,1),(3,3,4)]),(4,[(1,1,3)]),(4,[(2,1,3)]),(4,[(0,1,2),(3,3,4)]),(3,[(3,0,2)]),(2,[(0,0,2),(3,3,4)]),(2,[(0,0,2),(1,0,2)]),(4,[(0,0,2),(3,3,4)]),(2,[(1,0,3),(0,2,4)]),(2,[(3,0,2),(2,0,2)]),(3,[(0,1,2)]),(2,[(0,0,2),(3,0,2)]),(2,[(3,0,2),(0,0,2)]),(2,[(2,0,3),(2,2,4)]),(4,[(3,0,3),(2,0,3)]),(4,[(2,0,3),(3,0,3)]),(2,[(0,0,2),(0,3,4)]),(4,[(0,0,3),(0,1,2)]),(2,[(0,2,3),(2,0,4)]),(2,[(0,0,3),(2,2,4)]),(2,[(0,0,2),(2,3,4)]),(2,[(0,0,2),(1,3,4)]),(2,[(2,0,2),(0,3,4)]),(2,[(3,2,3),(2,0,4)]),(2,[(3,0,2),(0,3,4)]),(2,[(3,0,3),(2,2,4)]),(2,[(1,1,3),(3,2,4)]),(2,[(1,0,2),(2,0,2)]),(2,[(1,0,2),(0,0,2)]),(2,[(1,2,3),(0,0,4)]),(4,[(0,1,2)]),(4,[(0,1,2),(2,0,3)]),(1,[(0,0,2),(1,1,4)]),(0,[(0,2,3),(0,0,4)]),(2,[(1,0,1),(0,2,4)]),(4,[(0,1,2),(1,3,4)]),(2,[(2,0,1),(2,2,4)]),(4,[(0,1,2),(0,0,3)]),(2,[(2,1,2),(2,0,4)]),(2,[(3,1,2),(3,0,2)]),(2,[(0,2,3),(3,0,2)]),(1,[(0,2,3)]),(2,[(0,2,3),(2,1,4)]),(1,[(0,2,3),(2,1,4)]),(4,[(0,1,2),(3,0,3)]),(4,[(0,1,2),(1,0,3)]),(0,[(0,0,3),(0,2,3)]),(2,[(2,2,3),(1,0,4)]),(4,[(0,0,2)]),(2,[(1,0,2),(1,3,4)]),(2,[(1,0,2),(2,3,4)]),(4,[(0,1,2),(2,0,4)]),(4,[(2,0,1)]),(2,[(1,0,2),(0,1,4)]),(1,[(1,0,2),(0,1,4)]),(2,[(1,0,2),(0,3,4)]),(2,[(1,0,2),(3,1,4)]),(1,[(1,0,2),(3,1,4)]),(0,[(1,0,2),(0,2,3)]),(0,[(0,2,3),(1,0,2)]),(2,[(0,1,2),(1,0,4)]),(4,[(0,1,2),(1,0,4)]),(2,[(1,0,2),(1,1,2)]),(3,[(0,1,2),(1,3,4)]),(2,[(2,0,1),(1,2,4)]),(4,[(1,0,3),(0,1,2)]),(0,[(2,0,3),(1,2,4)]),(2,[(1,0,2),(3,3,4)]),(0,[(2,0,3),(0,2,3)]),(2,[(1,0,2),(3,2,3)]),(2,[(0,2,3),(1,0,4)]),(2,[(1,1,3),(0,2,4)]),(2,[(0,0,3),(1,2,4)]),(4,[(1,0,3),(0,1,4)]),(0,[(0,1,3),(0,2,3)]),(2,[(1,0,2),(3,1,2)]),(0,[(2,1,3),(2,2,4)]),(3,[(3,1,2)]),(2,[(1,0,2),(0,2,3)]),(2,[(0,2,3),(1,0,2)]),(4,[(1,1,3),(0,2,4)]),(4,[(2,2,3)]),(0,[(2,0,2),(2,3,4)]),(2,[(2,0,2),(2,3,4)]),(4,[(2,0,3),(0,1,2)]),(2,[(3,0,3),(1,2,4)]),(2,[(2,0,2),(1,0,2)]),(2,[(2,0,2),(3,0,2)]),(2,[(2,2,3),(2,0,4)]),(2,[(2,0,2),(3,3,4)]),(2,[(1,0,1),(3,2,4)]),(2,[(0,1,2),(2,0,4)]),(2,[(3,0,2),(1,1,4)]),(2,[(3,0,2),(3,3,4)]),(4,[(3,0,3),(0,1,2)]),(2,[(3,0,2),(2,3,4)]),(2,[(3,0,2),(1,3,4)]),(2,[(3,0,2),(3,2,3)]),(2,[(3,2,3),(1,0,4)]),(2,[(1,2,3),(3,0,4)]),(0,[(3,0,2),(0,2,3)]),(2,[(3,0,2),(1,1,2)]),(2,[(2,1,2),(1,0,4)]),(2,[(1,1,2),(1,0,2)]),(2,[(0,0,1),(1,2,4)]),(2,[(3,0,2),(3,1,2)]),(0,[(0,2,3),(3,0,4)]),(0,[(0,2,3),(3,0,2)]),(2,[(3,1,2),(1,0,2)]),(2,[(2,0,3),(1,2,4)]),(2,[(3,0,2),(0,2,3)]),(2,[(3,2,3),(1,0,2)]),(2,[(3,2,3),(3,0,2)]),(2,[(0,0,3),(1,1,4)]),(2,[(0,0,3),(1,1,3)]),(2,[(0,0,3),(2,2,3)]),(2,[(1,1,2),(3,3,4)]),(2,[(0,0,3),(1,0,3)]),(2,[(3,0,3),(1,1,4)]),(2,[(0,0,3),(3,0,3)]),(2,[(3,0,3),(2,0,3)]),(2,[(3,0,3),(0,0,3)]),(2,[(2,0,1),(3,3,4)]),(2,[(1,0,1),(0,3,4)]),(4,[(0,1,2),(0,0,4)]),(2,[(2,0,1),(2,3,4)]),(2,[(2,0,3),(1,1,4)]),(4,[(0,1,2),(3,0,4)]),(2,[(2,1,3),(2,0,4)]),(2,[(3,1,3),(2,0,3)]),(2,[(0,2,3),(2,0,3)]),(2,[(0,2,3),(0,0,3)]),(2,[(0,0,3),(0,2,3)]),(3,[(2,1,3)]),(3,[(2,2,3)]),(4,[(1,0,1)]),(4,[(2,0,1),(2,2,4)]),(4,[(0,0,2),(0,1,4)]),(1,[(3,0,3),(1,1,4)]),(2,[(1,0,1),(1,3,4)]),(2,[(2,1,3),(1,0,4)]),(1,[(0,2,3),(1,1,4)]),(1,[(3,2,3)]),(2,[(1,0,1),(0,0,1)]),(2,[(2,0,1),(3,0,1)]),(2,[(1,1,2),(3,0,1)]),(2,[(1,0,1),(2,1,2)]),(2,[(1,0,1),(0,1,3)]),(2,[(3,1,3),(3,0,1)]),(0,[(0,0,2),(0,2,3)]),(2,[(1,0,1),(3,3,4)]),(2,[(0,1,3),(1,0,4)]),(0,[(1,0,3)]),(2,[(2,0,1),(0,1,2)]),(0,[(2,0,3)]),(2,[(2,0,1),(1,3,4)]),(2,[(2,0,1),(2,1,3)]),(2,[(0,1,3),(2,0,4)]),(3,[(0,1,2),(3,3,4)]),(0,[(3,0,3),(0,2,3)]),(2,[(3,1,2),(0,0,1)]),(0,[(1,0,3),(0,2,4)]),(2,[(3,0,1),(1,2,4)]),(2,[(2,0,3),(2,1,4)]),(0,[(0,2,3),(2,0,4)]),(2,[(3,1,2),(0,3,4)]),(2,[(0,1,3),(1,2,4)]),(2,[(2,1,2),(0,3,4)]),(2,[(1,1,2),(2,3,4)]),(2,[(1,1,2),(0,3,4)]),(4,[(0,1,2),(2,3,4)]),(2,[(2,0,2),(1,1,4)]),(2,[(3,1,2),(3,3,4)]),(2,[(3,1,3),(2,2,4)]),(2,[(3,1,2),(2,3,4)]),(2,[(3,1,2),(1,3,4)]),(2,[(3,1,2),(0,1,3)]),(2,[(3,2,3),(1,1,4)]),(2,[(0,1,2),(0,3,4)]),(2,[(0,1,3),(2,2,4)]),(2,[(1,2,3),(3,1,4)]),(2,[(3,1,3),(0,1,2)]),(2,[(2,1,3),(2,2,4)]),(2,[(0,2,3),(0,1,2)]),(2,[(1,0,3),(3,1,4)]),(0,[(2,2,3),(0,2,3)]),(2,[(3,1,3),(1,2,4)]),(4,[(0,1,2),(0,3,4)]),(2,[(2,2,3),(1,1,4)]),(2,[(0,1,2),(2,3,4)]),(2,[(0,2,3),(2,1,2)]),(2,[(0,2,3),(2,1,3)]),(2,[(1,0,3),(3,2,4)]),(2,[(1,1,2),(1,3,4)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,2,3)]),(2,[(2,0,2),(2,1,4)]),(4,[(0,1,3)]),(2,[(3,2,3),(2,1,4)]),(2,[(0,1,2),(3,3,4)]),(2,[(0,1,2),(0,2,3)]),(0,[(0,2,3),(2,1,4)]),(2,[(0,1,2),(3,2,3)]),(4,[(3,1,3)]),(1,[(1,2,3)]),(2,[(3,2,3),(2,1,2)]),(2,[(3,2,3),(0,1,2)]),(0,[(3,0,1)]),(4,[(2,1,3),(2,0,4)]),(2,[(2,1,2),(2,3,4)]),(4,[(2,1,3),(0,2,4)]),(1,[(2,2,3)]),(2,[(2,1,2),(0,2,3)]),(4,[(2,1,3),(2,2,3)]),(2,[(2,1,2),(3,2,3)]),(2,[(1,0,3),(0,1,4)]),(1,[(2,0,3),(2,1,4)]),(4,[(2,0,1),(0,1,2)]),(0,[(3,0,1),(0,2,3)]),(2,[(2,2,3),(2,1,4)]),(2,[(0,2,3),(0,1,3)]),(2,[(0,1,3),(0,2,3)]),(2,[(0,1,3),(2,2,3)]),(1,[(1,1,3),(0,2,4)]),(0,[(0,2,3),(0,1,4)]),(1,[(1,1,2),(0,3,4)]),(3,[(1,1,3),(0,2,4)]),(3,[(1,1,3)]),(4,[(2,2,3),(0,1,4)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[]],[1,3,5,7,9,11,13,14,15,17,19,21,28,30],[0,2,4,6,8,10,12,16,18,20,22,23,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x10000000,0x40000000]
def n65_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 338 338 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d0_0 : List (List Nat) := [[w149]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l0_0 : LevelN true n65_T 0 n65_d0_0 :=
  levelZero (by decide +kernel)
def n65_d0 : List (List Nat) := n65_d0_0
theorem n65_l0 : LevelN true n65_T 0 n65_d0 := n65_l0_0
def n65_x0 := toC16 n65_d0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len0 : 1 = n65_d0.length := by decide +kernel
def n65_d1_0 : List (List Nat) := [[w11,w142],[w233,w426]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l1_0 : LevelN true n65_T 1 n65_d1_0 :=
  levelStep_fast (nl := 1) (nx := n65_x0) (hintWords 512 7 [0x2a552]) n65_cfg n65_l0 n65_len0 rfl (by decide +kernel)
def n65_d1 : List (List Nat) := n65_d1_0
theorem n65_l1 : LevelN true n65_T 1 n65_d1 := n65_l1_0
def n65_x1 := toC16 n65_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len1 : 2 = n65_d1.length := by decide +kernel
def n65_d2_0 : List (List Nat) := [[w239,w353,w407],[w147,w239,w432],[w239,w424,w432],[w6,w239,w416],[w11,w143,w453],[w11,w143,w432],[w239,w313,w435],[w235,w426,w447],[w11,w156,w408],[w11,w151,w408],[w234,w426,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l2_0 : LevelN true n65_T 2 n65_d2_0 :=
  levelStep_fast (nl := 2) (nx := n65_x1) (hintWords 512 7 [0x54ea552a9d4aa424]) n65_cfg n65_l1 n65_len1 rfl (by decide +kernel)
def n65_d2 : List (List Nat) := n65_d2_0
theorem n65_l2 : LevelN true n65_T 2 n65_d2 := n65_l2_0
def n65_x2 := toC16 n65_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len2 : 11 = n65_d2.length := by decide +kernel
def n65_d3_0 : List (List Nat) := [[w143,w239,w357,w447],[w110,w239,w408,w447],[w239,w375,w396,w447],[w159,w239,w342,w447],[w239,w340,w408,w447],[w239,w355,w408,w447],[w111,w239,w408,w447],[w107,w159,w239,w447],[w130,w239,w357,w447],[w107,w239,w404,w447],[w26,w143,w279,w447],[w143,w239,w356,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_0 : LevelN true n65_T 3 n65_d3_0 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 2 64 []) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_1 : List (List Nat) := [[w146,w239,w357,w447],[w26,w146,w279,w447],[w239,w356,w408,w447],[w146,w239,w356,w447],[w162,w239,w279,w447],[w239,w356,w428,w447],[w159,w239,w289,w447],[w159,w239,w357,w447],[w105,w159,w239,w447],[w159,w239,w344,w447],[w159,w239,w290,w447],[w58,w159,w239,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_1 : LevelN true n65_T 3 n65_d3_1 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 2 64 []) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_2 : List (List Nat) := [[w239,w279,w319,w447],[w239,w351,w384,w447],[w239,w408,w437,w447],[w239,w314,w357,w447],[w238,w357,w408,w447],[w239,w357,w405,w447],[w272,w357,w408,w447],[w239,w353,w408,w453],[w239,w357,w406,w447],[w239,w354,w408,w447],[w239,w353,w408,w454],[w239,w357,w407,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_2 : LevelN true n65_T 3 n65_d3_2 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0xa95491c8e]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_3 : List (List Nat) := [[w240,w357,w408,w447],[w143,w239,w432,w447],[w163,w239,w408,w447],[w220,w239,w408,w447],[w237,w239,w428,w432],[w194,w239,w408,w447],[w228,w239,w279,w423],[w239,w317,w408,w447],[w239,w325,w408,w423],[w99,w239,w348,w447],[w239,w279,w348,w423],[w93,w239,w278,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_3 : LevelN true n65_T 3 n65_d3_3 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0x13753]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_4 : List (List Nat) := [[w99,w239,w406,w447],[w99,w239,w269,w408],[w4,w99,w239,w408],[w96,w239,w408,w447],[w99,w239,w405,w447],[w3,w239,w428,w432],[w239,w321,w408,w423],[w239,w419,w445,w447],[w239,w276,w382,w403],[w6,w239,w276,w403],[w239,w384,w416,w447],[w239,w421,w434,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_4 : LevelN true n65_T 3 n65_d3_4 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0x92ab55122c54f54]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_5 : List (List Nat) := [[w239,w381,w403,w447],[w143,w239,w436,w447],[w237,w239,w408,w436],[w3,w239,w408,w436],[w239,w406,w436,w447],[w58,w143,w239,w447],[w251,w279,w408,w425],[w239,w251,w321,w408],[w239,w321,w408,w450],[w239,w321,w408,w447],[w237,w239,w321,w408],[w3,w239,w321,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_5 : LevelN true n65_T 3 n65_d3_5 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 256 8 [0xacbf24]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_6 : List (List Nat) := [[w143,w239,w251,w432],[w239,w251,w325,w408],[w239,w251,w408,w432],[w143,w237,w239,w432],[w239,w322,w406,w447],[w54,w143,w239,w431],[w143,w239,w362,w431],[w142,w239,w433,w447],[w143,w239,w431,w453],[w11,w143,w279,w447],[w143,w279,w431,w441],[w11,w143,w279,w431]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_6 : LevelN true n65_T 3 n65_d3_6 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0x55ead566bb5cd554]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_7 : List (List Nat) := [[w143,w239,w431,w432],[w143,w190,w279,w447],[w143,w425,w432,w447],[w26,w143,w432,w447],[w26,w29,w143,w447],[w26,w162,w279,w447],[w143,w162,w279,w447],[w142,w239,w432,w447],[w239,w242,w432,w447],[w143,w239,w432,w450],[w3,w143,w239,w432],[w60,w143,w239,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_7 : LevelN true n65_T 3 n65_d3_7 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0x1a35368b5eaed7]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_8 : List (List Nat) := [[w143,w239,w358,w447],[w26,w143,w388,w447],[w26,w143,w300,w447],[w26,w133,w302,w447],[w26,w130,w279,w447],[w26,w130,w302,w390],[w26,w143,w279,w390],[w161,w239,w279,w447],[w239,w356,w427,w447],[w237,w239,w427,w432],[w146,w237,w239,w432],[w146,w239,w279,w431]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_8 : LevelN true n65_T 3 n65_d3_8 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 256 8 [0x9b]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_9 : List (List Nat) := [[w239,w361,w408,w431],[w233,w239,w408,w453],[w237,w271,w279,w408],[w237,w408,w425,w432],[w29,w237,w408,w425],[w145,w279,w408,w425],[w26,w237,w408,w432],[w233,w239,w408,w432],[w153,w239,w408,w432],[w237,w388,w408,w425],[w237,w300,w408,w425],[w26,w237,w388,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_9 : LevelN true n65_T 3 n65_d3_9 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 256 8 [0x8e8e]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_10 : List (List Nat) := [[w193,w239,w408,w447],[w239,w305,w408,w447],[w239,w318,w408,w447],[w195,w239,w408,w447],[w185,w239,w408,w420],[w232,w239,w279,w447],[w252,w325,w408,w447],[w239,w325,w360,w408],[w239,w313,w433,w447],[w239,w325,w408,w431],[w239,w313,w438,w447],[w239,w325,w408,w435]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_10 : LevelN true n65_T 3 n65_d3_10 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0xac561aed7]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_11 : List (List Nat) := [[w239,w348,w362,w431],[w12,w239,w408,w447],[w239,w408,w431,w443],[w12,w239,w408,w431],[w61,w239,w279,w447],[w239,w279,w348,w440],[w239,w360,w408,w432],[w239,w279,w316,w447],[w239,w279,w314,w435],[w239,w314,w432,w447],[w158,w239,w408,w447],[w235,w239,w406,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_11 : LevelN true n65_T 3 n65_d3_11 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0xaca3a1c90]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_12 : List (List Nat) := [[w11,w239,w408,w453],[w239,w356,w408,w431],[w239,w285,w408,w431],[w11,w239,w408,w432],[w239,w321,w408,w431],[w151,w239,w408,w431],[w214,w279,w408,w447],[w213,w279,w408,w447],[w184,w325,w408,w447],[w239,w280,w417,w447],[w179,w239,w280,w447],[w239,w275,w279,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_12 : LevelN true n65_T 3 n65_d3_12 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0x56eae9088d6aacbf,0x15b4835daf11]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3_13 : List (List Nat) := [[w160,w279,w408,w447],[w146,w239,w432,w447],[w164,w239,w408,w447],[w239,w244,w408,w447],[w144,w239,w432,w447],[w234,w239,w406,w447],[w10,w239,w406,w447],[w239,w241,w408,w432],[w134,w239,w408,w447],[w219,w239,w408,w447],[w239,w379,w432,w447],[w239,w379,w387,w403]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_13 : LevelN true n65_T 3 n65_d3_13 :=
  levelStep_fast (nl := 11) (nx := n65_x2) (hintWords 512 7 [0x29b4d565711c24]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3 : List (List Nat) := (((n65_d3_0 ++ (n65_d3_1 ++ n65_d3_2)) ++ ((n65_d3_3 ++ n65_d3_4) ++ (n65_d3_5 ++ n65_d3_6))) ++ ((n65_d3_7 ++ (n65_d3_8 ++ n65_d3_9)) ++ ((n65_d3_10 ++ n65_d3_11) ++ (n65_d3_12 ++ n65_d3_13))))
theorem n65_l3 : LevelN true n65_T 3 n65_d3 := (LevelN_append (LevelN_append (LevelN_append n65_l3_0 (LevelN_append n65_l3_1 n65_l3_2)) (LevelN_append (LevelN_append n65_l3_3 n65_l3_4) (LevelN_append n65_l3_5 n65_l3_6))) (LevelN_append (LevelN_append n65_l3_7 (LevelN_append n65_l3_8 n65_l3_9)) (LevelN_append (LevelN_append n65_l3_10 n65_l3_11) (LevelN_append n65_l3_12 n65_l3_13))))
def n65_x3 := toC16 n65_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len3 : 168 = n65_d3.length := by decide +kernel
def n65_d4_0 : List (List Nat) := [[w196,w239,w302,w408,w447],[w239,w261,w302,w384,w447],[w114,w239,w302,w408,w447],[w139,w239,w264,w302,w408],[w117,w239,w302,w391,w408],[w239,w264,w302,w384,w408],[w114,w239,w264,w302,w408],[w239,w264,w302,w386,w408],[w112,w239,w302,w408,w447],[w143,w239,w375,w399,w447],[w143,w226,w239,w342,w447],[w140,w239,w375,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6834540d068341a,0x2a75233548341a]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_1 : List (List Nat) := [[w225,w239,w342,w408,w447],[w168,w239,w342,w408,w447],[w239,w375,w399,w428,w447],[w159,w239,w375,w391,w447],[w226,w239,w342,w428,w447],[w226,w239,w375,w384,w447],[w107,w239,w342,w408,w447],[w239,w342,w408,w447,w451],[w2,w239,w342,w408,w447],[w107,w143,w226,w239,w447],[w107,w225,w239,w408,w447],[w107,w239,w408,w447,w451]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_1 : LevelN true n65_T 4 n65_d4_1 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x554d155aa1a2a666,0x55c935215558cd54]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_2 : List (List Nat) := [[w2,w107,w239,w408,w447],[w107,w168,w239,w408,w447],[w107,w226,w239,w428,w447],[w124,w140,w239,w408,w447],[w124,w159,w239,w391,w447],[w124,w226,w239,w384,w447],[w124,w218,w239,w408,w447],[w36,w124,w239,w408,w447],[w107,w130,w226,w239,w447],[w26,w139,w302,w408,w447],[w125,w139,w239,w408,w447],[w132,w226,w239,w302,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_2 : LevelN true n65_T 4 n65_d4_2 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6ab249ac9a0d758,0x24926b470]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_3 : List (List Nat) := [[w139,w159,w239,w302,w447],[w107,w130,w239,w408,w447],[w107,w137,w239,w408,w447],[w107,w239,w408,w447,w449],[w1,w107,w239,w408,w447],[w107,w239,w255,w408,w447],[w109,w139,w239,w408,w447],[w139,w202,w239,w408,w447],[w139,w302,w408,w425,w447],[w32,w139,w239,w408,w447],[w143,w239,w357,w408,w447],[w143,w225,w239,w279,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_3 : LevelN true n65_T 4 n65_d4_3 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1a0e01a24926b759,0x576b87a]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_4 : List (List Nat) := [[w143,w168,w239,w279,w447],[w143,w239,w302,w357,w447],[w143,w226,w239,w357,w447],[w143,w239,w279,w357,w447],[w143,w239,w357,w447],[w72,w143,w239,w279,w447],[w26,w226,w279,w408,w447],[w125,w239,w399,w408,w447],[w146,w226,w239,w279,w447],[w168,w225,w239,w279,w408],[w226,w239,w356,w408,w447],[w225,w239,w357,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_4 : LevelN true n65_T 4 n65_d4_4 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x5700152101a0d066,0x574926600578001a,0x2bd58]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_5 : List (List Nat) := [[w26,w140,w302,w408,w447],[w26,w225,w279,w408,w447],[w239,w374,w398,w408,w447],[w140,w239,w374,w408,w447],[w225,w239,w341,w408,w447],[w108,w225,w239,w408,w447],[w125,w239,w398,w408,w447],[w125,w140,w239,w408,w447],[w108,w140,w239,w408,w447],[w48,w140,w239,w408,w447],[w146,w225,w239,w279,w447],[w162,w239,w302,w391,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_5 : LevelN true n65_T 4 n65_d4_5 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x58035600d582be00,0x58ac35f00068341a]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_6 : List (List Nat) := [[w225,w239,w279,w428,w447],[w225,w239,w302,w384,w447],[w239,w302,w356,w408,w447],[w225,w239,w356,w408,w447],[w239,w279,w356,w408,w447],[w239,w356,w408,w447],[w71,w239,w279,w408,w447],[w168,w239,w357,w408,w447],[w168,w239,w279,w428,w447],[w168,w239,w302,w384,w447],[w168,w237,w239,w279,w408],[w239,w279,w327,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_6 : LevelN true n65_T 4 n65_d4_6 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x576c7610d002c563,0x21c0160]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_7 : List (List Nat) := [[w59,w239,w279,w408,w447],[w168,w239,w279,w403,w408],[w159,w239,w302,w399,w447],[w159,w226,w239,w279,w447],[w121,w159,w239,w391,w447],[w51,w159,w239,w391,w447],[w132,w159,w239,w302,w447],[w38,w159,w239,w302,w447],[w159,w239,w279,w302,w447],[w159,w239,w279,w391,w447],[w159,w239,w279,w447],[w41,w159,w239,w302,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_7 : LevelN true n65_T 4 n65_d4_7 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x59acf66acd96c800,0x3bda6cd68]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_8 : List (List Nat) := [[w85,w159,w239,w391,w447],[w239,w302,w357,w428,w447],[w226,w239,w357,w428,w447],[w239,w279,w357,w428,w447],[w239,w357,w428,w447],[w72,w239,w279,w428,w447],[w226,w239,w276,w384,w447],[w84,w226,w239,w384,w447],[w237,w239,w357,w408,w447],[w226,w239,w325,w408,w447],[w155,w239,w357,w408,w447],[w72,w239,w357,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_8 : LevelN true n65_T 4 n65_d4_8 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1a0d0683454aca77,0x5b2bc68b5da8d068,0x16d0009ed843]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_9 : List (List Nat) := [[w239,w357,w408,w447,w451],[w2,w239,w357,w408,w447],[w239,w357,w362,w408,w447],[w78,w239,w357,w408,w447],[w93,w239,w357,w408,w447],[w239,w357,w408,w447,w453],[w100,w239,w357,w408,w447],[w239,w279,w353,w408,w447],[w235,w239,w357,w408,w447],[w239,w357,w408,w447,w452],[w3,w239,w357,w408,w447],[w239,w348,w357,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_9 : LevelN true n65_T 4 n65_d4_9 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x5c2da68005beaf6e,0x5811668b9582e200,0x5bcd173345484f71]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_10 : List (List Nat) := [[w54,w239,w357,w408,w447],[w239,w353,w357,w408,w447],[w239,w357,w408,w447,w454],[w5,w239,w357,w408,w447],[w59,w239,w357,w408,w447],[w239,w357,w403,w408,w447],[w7,w239,w357,w408,w447],[w189,w226,w279,w408,w447],[w226,w239,w279,w314,w447],[w72,w189,w279,w408,w447],[w72,w239,w279,w314,w447],[w239,w279,w326,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_10 : LevelN true n65_T 4 n65_d4_10 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1c12068badd2e970,0x5b40000b6802dd76,0]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_11 : List (List Nat) := [[w226,w272,w279,w408,w447],[w239,w268,w279,w408,w447],[w183,w239,w279,w408,w447],[w226,w279,w408,w425,w447],[w226,w239,w408,w432,w447],[w239,w302,w311,w408,w447],[w239,w246,w391,w408,w447],[w99,w237,w239,w408,w447],[w237,w239,w279,w403,w428],[w237,w239,w279,w408,w423],[w237,w239,w298,w391,w403],[w237,w239,w302,w384,w403]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_11 : LevelN true n65_T 4 n65_d4_11 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x242ee6b24a2c9370,0x269377a4cde51778,0x1369b]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_12 : List (List Nat) := [[w177,w239,w391,w408,w447],[w202,w239,w384,w408,w447],[w202,w239,w391,w408,w423],[w218,w239,w298,w408,w447],[w218,w239,w302,w408,w423],[w228,w239,w279,w428,w447],[w228,w239,w302,w384,w447],[w228,w239,w302,w391,w423],[w239,w325,w408,w428,w447],[w99,w155,w239,w408,w447],[w155,w239,w279,w408,w423],[w239,w302,w428,w432,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_12 : LevelN true n65_T 4 n65_d4_12 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x5f2f83b198ec677b,0x5f94033505f9417d,0x48a712002f83b]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_13 : List (List Nat) := [[w99,w239,w362,w408,w447],[w239,w279,w348,w428,w447],[w239,w279,w362,w408,w423],[w78,w93,w239,w428,w447],[w78,w99,w239,w408,w447],[w78,w239,w279,w408,w423],[w189,w239,w279,w428,w447],[w92,w239,w279,w428,w447],[w239,w279,w287,w428,w447],[w93,w100,w239,w428,w447],[w95,w239,w279,w408,w447],[w239,w279,w281,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_13 : LevelN true n65_T 4 n65_d4_13 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1df0180bf9a2fe00,0x1df0226122b0403e]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_14 : List (List Nat) := [[w99,w239,w408,w447,w453],[w99,w100,w239,w408,w447],[w99,w239,w272,w408,w447],[w54,w99,w239,w408,w447],[w95,w99,w239,w408,w447],[w99,w239,w408,w447,w448],[w0,w99,w239,w408,w447],[w99,w239,w281,w408,w447],[w99,w239,w408,w447,w452],[w3,w99,w239,w408,w447],[w239,w278,w279,w408,w447],[w100,w239,w279,w408,w423]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_14 : LevelN true n65_T 4 n65_d4_14 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1deff84c1a2f0477,0x2bd45863be147582,0x6b02b0]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_15 : List (List Nat) := [[w26,w239,w279,w428,w447],[w239,w279,w428,w432,w447],[w239,w403,w428,w432,w447],[w239,w428,w432,w447],[w29,w239,w403,w428,w447],[w239,w279,w408,w442,w447],[w239,w279,w408,w423,w425],[w141,w239,w279,w408,w423],[w239,w279,w408,w423,w442],[w95,w239,w279,w408,w423],[w86,w239,w391,w403,w447],[w239,w298,w403,w445,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_15 : LevelN true n65_T 4 n65_d4_15 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x914e2453892b87a,0x915987bd2b2ee90,0x29d58ac560915824,0x621343b5a1c048ac,0x9312243ba6af83b]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_16 : List (List Nat) := [[w36,w239,w298,w403,w447],[w239,w298,w390,w391,w403],[w90,w239,w302,w391,w403],[w239,w301,w302,w384,w403],[w130,w239,w276,w408,w447],[w93,w239,w276,w384,w447],[w239,w276,w382,w408,w447],[w239,w276,w408,w447,w455],[w6,w239,w276,w408,w447],[w45,w239,w276,w408,w447],[w239,w276,w384,w403,w447],[w84,w239,w384,w403,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_16 : LevelN true n65_T 4 n65_d4_16 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1dd458a1229d6e24,0x93178ac662d7277]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_17 : List (List Nat) := [[w239,w302,w382,w384,w403],[w239,w277,w384,w408,w447],[w26,w239,w302,w384,w447],[w239,w384,w403,w434,w447],[w32,w239,w384,w403,w447],[w239,w428,w434,w445,w447],[w239,w388,w403,w428,w447],[w207,w239,w391,w408,w423],[w223,w239,w302,w408,w423],[w143,w239,w279,w414,w447],[w237,w239,w279,w408,w414],[w239,w302,w408,w436,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_17 : LevelN true n65_T 4 n65_d4_17 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6371224c7635458a,0x570763b5ee3958ac,0xbf00640018f]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_18 : List (List Nat) := [[w239,w279,w408,w436,w447],[w239,w408,w414,w436,w447],[w239,w408,w436,w447],[w18,w239,w408,w414,w447],[w94,w239,w279,w408,w447],[w239,w408,w439,w446,w447],[w23,w239,w408,w439,w447],[w239,w389,w408,w414,w447],[w20,w239,w408,w446,w447],[w20,w23,w239,w408,w447],[w18,w23,w239,w408,w447],[w8,w23,w239,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_18 : LevelN true n65_T 4 n65_d4_18 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6431eac0d2fd68bf,0x2b158bf562b32591,0x68341a0d2b034ac]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_19 : List (List Nat) := [[w143,w159,w239,w279,w447],[w143,w239,w279,w284,w447],[w25,w143,w279,w447,w452],[w3,w25,w143,w279,w447],[w25,w146,w239,w279,w447],[w25,w239,w325,w408,w447],[w78,w239,w284,w408,w447],[w100,w239,w284,w408,w447],[w239,w279,w283,w408,w447],[w25,w239,w279,w314,w447],[w101,w239,w279,w408,w447],[w251,w302,w391,w408,w425]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_19 : LevelN true n65_T 4 n65_d4_19 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x652d48b0058ab993]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_20 : List (List Nat) := [[w143,w279,w408,w425,w447],[w143,w228,w239,w279,w447],[w141,w239,w251,w279,w408],[w143,w239,w321,w408,w447],[w141,w279,w408,w425,w447],[w239,w334,w393,w408,w447],[w223,w239,w334,w408,w447],[w141,w239,w307,w408,w447],[w207,w239,w393,w408,w447],[w207,w223,w239,w408,w447],[w141,w191,w239,w408,w447],[w191,w223,w239,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_20 : LevelN true n65_T 4 n65_d4_20 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x65b2a00ca0032800,0x6b2e1acbe500195,0xcb8683453]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_21 : List (List Nat) := [[w64,w223,w239,w408,w447],[w141,w228,w239,w279,w447],[w141,w237,w239,w279,w408],[w239,w302,w321,w408,w447],[w141,w239,w321,w408,w447],[w239,w279,w321,w408,w447],[w239,w321,w408,w447],[w53,w239,w279,w408,w447],[w143,w239,w251,w279,w403],[w155,w239,w251,w279,w408],[w239,w279,w365,w408,w447],[w79,w239,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_21 : LevelN true n65_T 4 n65_d4_21 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6801984d290001a,0x66c019acbe673195,0x87]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_22 : List (List Nat) := [[w100,w239,w251,w279,w408],[w239,w251,w279,w403,w408],[w143,w237,w239,w279,w403],[w143,w239,w325,w408,w447],[w26,w143,w279,w302,w447],[w143,w239,w302,w432,w447],[w54,w239,w322,w408,w447],[w93,w143,w239,w322,w447],[w239,w322,w362,w408,w447],[w93,w239,w322,w408,w447],[w239,w322,w408,w447,w453],[w239,w279,w320,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_22 : LevelN true n65_T 4 n65_d4_22 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x2833a9ace003281a,0x65c000000344499b,0x32f9e]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_23 : List (List Nat) := [[w143,w272,w279,w408,w447],[w143,w239,w279,w348,w447],[w54,w143,w239,w433,w447],[w54,w272,w279,w408,w447],[w54,w239,w279,w348,w447],[w239,w279,w363,w408,w447],[w54,w78,w239,w408,w447],[w54,w100,w239,w408,w447],[w143,w239,w362,w433,w447],[w78,w93,w143,w239,w447],[w143,w239,w243,w279,w447],[w143,w235,w239,w279,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_23 : LevelN true n65_T 4 n65_d4_23 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x67ea46aa9000d400,0xeb415245a940000,0x549ab52]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_24 : List (List Nat) := [[w143,w239,w433,w447,w453],[w143,w239,w279,w431,w447],[w143,w239,w279,w431],[w143,w189,w279,w408,w447],[w93,w143,w272,w279,w447],[w93,w143,w189,w279,w447],[w143,w189,w239,w279,w447],[w92,w143,w239,w279,w447],[w143,w239,w279,w287,w447],[w93,w100,w143,w239,w447],[w180,w239,w279,w408,w447],[w102,w239,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_24 : LevelN true n65_T 4 n65_d4_24 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x3474577d1ddf45a1,0x680499f123615077,0x5a8d4d1d369748d1,0x346b45ddf4e6b]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_25 : List (List Nat) := [[w26,w143,w279,w408,w447],[w143,w239,w408,w432,w447],[w143,w279,w403,w425,w447],[w26,w143,w239,w279,w447],[w26,w143,w279,w403,w447],[w26,w143,w279,w447],[w143,w239,w279,w432,w447],[w143,w239,w403,w432,w447],[w143,w239,w432,w447],[w29,w143,w239,w403,w447],[w143,w169,w239,w279,w447],[w143,w227,w239,w279,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_25 : LevelN true n65_T 4 n65_d4_25 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6a6c55cd42b33890,0x241a2d1126b357aa,0x6bf5dad562b353a8,0x1c2eed1d36c33b9a,0xd936b63aa]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_26 : List (List Nat) := [[w143,w239,w279,w288,w447],[w239,w302,w306,w408,w447],[w26,w143,w391,w434,w447],[w26,w32,w143,w391,w447],[w26,w143,w302,w445,w447],[w26,w36,w143,w302,w447],[w26,w162,w302,w391,w447],[w143,w162,w302,w391,w447],[w26,w130,w302,w391,w447],[w26,w222,w302,w391,w447],[w26,w143,w279,w391,w447],[w26,w41,w143,w302,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_26 : LevelN true n65_T 4 n65_d4_26 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6d755b4d56cd1626,0x57371b6dbedb59ab]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_27 : List (List Nat) := [[w26,w85,w143,w391,w447],[w26,w143,w302,w390,w391],[w143,w239,w434,w445,w447],[w143,w239,w388,w403,w447],[w161,w239,w302,w391,w447],[w225,w239,w279,w427,w447],[w225,w239,w302,w383,w447],[w237,w239,w356,w408,w447],[w98,w237,w239,w408,w447],[w237,w239,w279,w403,w427],[w237,w239,w297,w391,w403],[w237,w239,w302,w383,w403]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_27 : LevelN true n65_T 4 n65_d4_27 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x5df662abbee36f5c,0x26f7761dd6e775b9,0x1369b]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_28 : List (List Nat) := [[w24,w146,w239,w279,w447],[w146,w237,w239,w279,w403],[w239,w279,w323,w408,w447],[w55,w239,w279,w408,w447],[w146,w239,w279,w433,w447],[w93,w146,w239,w279,w447],[w237,w239,w336,w394,w408],[w155,w237,w239,w309,w408],[w155,w185,w237,w239,w408],[w228,w237,w239,w279,w408],[w237,w239,w302,w325,w408],[w155,w237,w239,w325,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_28 : LevelN true n65_T 4 n65_d4_28 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x38d401adeb8779b9,0x718c140a0]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_29 : List (List Nat) := [[w237,w239,w279,w325,w408],[w237,w239,w325,w408],[w57,w237,w239,w279,w408],[w237,w279,w302,w408,w425],[w237,w239,w302,w408,w432],[w77,w239,w361,w408,w447],[w100,w237,w239,w361,w408],[w78,w239,w361,w408,w447],[w239,w361,w408,w433,w447],[w239,w279,w347,w408,w447],[w237,w239,w279,w324,w408],[w77,w184,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_29 : LevelN true n65_T 4 n65_d4_29 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x136245014540a0,0x14000b06fac000]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_30 : List (List Nat) := [[w239,w279,w315,w408,w447],[w77,w239,w279,w324,w408],[w77,w239,w362,w408,w447],[w77,w93,w239,w408,w447],[w100,w237,w239,w362,w408],[w233,w239,w279,w408,w447],[w154,w239,w279,w408,w447],[w237,w239,w279,w408,w431],[w239,w270,w279,w408,w447],[w187,w239,w279,w408,w447],[w92,w237,w239,w279,w408],[w93,w100,w237,w239,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_30 : LevelN true n65_T 4 n65_d4_30 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x6fc3560761ddd600,0x24077bd3b8937ce1,0x121c01d8687677]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_31 : List (List Nat) := [[w100,w237,w273,w279,w408],[w237,w239,w273,w279,w408],[w100,w184,w237,w279,w408],[w237,w239,w274,w279,w408],[w237,w239,w279,w408,w425],[w237,w279,w403,w408,w425],[w237,w279,w408,w425],[w26,w237,w279,w403,w408],[w237,w239,w279,w408,w432],[w237,w239,w403,w408,w432],[w237,w239,w408,w432],[w29,w237,w239,w403,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_31 : LevelN true n65_T 4 n65_d4_31 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x70d33c2e0a6466aa,0x705588b4d893889a,0x71b8bbcdda4121c4,0x70876904da433b7a]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_32 : List (List Nat) := [[w239,w302,w337,w408,w447],[w136,w239,w302,w408,w447],[w237,w391,w408,w425,w434],[w32,w237,w391,w408,w425],[w237,w302,w408,w425,w445],[w36,w237,w302,w408,w425],[w145,w302,w391,w408,w425],[w237,w279,w391,w408,w425],[w41,w237,w302,w408,w425],[w85,w237,w391,w408,w425],[w26,w237,w391,w408,w434],[w237,w239,w408,w434,w445]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_32 : LevelN true n65_T 4 n65_d4_32 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x70f85c8e171c341a,0x487255cae]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_33 : List (List Nat) := [[w237,w239,w388,w403,w408],[w208,w239,w391,w408,w447],[w223,w239,w336,w408,w447],[w141,w239,w309,w408,w447],[w239,w309,w408,w415,w447],[w239,w332,w391,w408,w447],[w239,w336,w385,w408,w447],[w17,w239,w309,w408,w447],[w228,w239,w309,w408,w447],[w185,w239,w309,w408,w447],[w202,w223,w239,w408,w447],[w141,w185,w239,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_33 : LevelN true n65_T 4 n65_d4_33 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x38f95ca487278e45,0x11796e3e5f2ca7ca,0x39830]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_34 : List (List Nat) := [[w185,w239,w408,w415,w447],[w202,w239,w385,w408,w447],[w17,w185,w239,w408,w447],[w185,w228,w239,w408,w447],[w207,w218,w239,w408,w447],[w218,w239,w299,w408,w447],[w185,w216,w239,w408,w447],[w185,w239,w408,w422,w447],[w21,w185,w239,w408,w447],[w170,w185,w239,w408,w447],[w218,w239,w295,w408,w447],[w218,w239,w302,w408,w420]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_34 : LevelN true n65_T 4 n65_d4_34 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0xc39c30180ef9a30,0x39c30]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_35 : List (List Nat) := [[w192,w218,w239,w408,w447],[w207,w239,w394,w408,w447],[w232,w239,w302,w391,w447],[w141,w239,w279,w415,w447],[w155,w239,w321,w408,w447],[w141,w239,w325,w408,w447],[w239,w325,w408,w415,w447],[w239,w299,w394,w408,w447],[w228,w239,w302,w385,w447],[w17,w228,w239,w279,w447],[w155,w239,w282,w408,w447],[w17,w239,w325,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_35 : LevelN true n65_T 4 n65_d4_35 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x66060e3e7f3c3430,0xc1c77ce786b37cd,0x5fb99d0]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_36 : List (List Nat) := [[w228,w239,w325,w408,w447],[w239,w279,w359,w408,w447],[w74,w239,w279,w408,w447],[w57,w239,w325,w408,w447],[w239,w325,w362,w408,w447],[w239,w325,w408,w433,w447],[w93,w239,w325,w408,w447],[w239,w279,w313,w408,w447],[w239,w313,w325,w408,w447],[w239,w325,w408,w438,w447],[w33,w239,w325,w408,w447],[w74,w239,w325,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_36 : LevelN true n65_T 4 n65_d4_36 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x74941d10074400e1,0x753a5973ba83a797,0x283abd4]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_37 : List (List Nat) := [[w155,w239,w279,w360,w408],[w57,w273,w279,w408,w447],[w239,w279,w350,w408,w447],[w57,w239,w279,w360,w408],[w150,w239,w279,w408,w447],[w236,w239,w279,w408,w447],[w155,w239,w279,w408,w431],[w182,w239,w279,w408,w447],[w103,w239,w279,w408,w447],[w239,w302,w339,w408,w447],[w221,w239,w302,w408,w447],[w239,w302,w358,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_37 : LevelN true n65_T 4 n65_d4_37 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0xc32e00e880001d1,0x1dc60bf1274dc230,0xd0687630]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_38 : List (List Nat) := [[w239,w324,w362,w408,w447],[w78,w239,w348,w408,w447],[w235,w239,w362,w408,w447],[w239,w348,w362,w433,w447],[w239,w362,w408,w431,w447],[w239,w362,w408,w431],[w100,w273,w362,w408,w447],[w100,w184,w362,w408,w447],[w184,w239,w362,w408,w447],[w100,w239,w348,w408,w447],[w100,w239,w360,w362,w408],[w239,w279,w348,w444,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_38 : LevelN true n65_T 4 n65_d4_38 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1a034283406940a0,0x1a0482448243afd6,0x767b068341a3ada0,0x3b7dabf9c0d037]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_39 : List (List Nat) := [[w239,w279,w346,w408,w447],[w62,w239,w279,w408,w447],[w239,w279,w348,w403,w447],[w37,w239,w279,w348,w447],[w239,w279,w362,w408,w440],[w34,w54,w239,w279,w447],[w56,w239,w279,w408,w447],[w239,w279,w360,w403,w408],[w239,w362,w408,w432,w447],[w239,w279,w408,w443,w447],[w35,w239,w279,w408,w447],[w252,w279,w362,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_39 : LevelN true n65_T 4 n65_d4_39 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x768efdb45c092f60,0x9121dcb02b077dc,0x770d25c768b]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_40 : List (List Nat) := [[w227,w279,w362,w408,w447],[w239,w279,w366,w408,w447],[w239,w279,w349,w408,w447],[w72,w239,w279,w410,w447],[w78,w93,w239,w410,w447],[w78,w239,w279,w408,w435],[w9,w239,w279,w314,w447],[w78,w93,w239,w314,w447],[w239,w279,w312,w408,w447],[w82,w239,w279,w408,w447],[w239,w279,w314,w403,w447],[w37,w239,w279,w314,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_40 : LevelN true n65_T 4 n65_d4_40 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x1dcd1dd341a1161a,0x22fbe97cbf7bbbde]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_41 : List (List Nat) := [[w93,w239,w324,w408,w447],[w76,w239,w279,w408,w447],[w239,w279,w324,w403,w408],[w78,w93,w272,w408,w447],[w78,w239,w272,w408,w447],[w78,w93,w189,w408,w447],[w239,w279,w408,w409,w447],[w10,w239,w279,w408,w447],[w78,w239,w408,w432,w447],[w83,w239,w279,w408,w447],[w73,w239,w279,w408,w447],[w78,w252,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_41 : LevelN true n65_T 4 n65_d4_41 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x22d2ea01f2fe190b,0x1a14090cbf7d58bf,0x8b]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_42 : List (List Nat) := [[w78,w227,w279,w408,w447],[w78,w239,w288,w408,w447],[w157,w239,w279,w408,w447],[w235,w239,w408,w447,w453],[w239,w241,w279,w408,w447],[w239,w279,w408,w441,w447],[w11,w239,w279,w408,w447],[w233,w239,w279,w408,w431],[w239,w279,w408,w431,w441],[w11,w239,w279,w408,w431],[w150,w239,w279,w408,w431],[w239,w408,w431,w432]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_42 : LevelN true n65_T 4 n65_d4_42 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x7837e1a181dcee1a,0x78b46bf3d44077e1,0x76349c5de89049e3,0x7974a9054243c890,0x763cbc5d32b049e6,0x24048904824121e7,0x90]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_43 : List (List Nat) := [[w72,w272,w279,w408,w447],[w93,w239,w269,w279,w408],[w239,w269,w272,w279,w408],[w239,w269,w279,w408,w447],[w239,w269,w279,w408],[w4,w239,w272,w279,w408],[w100,w239,w272,w408,w447],[w54,w189,w279,w408,w447],[w181,w239,w279,w408,w447],[w93,w239,w408,w432,w447],[w92,w239,w279,w287,w408],[w239,w271,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_43 : LevelN true n65_T 4 n65_d4_43 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x610663bc1a2ee1e8,0x2400030567a11633,0x1df000024]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_44 : List (List Nat) := [[w190,w239,w279,w408,w447],[w92,w239,w408,w432,w447],[w92,w239,w274,w279,w447],[w93,w100,w239,w287,w408],[w239,w279,w364,w408,w447],[w75,w239,w279,w408,w447],[w239,w279,w287,w403,w408],[w93,w184,w239,w408,w447],[w93,w100,w239,w412,w447],[w93,w100,w239,w274,w447],[w77,w273,w279,w408,w447],[w239,w267,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_44 : LevelN true n65_T 4 n65_d4_44 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x440d026000034e6b,0x7a46a263b9a800da,0x9290]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_45 : List (List Nat) := [[w57,w184,w279,w408,w447],[w100,w239,w279,w417,w447],[w100,w179,w239,w279,w447],[w184,w239,w279,w417,w447],[w179,w184,w239,w279,w447],[w179,w239,w279,w408,w447],[w179,w239,w279,w447],[w92,w239,w279,w412,w447],[w14,w239,w274,w279,w447],[w239,w279,w352,w408,w447],[w81,w239,w279,w408,w447],[w239,w356,w403,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_45 : LevelN true n65_T 4 n65_d4_45 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x2bcd6aff5ab3d5e9,0x2814526f6fb559ec,0x25c44b0]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_46 : List (List Nat) := [[w225,w279,w408,w425,w447],[w225,w239,w408,w432,w447],[w29,w225,w239,w408,w447],[w239,w408,w425,w432,w447],[w29,w239,w408,w425,w447],[w97,w239,w279,w408,w447],[w26,w141,w279,w408,w447],[w26,w239,w408,w432,w447],[w26,w29,w239,w408,w447],[w239,w279,w285,w408,w447],[w239,w321,w403,w408,w447],[w141,w239,w408,w432,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_46 : LevelN true n65_T 4 n65_d4_46 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x2b383a8f8fc3dfee,0x24159ee1df0920ac,0x25c45aa387135290,0x339f1]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_47 : List (List Nat) := [[w29,w141,w239,w408,w447],[w234,w239,w279,w408,w447],[w151,w239,w279,w408,w447],[w239,w403,w408,w431,w432],[w234,w239,w408,w432,w447],[w239,w408,w432,w443,w447],[w10,w239,w408,w432,w447],[w151,w239,w408,w432,w447],[w80,w239,w279,w408,w447],[w227,w239,w358,w408,w447],[w239,w279,w358,w408,w447],[w239,w358,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_47 : LevelN true n65_T 4 n65_d4_47 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x2404863cbb56c1f0,0x2b121f348717e424,0x2b120905624159d8,0x6bcff5480935bf4,0xd91a36468]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_48 : List (List Nat) := [[w106,w227,w239,w408,w447],[w188,w239,w279,w408,w447],[w104,w239,w279,w408,w447],[w239,w302,w338,w403,w447],[w37,w239,w302,w338,w447],[w65,w239,w302,w408,w447],[w173,w239,w302,w408,w447],[w49,w239,w302,w408,w447],[w239,w302,w308,w403,w408],[w239,w256,w302,w408,w447],[w125,w239,w408,w445,w447],[w36,w125,w239,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_48 : LevelN true n65_T 4 n65_d4_48 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x9076633b8815e68,0x51d16700d0684d30,0x25c3433]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_49 : List (List Nat) := [[w140,w302,w408,w425,w447],[w140,w239,w408,w434,w447],[w32,w140,w239,w408,w447],[w160,w302,w391,w408,w447],[w165,w239,w391,w408,w447],[w225,w239,w388,w408,w447],[w239,w245,w391,w408,w447],[w239,w388,w408,w425,w447],[w26,w239,w388,w408,w447],[w207,w239,w408,w445,w447],[w36,w207,w239,w408,w447],[w223,w239,w408,w434,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_49 : LevelN true n65_T 4 n65_d4_49 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x7dfec22fb7b92ff6,0x727665d151748bc7,0x7dd2e1a]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_50 : List (List Nat) := [[w32,w223,w239,w408,w447],[w141,w239,w388,w408,w447],[w29,w239,w388,w408,w447],[w239,w379,w388,w403,w447],[w28,w239,w388,w403,w447],[w239,w387,w388,w403,w408],[w22,w29,w239,w408,w447],[w29,w239,w250,w408,w447],[w36,w205,w239,w408,w447],[w16,w29,w239,w408,w447],[w29,w229,w239,w408,w447],[w36,w122,w239,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_50 : LevelN true n65_T 4 n65_d4_50 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 512 7 [0x7e7f14c29fdc4497,0x42d2e70fcd38e024,0x97]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4_51 : List (List Nat) := [[w239,w376,w400,w408,w447],[w138,w239,w376,w408,w447],[w227,w239,w343,w408,w447],[w123,w239,w400,w408,w447],[w123,w138,w239,w408,w447],[w106,w138,w239,w408,w447],[w46,w138,w239,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_51 : LevelN true n65_T 4 n65_d4_51 :=
  levelStep_fast (nl := 168) (nx := n65_x3) (hintWords 128 9 [0x3468d6435a0d68]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4 : List (List Nat) := (((((n65_d4_0 ++ (n65_d4_1 ++ n65_d4_2)) ++ (n65_d4_3 ++ (n65_d4_4 ++ n65_d4_5))) ++ ((n65_d4_6 ++ (n65_d4_7 ++ n65_d4_8)) ++ ((n65_d4_9 ++ n65_d4_10) ++ (n65_d4_11 ++ n65_d4_12)))) ++ (((n65_d4_13 ++ (n65_d4_14 ++ n65_d4_15)) ++ (n65_d4_16 ++ (n65_d4_17 ++ n65_d4_18))) ++ ((n65_d4_19 ++ (n65_d4_20 ++ n65_d4_21)) ++ ((n65_d4_22 ++ n65_d4_23) ++ (n65_d4_24 ++ n65_d4_25))))) ++ ((((n65_d4_26 ++ (n65_d4_27 ++ n65_d4_28)) ++ (n65_d4_29 ++ (n65_d4_30 ++ n65_d4_31))) ++ ((n65_d4_32 ++ (n65_d4_33 ++ n65_d4_34)) ++ ((n65_d4_35 ++ n65_d4_36) ++ (n65_d4_37 ++ n65_d4_38)))) ++ (((n65_d4_39 ++ (n65_d4_40 ++ n65_d4_41)) ++ (n65_d4_42 ++ (n65_d4_43 ++ n65_d4_44))) ++ ((n65_d4_45 ++ (n65_d4_46 ++ n65_d4_47)) ++ ((n65_d4_48 ++ n65_d4_49) ++ (n65_d4_50 ++ n65_d4_51))))))
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n65_l4_0 (LevelN_append n65_l4_1 n65_l4_2)) (LevelN_append n65_l4_3 (LevelN_append n65_l4_4 n65_l4_5))) (LevelN_append (LevelN_append n65_l4_6 (LevelN_append n65_l4_7 n65_l4_8)) (LevelN_append (LevelN_append n65_l4_9 n65_l4_10) (LevelN_append n65_l4_11 n65_l4_12)))) (LevelN_append (LevelN_append (LevelN_append n65_l4_13 (LevelN_append n65_l4_14 n65_l4_15)) (LevelN_append n65_l4_16 (LevelN_append n65_l4_17 n65_l4_18))) (LevelN_append (LevelN_append n65_l4_19 (LevelN_append n65_l4_20 n65_l4_21)) (LevelN_append (LevelN_append n65_l4_22 n65_l4_23) (LevelN_append n65_l4_24 n65_l4_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n65_l4_26 (LevelN_append n65_l4_27 n65_l4_28)) (LevelN_append n65_l4_29 (LevelN_append n65_l4_30 n65_l4_31))) (LevelN_append (LevelN_append n65_l4_32 (LevelN_append n65_l4_33 n65_l4_34)) (LevelN_append (LevelN_append n65_l4_35 n65_l4_36) (LevelN_append n65_l4_37 n65_l4_38)))) (LevelN_append (LevelN_append (LevelN_append n65_l4_39 (LevelN_append n65_l4_40 n65_l4_41)) (LevelN_append n65_l4_42 (LevelN_append n65_l4_43 n65_l4_44))) (LevelN_append (LevelN_append n65_l4_45 (LevelN_append n65_l4_46 n65_l4_47)) (LevelN_append (LevelN_append n65_l4_48 n65_l4_49) (LevelN_append n65_l4_50 n65_l4_51))))))
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 619 = n65_d4.length := by decide +kernel
def n65_d5_0 : List (List Nat) := [[w175,w239,w302,w391,w408,w447],[w209,w239,w302,w391,w408,w447],[w176,w226,w239,w302,w391,w447],[w25,w176,w239,w302,w391,w447],[w176,w239,w302,w391,w403,w447],[w37,w176,w239,w302,w391,w447],[w178,w186,w239,w302,w408,w447],[w186,w239,w302,w408,w447],[w199,w239,w302,w391,w408,w447],[w178,w237,w239,w302,w391,w408],[w139,w201,w239,w302,w408,w447],[w201,w239,w302,w384,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_0 : LevelN true n65_T 5 n65_d5_0 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x4c24a90004622,0x984024150a04e20,0xc06033198cc6400,0xc864341a0c85c32,0x341a1b8006a33]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_1 : List (List Nat) := [[w201,w239,w302,w391,w408,w423],[w201,w218,w239,w302,w408,w447],[w239,w302,w391,w408,w418,w447],[w36,w201,w239,w302,w408,w447],[w210,w239,w302,w391,w408,w447],[w239,w261,w302,w391,w428,w447],[w143,w239,w261,w302,w391,w447],[w113,w239,w261,w302,w408,w447],[w113,w239,w302,w408,w447],[w239,w260,w302,w391,w408,w447],[w126,w239,w302,w391,w408,w447],[w155,w239,w264,w302,w391,w408]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_1 : LevelN true n65_T 5 n65_d5_1 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x688a4411090663b,0x7c00a98687426,0x12c924926130961a,0x12c984c2592c9821,0x4c24aa0009a22,0x10ca241]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_2 : List (List Nat) := [[w116,w239,w302,w391,w408,w447],[w239,w264,w302,w391,w403,w408],[w37,w239,w264,w302,w391,w408],[w226,w239,w264,w302,w391,w408],[w239,w264,w302,w391,w408,w428],[w25,w239,w264,w302,w391,w408],[w143,w239,w264,w302,w391,w408],[w239,w260,w264,w302,w391,w408],[w239,w264,w302,w391,w408,w430],[w27,w239,w264,w302,w391,w408],[w116,w239,w264,w302,w391,w408],[w119,w139,w239,w302,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_2 : LevelN true n65_T 5 n65_d5_2 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x14ca241121146a53,0x1044f55288688226,0xa0a357208687556,0x154495828868823e,0x1606a2628d64821a,0x3555]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_3 : List (List Nat) := [[w119,w239,w302,w384,w408,w447],[w119,w239,w302,w391,w408,w423],[w119,w218,w239,w302,w408,w447],[w239,w302,w391,w408,w413,w447],[w36,w119,w239,w302,w408,w447],[w127,w239,w302,w391,w408,w447],[w70,w226,w302,w391,w408,w447],[w174,w226,w239,w302,w408,w447],[w139,w197,w239,w302,w408,w447],[w139,w226,w239,w375,w408,w447],[w139,w239,w375,w408,w447],[w143,w226,w239,w375,w391,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_3 : LevelN true n65_T 5 n65_d5_3 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x104ba1aab972a61b,0xa8482212090343b,0x18cc800ad1343463,0x12c92050009c0026,0x124926624868381a,0x56ccc66331249649,0x15c]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_4 : List (List Nat) := [[w225,w239,w375,w391,w408,w447],[w168,w239,w375,w391,w408,w447],[w226,w239,w375,w391,w428,w447],[w226,w239,w342,w408,w447],[w124,w139,w239,w302,w408,w447],[w107,w226,w239,w408,w447],[w124,w139,w226,w239,w408,w447],[w124,w139,w239,w408,w447],[w124,w143,w226,w239,w391,w447],[w124,w143,w239,w391,w408,w447],[w124,w225,w239,w391,w408,w447],[w124,w168,w239,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_4 : LevelN true n65_T 5 n65_d5_4 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x586c15faf574cc4d,0x198cc662b1a6c762,0xa6b849b2124cc66,0x1a4d362afd9acb5e,0x1984e1a24800935c,0x5a6d03eb38a0d466,0x126ce6a355b2d76a,0x1989249249249266,0x5b49368338f89367,0x16b]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_5 : List (List Nat) := [[w124,w226,w239,w391,w428,w447],[w124,w237,w239,w391,w408,w447],[w124,w155,w239,w391,w408,w447],[w124,w239,w391,w403,w408,w447],[w107,w139,w226,w239,w408,w447],[w47,w139,w226,w239,w408,w447],[w130,w139,w226,w239,w302,w447],[w139,w143,w226,w239,w302,w447],[w139,w143,w239,w302,w408,w447],[w139,w225,w239,w302,w408,w447],[w139,w168,w239,w302,w408,w447],[w139,w226,w239,w302,w428,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_5 : LevelN true n65_T 5 n65_d5_5 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x10cda481bdbedd6c,0x5c4926f37092e049,0x14cc4924dc89266,0x5ced0721f016cf72,0x2ed75b65aee84b]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_6 : List (List Nat) := [[w107,w139,w239,w302,w408,w447],[w107,w139,w239,w408,w447],[w47,w139,w239,w408,w447],[w139,w212,w239,w302,w408,w447],[w130,w139,w239,w302,w408,w447],[w137,w139,w239,w302,w408,w447],[w139,w239,w255,w302,w408,w447],[w139,w237,w239,w302,w408,w447],[w139,w155,w239,w302,w408,w447],[w139,w239,w293,w302,w408,w447],[w139,w239,w301,w302,w408,w447],[w139,w239,w302,w403,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_6 : LevelN true n65_T 5 n65_d5_6 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x124d46625868964b,0x5e0924924ddc9249,0x68924925deef579,0x12ef658bc5dce649,0x5f496433a0146f7c,0x5cefc7539090341a,0x2fe4b]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_7 : List (List Nat) := [[w143,w226,w239,w279,w408,w447],[w143,w225,w239,w302,w391,w447],[w143,w168,w239,w302,w391,w447],[w143,w226,w239,w279,w302,w447],[w143,w226,w239,w279,w447],[w26,w226,w302,w391,w408,w447],[w125,w226,w239,w391,w408,w447],[w140,w226,w239,w302,w408,w447],[w146,w226,w239,w302,w391,w447],[w168,w225,w239,w302,w391,w408],[w225,w226,w239,w279,w408,w447],[w26,w225,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_7 : LevelN true n65_T 5 n65_d5_7 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x1e8ee771f600ec73,0x1411830060b027b,0x61708763b9ccee00,0x5cc0182c0d9f0f86,0x5d312272499b107c,0x628016dae89c0a00,0x6284f8cc41cb1600,0x638018b3f606d18d,0x31e7c]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_8 : List (List Nat) := [[w225,w239,w374,w391,w408,w447],[w125,w225,w239,w391,w408,w447],[w140,w225,w239,w302,w408,w447],[w140,w239,w302,w408,w447],[w146,w225,w239,w302,w391,w447],[w225,w239,w302,w391,w428,w447],[w225,w239,w279,w302,w408,w447],[w225,w239,w279,w408,w447],[w168,w226,w239,w279,w408,w447],[w168,w239,w302,w391,w428,w447],[w168,w237,w239,w302,w391,w408],[w168,w239,w279,w302,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_8 : LevelN true n65_T 5 n65_d5_8 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x6532619c9647204d,0x65b2b91c764c0195,0x660f6000d65c341a,0x64341ace66f3599,0x67b3a1a3fe3c3419,0x203301a0d64f419f,0x5af4282c0e69038b,0x69001a3d11fb1782,0xd064321a]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_9 : List (List Nat) := [[w168,w239,w279,w408,w447],[w168,w239,w302,w391,w403,w408],[w159,w226,w239,w302,w391,w447],[w159,w239,w302,w391,w447],[w226,w239,w279,w302,w428,w447],[w226,w239,w279,w428,w447],[w226,w239,w302,w384,w447],[w226,w237,w239,w279,w408,w447],[w202,w226,w239,w391,w408,w447],[w218,w226,w239,w302,w408,w447],[w155,w226,w239,w279,w408,w447],[w226,w239,w302,w357,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_9 : LevelN true n65_T 5 n65_d5_9 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x69b4a1a420301483,0x1f716860c0590a1a,0xfda73f69305a2,0x6a6eda8b7586eba7,0x6c35faed6eb357aa,0x6d11077d76cf65b1,0x6c0efa9b66df6db5,0x1dcee773b9e3459a,0x5d5136fb1a203677,0x1c9147ddcee3479b,0x628efa4458df7483,0x1d0197d1809cda2f,0x6f04fbb465c06427,0x60c9227469984e43,5]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_10 : List (List Nat) := [[w239,w302,w357,w408,w447],[w226,w239,w279,w357,w408,w447],[w226,w239,w357,w408,w447],[w239,w279,w357,w408,w447],[w239,w357,w408,w447],[w72,w226,w239,w279,w408,w447],[w72,w239,w279,w408,w447],[w226,w239,w279,w362,w408,w447],[w78,w226,w239,w279,w408,w447],[w93,w226,w239,w279,w408,w447],[w100,w226,w239,w279,w408,w447],[w226,w239,w279,w403,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_10 : LevelN true n65_T 5 n65_d5_10 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x307b313a351a27,0x9d1a66001980066,0x2344e8d13a344e8d,0x1a0d1852489f7a27,0x6370d80c21244e49,0x610d068da6877fbe,0xf0043813f078027,0x1a04fbd0e6176a04,0x23f8827e189f8427,0x699168be291c1e0e,0x6d8d066139a381c6,0x6f391c7dd61b0068,0x73799cbe509cd1c9,0x7444268e81a39fce,0x77a78713ef7a466,0x22f4091ea198cdbd,0xa035c0c3edfaa8b,0x707a477108f1261c,0x747ac2123928381a,0x7634dd7d025035c2,0x1c8ea7d1273c35c4,0x76b11d9d3a2d2a85,39]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_11 : List (List Nat) := [[w226,w302,w372,w391,w408,w447],[w239,w302,w373,w391,w408,w447],[w66,w239,w302,w391,w408,w447],[w226,w302,w391,w408,w425,w447],[w32,w226,w239,w391,w408,w447],[w36,w226,w239,w302,w408,w447],[w237,w239,w279,w408,w428,w447],[w237,w239,w298,w391,w408,w447],[w237,w239,w302,w384,w408,w447],[w237,w239,w302,w391,w403,w428],[w237,w239,w302,w391,w408,w423],[w202,w239,w391,w408,w428,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_11 : LevelN true n65_T 5 n65_d5_11 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x4a66139984e1a,0x9cdfdcecdf84fdb,0x5c530273aa16fe97,0x77bba374d264ef9a,0xdc379bf00dd17df,0x77cb7e1f0778c1e1,0xafc830f1f88563a]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_12 : List (List Nat) := [[w218,w239,w302,w408,w428,w447],[w228,w239,w302,w391,w428,w447],[w155,w239,w279,w408,w428,w447],[w155,w239,w298,w391,w408,w447],[w155,w239,w302,w384,w408,w447],[w155,w239,w302,w391,w408,w423],[w99,w239,w302,w408,w447],[w239,w279,w302,w403,w428,w447],[w239,w279,w302,w408,w423,w447],[w239,w279,w302,w408,w423],[w239,w279,w362,w408,w428,w447],[w78,w239,w279,w408,w428,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_12 : LevelN true n65_T 5 n65_d5_12 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 512 7 [0x277cc32f2a15383a,0x79cee3af57a7d1e7,0x7b3d6434e27d3c85,0x28c87e5510ad428b,0x11487e80da713de3,0x297d800f4f9949e4,0xe8000052a954c00,0x29874a61d0e94ca6,0x9049ed530e94c3a,0x68321a45a695024,0x11476454d1147619,0xec8a3b522907645,0x68d0451d9147645,0x11cb459549dfdfee,0x6be23e3bedd55f0,0x283e7f2]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_13 : List (List Nat) := [[w93,w239,w279,w428,w447],[w99,w239,w279,w408,w447],[w99,w239,w408,w447],[w100,w239,w279,w408,w428,w447],[w239,w279,w403,w428,w447],[w239,w279,w408,w423,w447],[w239,w279,w408,w423],[w239,w298,w391,w403,w447],[w90,w239,w302,w391,w408,w447],[w239,w301,w302,w384,w408,w447],[w239,w301,w302,w391,w403,w428],[w239,w301,w302,w391,w408,w423]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_13 : LevelN true n65_T 5 n65_d5_13 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x1dc282ac777d1b7,0x1dc947c43a7d9f5,0xe8770681a0e81a,0x11c4600c771ddf7,0xf0ad040591dc01,0xe9f922c8b7e00d,0xe8770e83a7c9ee,0x7c9fb0e9fa0e877,0x1dc771dc3a7f5fc,0x1de01801ff7f83a,0x80e02774771dca5,0x7d4771dc771ddeb,0x7de041dc777e077,0x8199a22e057ec1a,0x82207269de1dc95,0x9077091f582a09,0x1dc8c2b8a81dc24,0x22c9a22c772c877,0x77c8502cb30248b,0x6a0b069ec2689a,0x56052b8ae0edf8,0x2689a1dc8305cb5,0x7cdf00ec9f1dc77,0x77c771dca41dc3b,0xec770ee0d26a0c,0x1de0f0ee0e0ec77,0x90b67807726877,0x1b4448402409024,0x2da1384a112d824,0x8503a2c0a52d81b,0x854242a2148541a,0xec19]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_14 : List (List Nat) := [[w130,w239,w302,w384,w408,w447],[w239,w276,w302,w384,w408,w447],[w239,w276,w384,w408,w447],[w42,w239,w302,w384,w408,w447],[w84,w239,w384,w408,w447],[w239,w302,w382,w384,w408,w447],[w45,w239,w302,w384,w408,w447],[w239,w302,w384,w403,w447],[w26,w239,w302,w391,w428,w447],[w239,w391,w403,w428,w434,w447],[w32,w239,w391,w403,w428,w447],[w36,w239,w302,w403,w428,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_14 : LevelN true n65_T 5 n65_d5_14 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x68a32e01b85889,0x6e216288a2288a3,0x28a171dca528c77,0x86a19860a21dca2,0x28c1a288778721b,0x2ea1d2e9b9288a2,0x66e1b87ca387a18,0x921c0905c78620,0x1721588a2187424,0x2c81b1721e1d0bb,0x88623882061f07a,0x8886d8286e11224,0xbe848748286f]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_15 : List (List Nat) := [[w239,w302,w391,w408,w423,w425],[w141,w239,w302,w391,w408,w423],[w239,w296,w302,w391,w408,w423],[w15,w239,w302,w391,w408,w423],[w143,w239,w302,w391,w414,w447],[w237,w239,w302,w391,w408,w414],[w239,w279,w302,w408,w414,w447],[w239,w279,w408,w414,w447],[w239,w391,w408,w414,w439,w447],[w20,w239,w391,w408,w414,w447],[w239,w301,w302,w391,w408,w414],[w23,w239,w302,w408,w414,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_15 : LevelN true n65_T 5 n65_d5_15 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x898a4894458305b,0x89c7b0ec3b835e9,0x681a8a4418a000,0x1dc8c2fc1906819,0x8a00c1fc0a1f627,0x6a2c8ae2a0688c,0x54c12fe2e06a2d,0x1dc772309f05cc2,0x8b46d8c6308bc83,0x8b4bf066338c819,0x2338c000]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_16 : List (List Nat) := [[w23,w239,w302,w408,w447],[w143,w159,w239,w302,w391,w447],[w25,w143,w239,w279,w302,w447],[w25,w143,w239,w279,w447],[w25,w146,w239,w302,w391,w447],[w25,w237,w239,w279,w408,w447],[w25,w202,w239,w391,w408,w447],[w25,w218,w239,w302,w408,w447],[w25,w155,w239,w279,w408,w447],[w239,w279,w284,w408,w447],[w25,w239,w279,w362,w408,w447],[w25,w78,w239,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_16 : LevelN true n65_T 5 n65_d5_16 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x8d81a8d41a06a34,0x1e4776c2361ddae,0x30c7789c771de37,0x314838e9998e638,0x8e8778a08b1f4c6,0xa23b248280a0c1,0x101c0081d8f028,0xa0771dc3c8dc77,0x40c71640d8f428,0x1a01a8b88b22e3e,0x8f01c0e4c80f027,0x23f1dc1a]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_17 : List (List Nat) := [[w25,w100,w239,w279,w408,w447],[w239,w302,w303,w391,w408,w447],[w143,w302,w372,w391,w408,w447],[w143,w239,w265,w302,w391,w408],[w143,w302,w391,w408,w425,w447],[w143,w207,w239,w391,w408,w447],[w143,w223,w239,w302,w408,w447],[w143,w228,w239,w302,w391,w447],[w141,w239,w251,w302,w391,w408],[w141,w143,w239,w279,w408,w447],[w141,w302,w391,w408,w425,w447],[w141,w239,w334,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_17 : LevelN true n65_T 5 n65_d5_17 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x6a3d8b87790077,0x904000f83e00028,0x906430003e0fa42,0x9164232a4414c00,0x90400910cb90c3e,0x924539224708e46]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_18 : List (List Nat) := [[w141,w207,w239,w391,w408,w447],[w141,w223,w239,w302,w408,w447],[w223,w239,w302,w408,w447],[w141,w228,w239,w302,w391,w447],[w141,w237,w239,w302,w391,w408],[w141,w239,w279,w302,w408,w447],[w141,w239,w279,w408,w447],[w143,w239,w251,w279,w408,w447],[w143,w239,w251,w302,w391,w403],[w155,w239,w251,w302,w391,w408],[w239,w251,w279,w302,w408,w447],[w239,w251,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_18 : LevelN true n65_T 5 n65_d5_18 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x920009324b92819,0x9381a06a4d9324b,0x1045b2924f0001a,0x64190681a94650,0x94e52068b39181a,0x93c1a06a4c95654,0x334cb940cc91086,0x95a563398132e44,0x641906a5714c00,0x27c0b33c0914c1a,0x6a599601a95ccb,0x21644200180587d,0x32e5b968cb]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_19 : List (List Nat) := [[w239,w251,w302,w391,w403,w408],[w143,w237,w239,w279,w408,w447],[w143,w237,w239,w302,w391,w403],[w143,w202,w239,w391,w408,w447],[w143,w218,w239,w302,w408,w447],[w143,w155,w239,w279,w408,w447],[w143,w239,w279,w302,w403,w447],[w37,w143,w239,w279,w302,w447],[w143,w239,w279,w322,w408,w447],[w239,w279,w322,w408,w447],[w54,w143,w239,w279,w408,w447],[w54,w239,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_19 : LevelN true n65_T 5 n65_d5_19 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x9409a14e5b00241,0x9705b970776048b,0x27cca340850f83e,0x90c770fa5d95c8b,0x3465f9787a09024,0x7e600f826098cb,0x43e9898734a61,0xfa6011c5f00c59,0x3c0e2443e99263,0x7a5922c8b9941c,0x9a6680fa6099e66,0x9548f9a8c998046,0x1a26c0fa6b22c8b,0x26d0f83e]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_20 : List (List Nat) := [[w143,w239,w279,w362,w408,w447],[w78,w143,w239,w279,w408,w447],[w143,w239,w279,w433,w447],[w93,w143,w239,w279,w408,w447],[w93,w143,w239,w279,w447],[w100,w143,w239,w279,w408,w447],[w143,w239,w279,w403,w408,w447],[w143,w239,w279,w403,w447],[w37,w143,w239,w279,w447],[w70,w143,w302,w391,w408,w447],[w239,w302,w333,w391,w408,w447],[w50,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_20 : LevelN true n65_T 5 n65_d5_20 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x34c471641e06a62,0x1dd870e87799e6e,0xf8d41de6f9b01a,0x9b8279c01a9a01a,0x9c877358779c43e,0x1dc779d2731dc3e,0x9d6660781c08047,0xf81a1dc7706a63,0x9de7661c1a61c20,0x1de7a9e4d21de78,0xf81a0fa61068d9,0x9667c9567b0fa6f,0x22e6d068779e67d,0x1f4ca1e8859ee5a,0x9fc779fa4296c8b,0x90242f0771dc3e,0x2658122c7a22c99,0xa06806065622c8b,0xa168432e5ca0e82,0x1dccb34679a1e86,0xa2a891de88248ce,0x98dc1dcdb1dc77,0xf8250f88b22c26,0x3e0028b]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_21 : List (List Nat) := [[w143,w239,w301,w302,w391,w403],[w26,w143,w302,w391,w408,w447],[w32,w143,w239,w391,w408,w447],[w36,w143,w239,w302,w408,w447],[w143,w302,w391,w403,w425,w447],[w26,w143,w239,w302,w391,w447],[w26,w143,w302,w391,w403,w447],[w26,w143,w302,w391,w447],[w143,w239,w391,w403,w434,w447],[w32,w143,w239,w391,w403,w447],[w36,w143,w239,w302,w403,w447],[w143,w169,w239,w302,w391,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_21 : LevelN true n65_T 5 n65_d5_21 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xa003e0fa7e34424,0xa368ca0a816647b,0xa4e92a4690a3e8e,0xa5e96a5683a525e,0xa1e99a628c0a87c,0xa228f2fa87a346f]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_22 : List (List Nat) := [[w143,w227,w239,w302,w391,w447],[w125,w237,w239,w391,w408,w447],[w140,w237,w239,w302,w408,w447],[w225,w239,w302,w391,w427,w447],[w225,w237,w239,w279,w408,w447],[w237,w239,w279,w408,w427,w447],[w237,w239,w297,w391,w408,w447],[w237,w239,w302,w383,w408,w447],[w237,w239,w302,w391,w403,w427],[w24,w146,w239,w302,w391,w447],[w24,w237,w239,w279,w408,w447],[w146,w237,w239,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_22 : LevelN true n65_T 5 n65_d5_22 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xa6e9a0dc37a24da,0x69037a748c20e9c,0xdc801de9b6629b,0xa8037381dfa7e9e,0xa829fa843706e9c,0x8a0921f6a2a6aa1,0x660e0940b5a8877,0xa8ea2]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_23 : List (List Nat) := [[w146,w237,w239,w302,w391,w403],[w146,w239,w279,w302,w408,w447],[w146,w239,w279,w408,w447],[w155,w237,w239,w336,w391,w408],[w155,w202,w237,w239,w391,w408],[w155,w218,w237,w239,w302,w408],[w228,w237,w239,w302,w391,w408],[w155,w237,w239,w279,w302,w408],[w155,w237,w239,w279,w408],[w237,w239,w279,w302,w403,w408],[w237,w239,w279,w361,w408,w447],[w239,w279,w361,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_23 : LevelN true n65_T 5 n65_d5_23 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x1c81a0641906aa3,0xa96a4068c502006,0x5c162147d6601a,0x32ea7a9a3a628cc,0xc041aa6a838ccb,0xab000aaeaa032aa,0x3888b0000903041,0x942aaac2afabaad,0x29024090e522eab,0xdc9b26c41acab1,0xdeb037eb414ab3,0xb00439c020feb5,0xadcaa2a837adab3,0x4c123a2a51dc77,80]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_24 : List (List Nat) := [[w77,w237,w239,w279,w408,w447],[w77,w239,w279,w408,w447],[w237,w239,w279,w362,w408,w447],[w78,w237,w239,w279,w408,w447],[w237,w239,w279,w408,w433,w447],[w93,w237,w239,w279,w408,w447],[w100,w237,w239,w279,w408],[w237,w239,w279,w403,w408],[w239,w302,w371,w391,w408,w447],[w69,w239,w302,w391,w408,w447],[w91,w237,w239,w302,w391,w408],[w237,w239,w293,w302,w391,w403]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_24 : LevelN true n65_T 5 n65_d5_24 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x28037aceb83a436,0x1dda037ab30b6b9,0xdebc3aabbae877,0xaf01a280a0af437,0x3b42cac08baf8ec,0x6ab5ae08b0d8e7,0xafea61dc1aad8a0,0x22ec1242c01dc77,0x22ec4b0ea5b09a0,0x6ac5a9c77af41a,0xb1ec606ab014437,0xb26c437c8bb22b0,0x6837ad01a3b88b,0x3bc8bb14370debe,0x1dca41dddf09024,0xb2aa31dc77a7e50,0x971de942cdb32cb,0x26ec4b46d0b3ece,0xb48372d8e022c9b,0x104240dc530dc00,0x9b]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_25 : List (List Nat) := [[w239,w248,w302,w391,w408,w447],[w230,w239,w302,w391,w408,w447],[w237,w239,w302,w391,w408,w411],[w31,w237,w239,w302,w391,w403],[w237,w239,w302,w391,w408,w425],[w237,w302,w391,w403,w408,w425],[w237,w302,w391,w408,w425],[w26,w237,w302,w391,w403,w408],[w237,w239,w391,w403,w408,w434],[w32,w237,w239,w391,w403,w408],[w36,w237,w239,w302,w403,w408],[w155,w239,w257,w302,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_25 : LevelN true n65_T 5 n65_d5_25 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x11437b4c0013437,0xb28601049b09037,0x182d7b5ad5b52cb,0xb6edab32d9ac6d8,0xb72d4116dcb345b,0xb54f2106d1b7add,0xc80c002d73ced1,0xc01a]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_26 : List (List Nat) := [[w118,w218,w239,w302,w408,w447],[w155,w218,w239,w336,w408,w447],[w218,w239,w336,w408,w447],[w141,w239,w336,w391,w408,w447],[w239,w336,w391,w408,w415,w447],[w17,w239,w336,w391,w408,w447],[w228,w239,w336,w391,w408,w447],[w155,w239,w309,w408,w447],[w202,w218,w239,w302,w408,w447],[w155,w202,w218,w239,w408,w447],[w202,w218,w239,w408,w447],[w141,w202,w239,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_26 : LevelN true n65_T 5 n65_d5_26 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xc03038c1a0c050,0xb7ce338c300c830,0xb8ee2b8453b80e3,0x3d6e6b9445b90e3,0x38ce338ce338c42,0xb96e2b8430b9c30,0x3d6a910441aa6e6,0x6830000303d4f5,0xc0300c0300c0e3,0xba6e80c2e338c30]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_27 : List (List Nat) := [[w202,w239,w391,w408,w415,w447],[w17,w202,w239,w391,w408,w447],[w202,w228,w239,w391,w408,w447],[w155,w185,w239,w408,w447],[w141,w218,w239,w302,w408,w447],[w218,w239,w302,w408,w415,w447],[w17,w218,w239,w302,w408,w447],[w218,w228,w239,w302,w408,w447],[w155,w185,w218,w239,w408,w447],[w63,w155,w218,w239,w408,w447],[w185,w218,w239,w302,w408,w447],[w185,w218,w239,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_27 : LevelN true n65_T 5 n65_d5_27 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xbb1e4bac30b7eea,0xcc3338c4338eed,0xceaabb6ecbaae9,0xc89f0cc330ceaa,0xbbc32216eaba6ee,0xc03038eedbb1e6,0xc81a0c83238c30,0xbc0300cc300c0e3,0xc0303daf3bcaf1,48]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_28 : List (List Nat) := [[w63,w218,w239,w408,w447],[w128,w218,w239,w302,w408,w447],[w216,w218,w239,w302,w408,w447],[w218,w239,w302,w408,w422,w447],[w21,w218,w239,w302,w408,w447],[w170,w218,w239,w302,w408,w447],[w218,w239,w293,w302,w408,w447],[w31,w218,w239,w302,w408,w447],[w155,w207,w239,w391,w408,w447],[w155,w223,w239,w302,w408,w447],[w141,w239,w302,w391,w415,w447],[w141,w155,w239,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_28 : LevelN true n65_T 5 n65_d5_28 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xbc01a0c0300c032,0xbc80cbd432bd2f1,0x38c1a06af3bd832,0x300010eeebdc30,0x27ef9be043ba2e0,0xba6fb95c43be89a,0x25093ef9]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_29 : List (List Nat) := [[w155,w239,w279,w408,w415,w447],[w155,w239,w299,w391,w408,w447],[w155,w239,w302,w385,w408,w447],[w17,w228,w239,w302,w391,w447],[w17,w155,w239,w279,w408,w447],[w155,w228,w239,w279,w408,w447],[w228,w239,w279,w302,w408,w447],[w228,w239,w279,w408,w447],[w155,w239,w302,w325,w408,w447],[w239,w302,w325,w408,w447],[w155,w239,w279,w325,w408,w447],[w155,w239,w325,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_29 : LevelN true n65_T 5 n65_d5_29 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x38c861def9baafc,0xbaee410eefbf430,0xbe043bf81b03000,0xc0099216ff7a6fe,0xbfc77bb3017b043,0xaaeff93eedc08c2,0x27005068190641a,0x6b04c0c1a01cca,0x204170587d2164f,0x1f87e1faab90de7,0xab03010cf738c43,0xab0433dcf710c0c,0xe3000e3000a0,0x3dc433dc433dce3,0xc14433dca03dca0,0xc0a0282ae0c043,0xc0b01bf2fb0c043,0x280a0ab6af282ad,0xa0]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_30 : List (List Nat) := [[w239,w279,w325,w408,w447],[w239,w325,w408,w447],[w57,w155,w239,w279,w408,w447],[w57,w239,w279,w408,w447],[w155,w239,w279,w362,w408,w447],[w78,w155,w239,w279,w408,w447],[w155,w239,w279,w408,w433,w447],[w93,w155,w239,w279,w408,w447],[w239,w302,w331,w391,w408,w447],[w52,w239,w302,w391,w408,w447],[w167,w239,w302,w391,w408,w447],[w148,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_30 : LevelN true n65_T 5 n65_d5_30 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x3e00110ca0c1843,0xc1450282ae18403,0x280a0c2043c1c43,0xc10771df09280a0,0x280430b013048ea,0x9763b7a9bb280a0,0x38ca0280a0abca0,0x280a0c370cc2f0a,0x280a0280a0280a0,0x10f05c38e33b02e,0x38ce3c144fc3eb0,0x3a311c40771de55,0x3e02e06b062aab0,0x280e922f0e3e450,0x1dc77c481ac1c1a,0xc13159548bc5313,0x38c4338c1ac2316,0x10ce310f17000b6,0x43c600008ce3]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_31 : List (List Nat) := [[w239,w279,w302,w408,w425,w447],[w26,w239,w279,w302,w408,w447],[w239,w302,w403,w408,w432,w447],[w239,w302,w408,w432,w447],[w239,w252,w279,w302,w408,w447],[w227,w239,w279,w302,w408,w447],[w78,w239,w362,w408,w447],[w239,w362,w408,w433,w447],[w100,w239,w362,w408,w447],[w239,w279,w348,w362,w408,w447],[w239,w279,w348,w408,w447],[w239,w279,w362,w408,w444,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_31 : LevelN true n65_T 5 n65_d5_31 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x290190681906ab1,0x9787a068190641a,0x90243e82408824,0x3e82425c9009015,0x242b297ded090fa,0x90243e8fa090fa,0x2200022000fa,0x3e8fa240fa3e822,0x9024240fa24090,0xc641a0641906890,0x3681a064190681a,0x1a000008033f01a,0xc6c1a3f71aaf068,0x1a01a3f8a02826c,0xc74681a068c726e,0x19868700681a068,0x68ff240901a068,0xaf0681a31fc7868,0x22c8baf322c8720,0x4001a1a0683acaa,0x9b7232aabe06901,0x3fdc022caa22f24,0x9e6ac94c7c771b,0x7bc1e01ca90171b,0x3c667246603667,0x9c271a02707027,0x22f2611e6ac8c27,0x7b83eca728c9c8b,0xaaca8471df25]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_32 : List (List Nat) := [[w34,w239,w279,w362,w408,w447],[w54,w239,w279,w362,w408,w447],[w239,w279,w360,w362,w408,w447],[w239,w279,w360,w408,w447],[w57,w239,w279,w362,w408,w447],[w239,w279,w362,w403,w408,w447],[w37,w239,w279,w362,w408,w447],[w72,w78,w239,w279,w408,w447],[w78,w239,w279,w408,w410,w447],[w9,w78,w239,w279,w408,w447],[w78,w239,w279,w314,w408,w447],[w239,w279,w314,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_32 : LevelN true n65_T 5 n65_d5_32 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xcac771a08f1a0ff,0xcae6a9b0599883a,0xc44aa40f24af100,0xc38aa0b80b41009,0xdcaa0b01337811,0x14311cb0771df26,0xc44f8c19052ab2d,0xc98240901acb8aa,0xcb477ca255cc32f,0x1dc6806b32cc48b,0x1df2909b341df33,0x1a1d4cd5c10a03c,0x7c906cd8911df35,0x1a3372823c09c1c,0x41b38750adce077,0x20c801821ce66c,0x11c0f3240d8fdd2,0x22f3a071d40f83e,0xcf73ccec8b]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_33 : List (List Nat) := [[w77,w78,w239,w279,w408,w447],[w78,w239,w279,w324,w408,w447],[w239,w279,w324,w408,w447],[w78,w93,w239,w408,w447],[w78,w239,w279,w403,w408,w447],[w37,w78,w239,w279,w408,w447],[w235,w239,w279,w408,w447],[w152,w239,w279,w408,w447],[w239,w279,w408,w431,w447],[w239,w279,w408,w431],[w72,w93,w239,w279,w408,w447],[w93,w239,w272,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_33 : LevelN true n65_T 5 n65_d5_33 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xaeca0af2b541ce7,0x424a0282bb4231a,0x4280a0d843c68a0,0x280e3044a0ae00c,0xcf843140a004ce3,0x1df3a10ca0280a0,0x283400b2bbcfc77,0x6a6c1dca51ddf2,0xaf7391dc77cd90d,0x6b439b342d073e,0x6826f7c4a028106,0x22f3c1df3ad1744,0x1dca00901ad1b40,0xd2f4ad27481df47,0xf07709b3d1dc1a,0x9c1c1986671801,0xe4d53542701404,0xd308b22ebf02271,0x1dc7709c2709f1c,0x9f4d1dc279c477,0x4473240416477,0x22f120145a43c08,0x1dc770f83ed388b,0xd3ebf9cc770931e,0xc5090242c1c4b50,0x88111dc2409024,0x91122401308890,0x240902409024090,0x911405d1305424,0x91151dc7724090,0x1dc2409024c7c24,0xd46741dc771dc77,0x902409354d4f52,0x90770902409116,0x902424090d5424,0xf9c211c2424024,0x1a81d9a75674f56,0x68d91dd0d9db41,0x45f57]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_34 : List (List Nat) := [[w239,w272,w279,w408,w447],[w54,w93,w239,w279,w408,w447],[w93,w189,w239,w279,w408,w447],[w189,w239,w279,w408,w447],[w92,w93,w239,w279,w408,w447],[w92,w239,w279,w408,w447],[w93,w239,w279,w287,w408,w447],[w239,w279,w287,w408,w447],[w93,w100,w239,w408,w447],[w93,w239,w279,w403,w408,w447],[w77,w100,w239,w279,w408,w447],[w100,w239,w273,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_34 : LevelN true n65_T 5 n65_d5_34 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0xeb420e83a9a447,0x7f0590043a999d6,0x1c0612804294a5,0xd6c8bd6b59d601e,0xe83a1ab1622c8b,0xd766909e630735c,0x1dd0dd75d311868,0x71d39df43068d9,0x7d0210103c46001,0xb0c200802801c06,0x744280a35e22c8b,0xd75f466759e1f4,0xd85a00936045c24,0xd902208b63d8a55,0xb12797d51bd811a,0x471170902409117,0xd947747517d8026,0x9e9f6c5b67d9ac3,0x98264541347811,0x480180591f09917,0x22d1745f6844b60,0x6a6dd707722d21,0xaf76522c8b45d22,0x6b6b1dc77dab69,0x44917b167b7dd1d,0xda08b4911f46523,0x10caa1402406b5f,0xb70fdb0a0ae76c,0x3b81a4048bb1b20]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_35 : List (List Nat) := [[w239,w273,w279,w408,w447],[w57,w100,w239,w279,w408,w447],[w100,w184,w239,w279,w408,w447],[w184,w239,w279,w408,w447],[w92,w100,w239,w279,w408,w447],[w100,w239,w279,w408,w412,w447],[w14,w100,w239,w279,w408,w447],[w100,w239,w274,w279,w408,w447],[w239,w274,w279,w408,w447],[w225,w239,w279,w403,w408,w447],[w239,w279,w403,w408,w425,w447],[w239,w279,w408,w425,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_35 : LevelN true n65_T 5 n65_d5_35 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x3b2c741505c3c50,0x11253e0013b0ec,0x145059f4771df6d,0xb02e02cec02851,0xae44fdbb0f0dca0,0xdc36f4048b0cf6e,0xb2b9b23213b81a,0x41ce73aceb3a401,0x1dc771df7176004,0x2c0a0db74dcf72,0x3a50741d07c8831,0x454330cf6941ce9,0x9024d937509890,0x48b6a46877dd470,0x1dc90091174488b,0xd776d912709b76,0xde3777636b22d22,0x4652903528b267d,0x5c1647d12d900f,0x4a1280d4350d52a,0x69c9921424de528,0x91b7adf37b63f7a,0x2f07fdfb7db2e80,0x21642764ef1dc8b,0x2689ab309ab2a46,0x1875dfc1acbc1a,0x28a42920c01cca,0x9f02c9a]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_36 : List (List Nat) := [[w26,w239,w279,w403,w408,w447],[w26,w239,w279,w408,w447],[w141,w239,w279,w403,w408,w447],[w239,w279,w403,w408,w432,w447],[w239,w279,w408,w432,w447],[w239,w403,w408,w432,w447],[w239,w408,w432,w447],[w29,w239,w403,w408,w447],[w92,w239,w279,w403,w408,w447],[w239,w252,w279,w408,w447],[w227,w239,w279,w408,w447],[w239,w279,w288,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_36 : LevelN true n65_T 5 n65_d5_36 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x63cef1dc8b2f0b3,0x63f82e06cda0b80,0x1c81ad17830687d,0x1e87a2300701a06,0x819883000b02883,0xe10c1306839fa81,0xe024696c921f424,0x936309024e1b85,0x4ac8b25c9009024,0x9346cb8244b024,0xe2345cbf87a1207,0x909009024242ce,0x936344b5f09024,0x240902409024090,0x3d19038b4240b4,0x240124591609024,0xe1781df77b45413,0x24090242cfa1608,0x240902b09709097,0xe24ac2409024024,0x9fcac824ac76890,0x2438de338be2a86,0x2409024090242d0,0x88240909024090,0x243552409024090,0x88220909024090,0xdfb7c1c0241c070,0x1c2d1a1e0ae1b82,0x1c0701c10b1c070,0xda12847c2242c70,0xd27311dc9f09363,0xccc1a32ccb1dc77,0x212d2780506b8e,0x20c772140b028cc,0xe4b48e4790e3c1a,0x368da248050681a,0x2c0a1f408a24c6,0x1dc771df4acc881,0x987e1dc7e1fa89,0x1df94d2333e4f4b,0x9877098774568a,0x4b80d0991745c26,0x491b0408721d17,0x44813]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_37 : List (List Nat) := [[w239,w302,w338,w372,w408,w447],[w239,w302,w338,w408,w447],[w239,w302,w370,w391,w408,w447],[w239,w302,w372,w391,w403,w447],[w37,w239,w302,w372,w391,w447],[w239,w302,w330,w391,w408,w447],[w239,w266,w302,w391,w408,w447],[w198,w239,w302,w391,w408,w447],[w91,w239,w302,w391,w403,w408],[w36,w239,w293,w302,w408,w447],[w36,w239,w293,w302,w403,w447],[w239,w247,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_37 : LevelN true n65_T 5 n65_d5_37 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x28d2f000a34bc1a,0x28ca3168a24bca2,0xdf96e54a34bd2f,0x2d825e5424090b6,0x431b4e3e5826,0x4d3ad0514f97,0x68240010736b98,0xdd3626024]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_38 : List (List Nat) := [[w239,w249,w302,w391,w403,w447],[w135,w231,w239,w302,w408,w447],[w135,w239,w302,w408,w447],[w166,w239,w302,w391,w408,w447],[w239,w302,w391,w408,w429,w447],[w19,w239,w302,w391,w408,w447],[w30,w239,w302,w408,w411,w447],[w30,w239,w302,w408,w447],[w31,w36,w239,w302,w403,w447],[w239,w302,w368,w391,w408,w447],[w68,w239,w302,w308,w408,w447],[w239,w302,w308,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_38 : LevelN true n65_T 5 n65_d5_38 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x4f13c12c1a00024,0x4f04b0844b12449,0x10ce34f04b12d3c,0x4fd071e8eb11505,0x25c971c13f26000,0x260340d09847c98,0x199422613f1c098,0x3d545e640009c6f,0x4f1104f14551800,0x515454f14510110,0xf5e68f5]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_39 : List (List Nat) := [[w239,w302,w328,w391,w408,w447],[w68,w239,w302,w391,w403,w408],[w239,w263,w302,w391,w408,w447],[w203,w239,w302,w391,w408,w447],[w36,w239,w301,w302,w403,w408],[w125,w239,w391,w403,w408,w447],[w140,w239,w302,w403,w408,w447],[w225,w302,w391,w408,w425,w447],[w225,w239,w391,w408,w434,w447],[w32,w225,w239,w391,w408,w447],[w36,w225,w239,w302,w408,w447],[w239,w391,w408,w425,w434,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_39 : LevelN true n65_T 5 n65_d5_39 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x902406f9a0943e,0x2c0410039b2942b,0x9136260240a03a,0x24e779c25c22,0xe7ba0e7d8ee7815,0xe8fa2e7c22deba1,0xdf085e8097df3a4,0x17445e96d4e7498]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_40 : List (List Nat) := [[w32,w239,w391,w408,w425,w447],[w36,w239,w302,w408,w425,w447],[w26,w141,w302,w391,w408,w447],[w26,w239,w391,w408,w434,w447],[w26,w32,w239,w391,w408,w447],[w26,w36,w239,w302,w408,w447],[w207,w239,w391,w403,w408,w447],[w223,w239,w302,w403,w408,w447],[w141,w239,w391,w408,w434,w447],[w32,w141,w239,w391,w408,w447],[w36,w141,w239,w302,w408,w447],[w87,w239,w302,w403,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_40 : LevelN true n65_T 5 n65_d5_40 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x3ced7df8f2b577e,0xb728c1742ae03a1,0xe08bea37821bfa6,0xea3a725c220928f,0x8baaea41500024,0xe1ba2eac53e93a9,0xea098e187dea897,0x1a2601500097]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_41 : List (List Nat) := [[w36,w239,w292,w302,w408,w447],[w36,w239,w403,w408,w434,w447],[w36,w239,w408,w434,w447],[w239,w388,w403,w408,w447],[w32,w36,w239,w302,w408,w447],[w32,w36,w239,w403,w408,w447],[w32,w36,w239,w408,w447],[w29,w36,w239,w403,w408,w447],[w13,w36,w239,w403,w408,w447],[w22,w36,w239,w302,w408,w447],[w36,w239,w250,w302,w408,w447],[w16,w36,w239,w302,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_41 : LevelN true n65_T 5 n65_d5_41 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x25c970889706912,0x260220889726097,0xe9ba5e8c9826098,0x88bdb7a99893ab,0x25c97eb02208822,0x2f4bdebfaeeb422,0x2f4bd2f4fb53d40,0x25c1a25c0025d4f,0x25c9725c9725c22,0x42c971c09708822,0x2f8bc0889725c97,0x3ccef263b2ec7b0,0x3b3]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5_42 : List (List Nat) := [[w36,w229,w239,w302,w408,w447],[w29,w36,w239,w302,w408,w447],[w29,w36,w239,w408,w447],[w13,w36,w239,w408,w447],[w36,w239,w294,w302,w408,w447],[w227,w239,w376,w391,w408,w447],[w123,w227,w239,w391,w408,w447],[w138,w227,w239,w302,w408,w447],[w138,w239,w302,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_42 : LevelN true n65_T 5 n65_d5_42 :=
  levelStep_fast (nl := 619) (nx := n65_x4) (hintWords 1024 6 [0x6898263b5263b4,0xed3b3ec7b008898,0x25d5125c9725c70,0x2609725c9825c97,0x134970689826098,0xe4819ee064edfb6,0xedf920004deebb9,0xef01a06bbb163ba,0x581c41a]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5 : List (List Nat) := (((((n65_d5_0 ++ n65_d5_1) ++ (n65_d5_2 ++ (n65_d5_3 ++ n65_d5_4))) ++ ((n65_d5_5 ++ n65_d5_6) ++ (n65_d5_7 ++ (n65_d5_8 ++ n65_d5_9)))) ++ (((n65_d5_10 ++ n65_d5_11) ++ (n65_d5_12 ++ (n65_d5_13 ++ n65_d5_14))) ++ ((n65_d5_15 ++ (n65_d5_16 ++ n65_d5_17)) ++ (n65_d5_18 ++ (n65_d5_19 ++ n65_d5_20))))) ++ ((((n65_d5_21 ++ n65_d5_22) ++ (n65_d5_23 ++ (n65_d5_24 ++ n65_d5_25))) ++ ((n65_d5_26 ++ (n65_d5_27 ++ n65_d5_28)) ++ (n65_d5_29 ++ (n65_d5_30 ++ n65_d5_31)))) ++ (((n65_d5_32 ++ n65_d5_33) ++ (n65_d5_34 ++ (n65_d5_35 ++ n65_d5_36))) ++ ((n65_d5_37 ++ (n65_d5_38 ++ n65_d5_39)) ++ (n65_d5_40 ++ (n65_d5_41 ++ n65_d5_42))))))
theorem n65_l5 : LevelN true n65_T 5 n65_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n65_l5_0 n65_l5_1) (LevelN_append n65_l5_2 (LevelN_append n65_l5_3 n65_l5_4))) (LevelN_append (LevelN_append n65_l5_5 n65_l5_6) (LevelN_append n65_l5_7 (LevelN_append n65_l5_8 n65_l5_9)))) (LevelN_append (LevelN_append (LevelN_append n65_l5_10 n65_l5_11) (LevelN_append n65_l5_12 (LevelN_append n65_l5_13 n65_l5_14))) (LevelN_append (LevelN_append n65_l5_15 (LevelN_append n65_l5_16 n65_l5_17)) (LevelN_append n65_l5_18 (LevelN_append n65_l5_19 n65_l5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n65_l5_21 n65_l5_22) (LevelN_append n65_l5_23 (LevelN_append n65_l5_24 n65_l5_25))) (LevelN_append (LevelN_append n65_l5_26 (LevelN_append n65_l5_27 n65_l5_28)) (LevelN_append n65_l5_29 (LevelN_append n65_l5_30 n65_l5_31)))) (LevelN_append (LevelN_append (LevelN_append n65_l5_32 n65_l5_33) (LevelN_append n65_l5_34 (LevelN_append n65_l5_35 n65_l5_36))) (LevelN_append (LevelN_append n65_l5_37 (LevelN_append n65_l5_38 n65_l5_39)) (LevelN_append n65_l5_40 (LevelN_append n65_l5_41 n65_l5_42))))))
def n65_x5 := toC16 n65_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len5 : 513 = n65_d5.length := by decide +kernel
def n65_d6_0 : List (List Nat) := [[w176,w239,w302,w391,w408,w447],[w178,w239,w302,w391,w408,w447],[w201,w226,w239,w302,w391,w408,w447],[w201,w239,w302,w391,w408,w428,w447],[w25,w201,w239,w302,w391,w408,w447],[w143,w201,w239,w302,w391,w408,w447],[w201,w237,w239,w302,w391,w408,w447],[w155,w201,w239,w302,w391,w408,w447],[w201,w239,w302,w391,w403,w408,w447],[w37,w201,w239,w302,w391,w408,w447],[w239,w261,w302,w391,w408,w447],[w239,w264,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_0 : LevelN true n65_T 6 n65_d6_0 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 512 7 [0x401c1e0e8200c1c,0x84342000000401f,0xa6ab54a98944b52,0x805229100803420,0xb4180a1655eac20,0xc0602b0a0485e2e,0xc6b000000006231,0xd8355a0d86ea559,0x68622f15d6c342f,0xbc5e2f178686231,0x550361c1c8e0422b,0xe85227ae0043419,0xe4575e00d74321a,0x554361a0c884781d,0xfc6c3e0c8687a28,0xdc3419ad8945840,0x10ebe01158648441,0x92ac1ba906ac01a,0x456240d0644825,0x68321a0dd883561,0x1c8c051309aae1b,0x1204364b19203447,0x128944924868200e,0x6acc4ab28000000,0x128916812896ce1e,0x68904824128941a,0x2c9e0925128901a,0x486d69271388250,0x59ca20000144a414,0x144822e0d5a8361b,0x104824120944a21a,0x1389d6b28944a251,0x16c]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_1 : List (List Nat) := [[w239,w264,w302,w391,w408],[w119,w226,w239,w302,w391,w408,w447],[w119,w239,w302,w391,w408,w428,w447],[w25,w119,w239,w302,w391,w408,w447],[w119,w143,w239,w302,w391,w408,w447],[w119,w237,w239,w302,w391,w408,w447],[w119,w155,w239,w302,w391,w408,w447],[w119,w239,w302,w391,w403,w408,w447],[w37,w119,w239,w302,w391,w408,w447],[w197,w226,w239,w302,w391,w408,w447],[w226,w239,w375,w391,w408,w447],[w124,w226,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_1 : LevelN true n65_T 6 n65_d6_1 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 512 7 [0x1048241209388241,0x5bada5128944a251,0x144824120906e16f,0x5d2e772b8944a251,0x144a2510d1448251,0x144824120904a251,0x66da572b144a251,0x7ac61b13dd4081a,0x68756e2d918b459,0x68904ebb812ec19,0x168be1e145bcbc19,0x683370305903647,0xdc321a20894ba3e,0x5a44a50311845c41,0x5e43443bc0103419,0x92d62512092ce1a,0x6af404120903419,0x984c190d068377b,0x126f81c1309ad825,0x5f8421a24552fa05,0x198924824958ca27,0x600cd7f33198cc66,0x613066733e085381,0x19b0a6624604ca65,0x680a2733198cc66,0x9227c31249048]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_2 : List (List Nat) := [[w124,w226,w239,w391,w408,w447],[w124,w239,w391,w408,w447],[w139,w226,w239,w302,w408,w447],[w139,w239,w302,w408,w447],[w143,w226,w239,w302,w391,w408,w447],[w143,w226,w239,w302,w391,w447],[w225,w226,w239,w302,w391,w408,w447],[w225,w239,w302,w391,w408,w447],[w168,w226,w239,w302,w391,w408,w447],[w168,w239,w302,w391,w408,w447],[w226,w239,w302,w391,w428,w447],[w226,w237,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_2 : LevelN true n65_T 6 n65_d6_2 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 512 7 [0x1270e4913998cc48,0x1249249249b0d849,0x633178ac49271049,0x628d86cc76349a4d,0x124341a240689249,0x124924924868921a,0x134341a0d1203449,0x124924924924344d,0x6409a4dc7e2cd86c,0x1249249249249249,0x140a6c269372249,0x6504f93c389f2400,0x600977fbf1c4e205,0x65f2d95c4e1b104b,0x654e271cce60b058,0x6b379a028140a71,0x678359dce12c961a,0x680b058cf8140a05,0x1c4e205ba92c975c,0x12f47a22c1634396,0x694965825e909671,0x62c5276399c4b058,0x1411a60d86f2c08,0x1d836783c1cc3600,0x6a751a7ca9e71581,0x12356723c9e75479,0x1f71982d76b40bac,0x1ff63b0d795f4f97,0x6b66190c867641a,0x6d00000001f4fa1a,0x6dd03af406db6a7d,0x1f4fa7ddc9f771a7,0x2071b83411f4fa7d,0x2907ba2bebf5198,0x20434190c869080c,0x218301642a040000,0x6f4afbcd46ecfbaf,0x6fd028140a077c81,0x665138ec22203657,0x6cf1bbdbf0437c0,0x6c367339f0ce7c2,0x6c367339f103673,0x271e41419c9147d,0x38bae0def04ba1]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_3 : List (List Nat) := [[w155,w226,w239,w302,w391,w408,w447],[w226,w239,w279,w302,w408,w447],[w226,w239,w279,w408,w447],[w226,w239,w293,w302,w391,w408,w447],[w226,w239,w301,w302,w391,w408,w447],[w226,w239,w302,w391,w403,w408,w447],[w237,w239,w302,w391,w408,w428,w447],[w155,w239,w302,w391,w408,w428,w447],[w239,w279,w302,w408,w428,w447],[w239,w279,w408,w428,w447],[w239,w298,w391,w408,w447],[w239,w301,w302,w391,w408,w428,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_3 : LevelN true n65_T 6 n65_d6_3 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 512 7 [0x6405fc702f18905e,0x72434073bf23440c,0x9c341a1389f9427,0x6490190c9203448,0x6e011a90d1204e19,0x9c904813ef5168b,0x9c0a05d49dcefc2,0x120fc48139204e48,0x733961a1381cee77,0x6b0e27e873f9dcd,0x24b73b0046ab4c1a,0x7444fbedd22d248b,0x1dcee77e19dc4fd2,0x9f907e3f71755a6,0x750fc7e13f4c4e77,0x711e213b9f8fdd5,0x5f3ada306868321e,0x68321aec75c3427,0x6942b914b09f4811,0x6fc4a95429c8ea7d,0x76c0bda2475757d9,0x107bbdc2d98037b7,0x7847a25f077c13de,0x27d3c85f186fc406,0x79c19e617f97c89c,0x1df843a1e8f47425,0xe80c063b820ee77,0xe8343a0d0e8343a,0xf47a3a1e8ebd077,0xe87a191e864343a,0x2687a3a0c8f4321a,0x7a8ee77f49dc0e3d,0xe8ee8b459dd17eb,0x1dcefc33b8ebdbec,0x770ee083b9dcee77,0xe8ee771d791349a,0x1dc34770d0ebdc77,0x7c0efef3b8687477,0x1dc0e77f8ab95c3a,0x1dcee774d26be477,0x1dd348b4d7d3e677,0xf4341a3b9dd168b,0x28836a251289441a,0x28bcab65b774361b,0x28944a251069441a,0x2d8343d0d06834a2,0x28944a25128834b6,0x2d96df50da8944a2,0xebec1a0d868361b,0x97f3f808fdc321a]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_4 : List (List Nat) := [[w239,w302,w384,w408,w447],[w239,w302,w391,w403,w428,w447],[w239,w302,w391,w408,w423,w447],[w239,w302,w391,w408,w423],[w239,w302,w391,w408,w414,w447],[w25,w143,w239,w302,w391,w447],[w25,w237,w239,w302,w391,w408,w447],[w25,w155,w239,w302,w391,w408,w447],[w25,w239,w279,w302,w408,w447],[w25,w239,w279,w408,w447],[w25,w239,w301,w302,w391,w408,w447],[w115,w143,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_4 : LevelN true n65_T 6 n65_d6_4 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0x18065d8a328d5d,0x6c067101b7e806,0x7985c171de06c1b,0x7f4a3069fc069fb,0x6ca306dfe28c1a,0x18a3170a37dca3,0x1705c7fc0606c06,0x6c5c1720106e00,0x77c1b256026dc1b,0x2f0bc7c8bc7a45b,0x91f506c2481203,0x2f2052ec5b7e01b,0x2f0bc2f0bc8041b,0x941b2c81b06c5e,0x2cb3024250945b,0x7a9e716c5b78085,0x641a290a47cca4,0x1145b115f90641a,0x290a4000a4000a4,0x20c172d415290a4,0x27c1b06c5b16c1b,0x290a45dc451155e,0x6c1b2901b290a4,0x7aca481c5b819e0,0x290a4290a47d0a4,0x8204506c4506ca4,0x290a42904582445,0x6ca4290a4290a4,0x1f60a06c1b16c1b,0x8305e82c0c1fc0a,0x641a300c0834c0,0x641a83c1a0660e,0xc0300c017a10,0x212844c0000c0,0x27c1730815300c0,0x84c1b20c1b06c5e,0x6e0a06c7906dc1,0x8507c1f0c4310c3,0x31483310c4854c4,0x8581b82c251f4c6,0x1e181585785c5e,0xa01a0147786a19,0x1581a1582806828,0xa0190645606419,0x22c770187706856,0xa056158288308b,0x1c071de141dc77,0x158281582815828,0xa0051dc77158c1,0xa0771de1b1dc1a,0x1dc77018771dc1a,0x8347722c8c22c8c,0x1dc770a21d87028,0x85c77854771dc77,0xa0770a21a304c1,0x1de1e304c10a077,0x6e1f06877304c1,0xa2100941a0641a,0xa6211816488047,0xf81a]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_5 : List (List Nat) := [[w143,w206,w239,w302,w391,w408,w447],[w141,w143,w239,w302,w391,w408,w447],[w141,w239,w302,w391,w408,w447],[w143,w239,w251,w302,w391,w408,w447],[w239,w251,w302,w391,w408,w447],[w143,w237,w239,w302,w391,w408,w447],[w143,w155,w239,w302,w391,w408,w447],[w143,w239,w279,w302,w408,w447],[w143,w239,w279,w408,w447],[w143,w239,w293,w302,w391,w408,w447],[w143,w239,w301,w302,w391,w408,w447],[w143,w239,w302,w391,w403,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_5 : LevelN true n65_T 6 n65_d6_5 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0x888ca0f829068c9,0x182258900888c29,0x8a41a2ce2889e26,0x681a8a81906419,0x8ac000000021485,0x3322621a2d8b085,0x216302162f1822e,0x339a71822633485,0x27c0b33c098ca31,0x68190641a8cc60,0x587d33000000cc,0x332342162620018,0x3305314ccc33235,0x962e16c608d8cc,0x340858e23706da7,0x8e4298cc2527cca,0x1de3b8941b8e808,0xf81a0f83e06806,0xa4190642906829,0x6a41a0a43e06419,0xfa3422c8b8bc05,0x850776a43e0a429,0xf83e0f80802077,0x32c290f8290f829,0x18771de3d8f029,0x906408fe3e0683e,0x89c056a9a60683e,0x8c48b2648b26630,0x6983e90e420fa35,0x1de151dc771ddaa,0x1dc3e8eccb32e37,0x32c3e91a450fa44,0x32ccb9264891ccb,0x84472441e92877,0x683e92e2006819,0xf8190681a9364c,0x947d3287a2164e,0xa64806e4f88a36,0x6e5102250]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_6 : List (List Nat) := [[w143,w239,w302,w391,w403,w447],[w37,w143,w239,w302,w391,w447],[w200,w237,w239,w302,w391,w408,w447],[w120,w237,w239,w302,w391,w408,w447],[w225,w237,w239,w302,w391,w408,w447],[w237,w239,w302,w391,w408,w427,w447],[w24,w237,w239,w302,w391,w408,w447],[w146,w237,w239,w302,w391,w408,w447],[w146,w239,w302,w391,w408,w447],[w155,w237,w239,w302,w391,w408],[w237,w239,w279,w302,w408,w447],[w237,w239,w279,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_6 : LevelN true n65_T 6 n65_d6_6 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0x25495090242f01b,0x181a70947a09460,0x94e5269e3209425,0x36e3c1823895654,0x93a57958db36e49,0x6cdb36e5836c60,0x6e5a06e5915cce,0x37426098dc06cdb,0x928dd8f425094dd,0x1055b2842c374dd,0x104df378410dc1a,0x17883104371041a,0x975bc9700996c41,0x97c8006e5d979b6,0x782620266110660,0x98c1b82c571f4e0,0x98db63822e2d664,0x314080187299a65,0x80068190641a,0x58851f5b620000,0x20267859ae33017,0x180802008020268,0x388250000903060,0x3926a1044110669,0x966c8b8e49ace4,0x398e69b8e69b4e5,0x68370dc1a02c8b,0x64191041a10437,0x68410dc1906441,0x326d99c771ddb8,0x22c8b0dc4110437,0xdc8b024099b48b,0x1048b1043710437,0x9bc411044122c41,0x683702c8b22c8b,0x68379ce729c670,0x1de641de5f6e65e,0xdc0c9b88b9a265,0x85ddc714379d674,0x22c8b22c8b22e37,0x9dc379d8379b88b,0x9e08b22c8b22c8b,0x22c8b22c8b9e48b]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_7 : List (List Nat) := [[w237,w239,w293,w302,w391,w408,w447],[w31,w237,w239,w302,w391,w408,w447],[w237,w239,w302,w391,w403,w408],[w118,w155,w239,w302,w391,w408,w447],[w155,w239,w336,w391,w408,w447],[w155,w202,w239,w302,w391,w408,w447],[w155,w202,w239,w391,w408,w447],[w202,w239,w391,w408,w447],[w155,w218,w239,w302,w408,w447],[w218,w239,w302,w408,w447],[w141,w155,w239,w302,w391,w408,w447],[w155,w239,w302,w391,w408,w415,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_7 : LevelN true n65_T 6 n65_d6_7 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0x641a06a7b9e81a,0x6a7d104379f025,0x66800967f06a7e,0x3bc25a04410dc1a,0x6de03c0f009024,0x6c1b98a2e06ca4,0x8ba85a1283a0a66,0x3c6793c66f8e1df,0x1068710686104f1,0xa20f13c4f1a067d,0x3d050380253c4f1,0x682f5a68903030,0xc04228443a282e,0x38ce338ce30c02f,0xa3a8da30e3a2ce3,0x9a44110669a428f,0xa44e30bca1284a1,0xbc2f068e338ce3,0xc04303043a4830,0xc02b0ace30bce3,0xc2930c0300c030,0x9aa98a5e96a5694,0xc030a643010c2b,0xac2b0ac2b0ae6a,0x6830068300bc2b,0x68300c0300c030,0xac2f0ac1a0681a,0x718300c0300c02b,0xac2b0ae39861e1,0xc0300c0300c030,0xac2b0ac300c030,0x2749d0000c0302b,0xa4c32a3032a2e8a,0xa769ca6e9aa5292,0xa7e9910e9e2766b,0x309d2749d9ac43,0x6aa1a800c2740c,0x6aa3a88320c81a,0x309da9ea6a96a4,0x5e0320c95f0300c,0x2749d8ea19789c7,0xcaa90caa80309d,0x2749d0c89d0c89d,0xaa82f16c9f2749d,0x21695a3633aac0c,0xa3aad8ba2dab29a,0x2181bab29b30a96,0x2ae]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_8 : List (List Nat) := [[w17,w155,w239,w302,w391,w408,w447],[w155,w228,w239,w302,w391,w408,w447],[w228,w239,w302,w391,w408,w447],[w155,w239,w279,w302,w408,w447],[w155,w239,w279,w408,w447],[w155,w239,w293,w302,w391,w408,w447],[w31,w155,w239,w302,w391,w408,w447],[w239,w279,w302,w403,w408,w447],[w37,w239,w279,w302,w408,w447],[w239,w279,w362,w408,w447],[w78,w239,w279,w408,w447],[w239,w279,w408,w433,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_8 : LevelN true n65_T 6 n65_d6_8 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0xac00cabc2f18085,0x6e9c27e97a3de7,0x21a98a40c2acab1,0x16b39b2b18b69d,0x6419068073289c,0x8b486000002181a,0x78c8105c161f485,0xad486ad0579b225,0x15c572188621886,0xadc43ad81a0288b,0xbc430681a10c43,0x642f064190bc1a,0x1de2f0682f10c19,0xbc430266dad077,0x22c8b22e6d10c2f,0xbc430bc430300c,0x22c8b0bc8b0bc8b,0xaeab9ae01a10c0a,0x6a9910ebdaf2bb,0xac877aba30ab41a,0x266e22eb5acc77,0x791c810ebfaf843,0x22c8b9b88b8ee1a,0x10ec010c8b22c8b,0x22c8b22c8b22ec1,0xb0ec20688b22c8b,0x10ea80341a0641a,0x6819b141ab101a,0x2589609043aa40f,0x7a62fb1ec66e024,0x68150548b9be3c,0x682406ac9b2024,0x2588b0902409024,0x258192581906824,0x258192581906824,0x90242589609024,0x258960908b25896,0x1dc1722c9622c8b,0x1dc7722c8b22c18,0x982606acb1deca,0x64fb068fb0981a,0x3ec26064193ec19,0x98151dc1622c1a,0x623d1dc263ecfb,0x98263ec2609818,0x22cfb098263ecfb,0x22c8b1dcfb22cfb,0xb301a0681a0688b,0x7441a0101a0681a,0x2a8aa9d242871ec,0x681ab300306abe,0x681a0681a06acd,0xb42cfb381a2a8aa,0x906d31ded21ded1,0x22caa22caab56d4,0xb60aa2aad7af6d6,0xacc068010681a,0x1dedb1deda742d9,0x22ca09cedeb76dc,0x681ab82df22ca0,0x7481a0681ab301a,0x280a09d643875ed,0x681a0681a06abf,0x280a0280a006ae1,0x6ae3280a0b881a,0x1dc1a0681ab341a,0x1de441dc771dc77,0x1dc771dc771dee4,0x6ac0240909dae5,0x1dc1a0681a0681a,0x24090068770401a,0x680f0681a24090,0x1dc771dc9024077,0x1dc9022c90b9ee6,0x1dc7722c8b]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_9 : List (List Nat) := [[w93,w239,w279,w408,w447],[w100,w239,w279,w408,w447],[w239,w279,w403,w408,w447],[w37,w239,w279,w408,w447],[w239,w302,w372,w391,w408,w447],[w70,w239,w302,w391,w408,w447],[w91,w239,w302,w391,w408,w447],[w239,w293,w302,w391,w403,w408,w447],[w239,w293,w302,w391,w403,w447],[w37,w239,w293,w302,w391,w447],[w239,w249,w302,w391,w408,w447],[w231,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_9 : LevelN true n65_T 6 n65_d6_9 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0x906ebbaae9742e8,0x680e1dc1abb6ec,0x22d17bbeee0341a,0x681abc6f022d17,0x1ddd306ae10681a,0x45e7791a451ddee,0x1dc1a0681ab0517,0x45c1a0681a0681a,0x45d17bcef206917,0xbdef6bd673bd077,0x488b22ef9be2bd,0x1defc1defbbbefa,0x68110688bbfafd,0x7501a0681ab381a,0x22e7822e47879f1,0x681a0688b22c8b,0x22c1a22ef20681a,0x22c8b22c8b22c8b,0x92e2b5c2422c8b,0xc0f02c07006e6ff,0x1ddf21ddd58c304,0x22c8b9e48b92648,0xc1b050682422c8b,0x6b0906824c2307,0x907709024bbf0a,0x22c8b0908bbcc24,0x22c1722c8b22c8b,0x22c8b22c8b06077,0x1dc771dc7722c8b,0x9b0c1dc771df0b,0x98771df0d1dc1a,0x1dc8b0588b22c1a,0x1dc26b8ed809815,0x22e4a1dc771dc77,0x1dc260988b22c8b,0x22c8b22c7709826,0x22c8b22c7722c8b,0xf43d0f41a22c8b,0x68a2881d60681e,0xf43d00c5a008a2,0x683d2a4a9068a9,0x30f2a70e0f41a,0x188f2a400000a9,0xb0c250971011c07,0x8390841ac4b11,0x32000000c84c403,0x967b244070181c,0x92d7c15856c4c25,0x9ecc83201a32056,0x501245315b0f14,0x4492a000004a933,0x9f11f0691a06016,0x4a92a0692a3ed32,0x2d11f4cb163ecfb,0x6424c582544934,0xc5c0d090242581a,0x258240931106d32,0x491244ac244ca7d,0x4c819094b425819,0x91352582409425,0x6424258194d535,0x4d496258244c896,0x4e13706d354d718,0x6c193ec1909939,0x98fb09826c4935,0x3ec250953b4ed3a,0x3ed324ed3b0993b,0x6c1b0a4290685a,0xd3078030081f,0x20c71640534c00,0x34c29b142509719,0x681bc68d334c1a,0x68030084808439,0x24c9312449,0x2b405c7093c6c00,0xc74250967f0203c,0x6c1b1201a12048,0x689324c1a24c48,0x13d12048]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_10 : List (List Nat) := [[w239,w302,w391,w408,w411,w447],[w31,w239,w302,w391,w403,w447],[w239,w302,w377,w391,w408,w447],[w68,w239,w302,w391,w408,w447],[w89,w239,w302,w391,w408,w447],[w239,w301,w302,w391,w403,w408],[w225,w239,w302,w391,w403,w408,w447],[w239,w302,w391,w403,w408,w425,w447],[w239,w302,w391,w408,w425,w447],[w26,w239,w302,w391,w403,w408,w447],[w26,w239,w302,w391,w408,w447],[w141,w239,w302,w391,w403,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_10 : LevelN true n65_T 6 n65_d6_10 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0xb171fc7a7f06896,0x4f81a4f8961be80,0x2581247c960693e,0x25896050971bc97,0x13e0013e1bc96,0x4f93e00321c813e,0x6c6f4541749c15,0x490240931a4501a,0x94241b9404ad2b,0x1be81090960946f,0x65415042450496,0x258960646f06496,0x507225046f1bc96,0xb8421094306d41,0x18802510f43d01a,0x411040690410803,0x6f234100000104,0x1400b028e89341b,0xc02174400d81a,0x10a42910440a1,0x7632542b2400000,0x2c0a0b32606c1b,0x2845d0685d174ea,0x4290a0690a174a1,0x174a11745d1741a,0xca64dca1d828727,0x1205201003934,0x591247c1a48000,0x4801a4814046c17,0x91384e14050120,0x964e7e02425b27,0x45896065495252c,0x902406c2406424,0x654a5282452896,0x90242581909096,0x5294aca94a25896,0xcb015cac9652c25,0xbfdb1cb5bf18085,0x8a32dcc07dcbf2e,0x2cf32cc700a0e52,0x3bc1b094bc1ff33,0x8a085889d92ccb3,0xb185b16e8416e82,0x641a2ccb3c04b3,0xb3000b30641a,0x2920601cca01875,0x2cc9f02c5b028a4,0xcd1b13bc1b094bc,0x1ff36cd702a1654,0x64190687d6c737,0x1c87f000001fc1a,0x1e87a1780701a02,0x1fc7f3000b02883,0x17a5593e53809ab,0x1fc7fc0c7fb1c5e,0xce0961fc7f1fc7f,0x8a23615c7dce415,0xcf085cef3ac1334]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6_11 : List (List Nat) := [[w239,w292,w302,w391,w403,w408,w447],[w239,w391,w403,w408,w434,w447],[w32,w239,w302,w391,w403,w408,w447],[w32,w239,w391,w403,w408,w447],[w32,w239,w391,w408,w447],[w36,w239,w302,w403,w408,w447],[w36,w239,w302,w408,w447],[w239,w252,w302,w391,w408,w447],[w227,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_11 : LevelN true n65_T 6 n65_d6_11 :=
  levelStep_fast (nl := 513) (nx := n65_x5) (hintWords 1024 6 [0xc593844b3d05497,0xcbb3e47c1a25824,0xa1a5680f3acd731,0x8822088220886e,0x882208822d033f,0x882208822d0496,0x54097258975006e,0x1b86e1b896258fb,0x88150909625950,0x25c244b0244ac25,0x906f090962581a,0xc24970934225c6f,0x1bc220889625c97,0xcdb32cbc6f0906f,0x25c6fa1e578133b,0xd134325c9725c97,0x1bc9725c9725c97,0x1bc6f1bc6f3c86f,0x25c1a0681a068f2,0x25c9725c1a25c1a,0x1bc6f2586f25c97,0x25c971bc6f2586f,0x940f23c9da25c97,0x25c971bc6f1bc6f,0x25c9725c9725c97,0x93451bc6f1bc97,0x1505424d1b09,0xccf30054f3054be,0x2fa8896205cf337,0xd0f42d033f2633e,0x2fb2ac8b1826344,0x2f8be2f8f32f8be,0xd2b49d23473ccbe,0x260980681ad334b,0x54152f81ad3b4d,0x58415054152f815,0x3ccf376d7a26098,0xc5cbe2f8be2fa51,0x2f8982f8983cc98,0x27cbe2f8be05498,0x68601801b06c1b,0x33c1a06419,0x330084b49e014cf,0xc2ccfb288502c0a,0xd3c1a20c1b33ccf,0x681ad401906419,0xd44000000021084,0x368da15c05d4884,0x2c0a1f408968c6,0x15e5a06c1b06c81,0x21084c3084b2c57,0x15c1b21084]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6 : List (List Nat) := (((n65_d6_0 ++ (n65_d6_1 ++ n65_d6_2)) ++ (n65_d6_3 ++ (n65_d6_4 ++ n65_d6_5))) ++ ((n65_d6_6 ++ (n65_d6_7 ++ n65_d6_8)) ++ (n65_d6_9 ++ (n65_d6_10 ++ n65_d6_11))))
theorem n65_l6 : LevelN true n65_T 6 n65_d6 := (LevelN_append (LevelN_append (LevelN_append n65_l6_0 (LevelN_append n65_l6_1 n65_l6_2)) (LevelN_append n65_l6_3 (LevelN_append n65_l6_4 n65_l6_5))) (LevelN_append (LevelN_append n65_l6_6 (LevelN_append n65_l6_7 n65_l6_8)) (LevelN_append n65_l6_9 (LevelN_append n65_l6_10 n65_l6_11))))
def n65_x6 := toC16 n65_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len6 : 141 = n65_d6.length := by decide +kernel
def n65_d7_0 : List (List Nat) := [[w201,w239,w302,w391,w408,w447],[w119,w239,w302,w391,w408,w447],[w226,w239,w302,w391,w408,w447],[w239,w302,w391,w408,w428,w447],[w25,w239,w302,w391,w408,w447],[w143,w239,w302,w391,w408,w447],[w237,w239,w302,w391,w408,w447],[w155,w239,w302,w391,w408,w447],[w239,w279,w302,w408,w447],[w239,w279,w408,w447],[w239,w293,w302,w391,w408,w447],[w31,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l7_0 : LevelN true n65_T 7 n65_d7_0 :=
  levelStep_fast (nl := 141) (nx := n65_x6) (hintWords 512 7 [0x4081a0c80c3219,0x40200008000201,0x68341a0d868341a,0x945625158683552,0x6432190c866a61a,0x5500201008043419,0x564562bac55ead55,0x402010d0043201,0x6432190d0640201,0x6456190c8643219,0x40201008040201,0x64335b158aeb401,0x100804008683202,0x683404020000800,0x6ab81a0d068361a,0x949c25128689c1a,0x643419af574341a,0x1008040c8643219,0x13ac762b0d82be04,0x1034040c812c84e,0x643219020100804,0x64321a0c8643419,0x100804020103219,0x5989c4eb28100804,0x5a0901ab381c361b,0x6ad5690c9203219,0x5028140b6b,0x5bada05b60140005,0x15c4a57b8dc0116f,0x57c9048aa5cee425,0x6ee81b028140a05,0x15caf75b7db8361b,0x140b7802ddc0b76,0x1203648bc8140a05,0x140a052415c917a,0x140a05028140a05,0xf47b550d95caf7b,0x5d03606030180d60,0x20361b0d86c361b,0x5f80d7d2d96ef81b,0x180c060301afe06,0x6c341b1e86c7a1b,0x647a1a0d8647b80,0x187a5b1ee04321b,0x6083606030180c06,0x180006030180006,0x1c3606030180c00,0x6c365b2de0c361b,0x16c4a5bc2e10361b,0x6c361b0d8944a1b,0x64ac192b0683605,0x1c00070381c341b,0x6c0c1b0d81c0e00,0x61836252f094bc1b,0x1c0e07b0958ad56,0x61c361b0d86c3607,0x6280f892f17b101b,0x1c0e070381f1607,0x178ad8c2b06cac1b,0x1c0e070381c0e56,0x178bc1b0381c0e07,0xa4358d0306c361b,0x20101ac70645219,0x5b81008000200008,0x1804a60c863c0b6f,0x5885229abe4b2225,0x6edf6e040201008,0x180c1930de1c361b,0x201196046541194,0xa43629cb8201008,0x201008149805398,0x66b3208040201008,0x2c4a25cd86cc060,0x67432410c904359c,0x120004824121a,0x680379fb8e781209,0x56019a312e8b421b,0x24120904d8c8241,0x944a25c9e22f975,0x274809d18944a25,0x69812090482413a5,0x948241129074e41,0x241209048248241,0x6a04a09048241209,0x284a25128944a25,0xbc3219d50bc35a9,0x3019ad0d6b35619,0x30000c00000180c,0x6f6390d86bc19ae,0x274625da6cc37b2,0x30180cb20bc5f59,0x68c4b94c4df6ec0c,0x6d41825128944a25,0x30180c060336c0c,0x945e2517ee05fb7,0x30180c06030182f,0x684a2512894180c,0x64321a0c868341a,0x62afd770d0643219,0x1b545a2f4995,0x22c341a0d0683400,0x6432190d064348b,0x64321a0c864321a,0x22d17b90c8651619,0x5fef01ade6ec35ba,0x6b6c8b45e972d8b,0x6fd168b0d6f835bd,0x68341ae0a2d17c0,0x68321a0d70c35c2,0x341a0d0c8643219,0x4cb4d970d86ef20d,0x341a0f0d0676f32,0x641a0d00034000d,0x4c84b320d0682019,0x681a1906f103425,0x64320d068341a0d,0x6832190c8683219,0x341a0d0c8643219,0x71b8a0d068341a0d,0x68341ae386e6532,0x6833c90d06835c8,0x1e000783c1e0d,0x68340e0c8641e0f,0x67941a129bc4a6f,0x3c1e1a0c8643219,0x69c361b0d86c1e0f,0x681e1907ee0de6f,0x68320f0783c1e0f,0x6432190c8643219,0x3c1e0f0c9bc3219,0x72c360f0783c1e0f,0xd86cde6f]) n65_cfg n65_l6 n65_len6 rfl (by decide +kernel)
def n65_d7_1 : List (List Nat) := [[w239,w301,w302,w391,w408,w447],[w239,w302,w391,w403,w408,w447],[w37,w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l7_1 : LevelN true n65_T 7 n65_d7_1 :=
  levelStep_fast (nl := 141) (nx := n65_x6) (hintWords 512 7 [0x6b9a1ae6068341a,0x6832190c864321a,0x633037a088442211,0x943225128944b98,0x2200088442213,0x68361a0d0682211,0x4428190cf38341a,0x442211088682219,0x6432190c8683211,0x6432250c8643219,0x442211088442211,0x944a2512f3c4a11,0x542a15b2a592d5a,0x753a7d2e8dc7a015,0x66437830ddef21d5,0x944a2512ea04b9a,0x542a15e00577215,0x75c32960d7582a15,0x652ddaec86bb019,0x952dcb0da5b8dc5,0x542a96128952dcf,0x76c2a15000540015,0x542a150a8002bdc,0x542a150a8542a15,0x6036250b8944a15,0x6c4a25128944a25,0x6c361bee86c361b,0x65f6197d86837de,0x6000180c060341b,0x942c25128603000,0x62ccfb7dd6c2a1b,0x6c361b0d8603018,0x604a2512897361b,0x6030180c70431ba,0x3ec361b7df1c3618,0x6030187d895f625,0x6030180c0603018,0x944a25128943625]) n65_cfg n65_l6 n65_len6 rfl (by decide +kernel)
def n65_d7 : List (List Nat) := (n65_d7_0 ++ n65_d7_1)
theorem n65_l7 : LevelN true n65_T 7 n65_d7 := (LevelN_append n65_l7_0 n65_l7_1)
def n65_x7 := toC16 n65_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len7 : 15 = n65_d7.length := by decide +kernel
def n65_d8_0 : List (List Nat) := [[w239,w302,w391,w408,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l8_0 : LevelN true n65_T 8 n65_d8_0 :=
  levelStep_fast (nl := 15) (nx := n65_x7) (hintWords 512 7 [0xa98643352,0x96b157ab556a800,0x2b600ad002b225,0x574335c000000000,0x1912866bc19,0x57c0000000000000,0x5804a25]) n65_cfg n65_l7 n65_len7 rfl (by decide +kernel)
def n65_d8 : List (List Nat) := n65_d8_0
theorem n65_l8 : LevelN true n65_T 8 n65_d8 := n65_l8_0
def n65_x8 := toC16 n65_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len8 : 1 = n65_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 9 :=
  lowSearch n65_B n65_l8 (by decide +kernel)

def n67_T : Nat := 0x507fffff502aeaaa
def n67_R : List Nat := [0,1,2,3,4,5]
def n67_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,7,23),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xffffffff,9,[0,1,2,3,4],false) :=
  mkSlice (w := 0) n67_B n65_B n65_L (by decide +kernel)
def n67_Z : List SliceD := [(0xffffffff,9,[0,1,2,3,4],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n67_s0
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[1,7,9,11,13,14,17,19,21,28,30,32,40,42,48,50],[0,2,4,6,8,10,12,16,18,20,23,29,55,56,58,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [2,0x80,0x200,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x10000000,0x40000000,0x100000000,0x10000000000,0x40000000000,0x1000000000000,0x4000000000000]
def n67_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x800000,0x20000000,0x80000000000000,0x100000000000000,0x400000000000000,0x2000000000000000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d9_0 : List (List Nat) := [[w239,w302,w391,w408,w447,w456]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l9_0 : LevelN true n67_T 9 n67_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x34c2ca2481c6144,0x4d24503ce,0x501041040000000,0x6996175950c3082,0x79d00000000071b,0x9238a181f,0xa279a5000000,0]) n67_cfg (LevelN_nil true n67_T 8) rfl rfl (by decide +kernel)
def n67_d9 : List (List Nat) := n67_d9_0
theorem n67_l9 : LevelN true n67_T 9 n67_d9 := n67_l9_0
def n67_x9 := toC16 n67_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len9 : 1 = n67_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 10 :=
  lowSearch n67_B n67_l9 (by decide +kernel)


def raw : Nat := 12646107756606330197
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [4, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n67_T) (V := 12) (p0 := 0) (p1 := 32) (p2 := 56) (p3 := 60)
    (by decide +kernel) (by decide +kernel) n67_B n67_L h hlt

end PEqualNP.Outside.V_meta_127177__k12

theorem PEqualNP.Outside.V_meta_127177__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12646107756606330197 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12646107756606330197 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127177__k12.upper, PEqualNP.Outside.V_meta_127177__k12.lower⟩
