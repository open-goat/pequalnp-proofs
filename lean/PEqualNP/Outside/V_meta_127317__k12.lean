import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127317__k12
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

def w0 : Nat := 0xf000f00

def w1 : Nat := 0xcc88cc88

def w2 : Nat := 0xcccccccc

def w3 : Nat := 0xf0f0f0f0

def w4 : Nat := 0xfcf0fcf0

def w5 : Nat := 0xfcf8fcf8

def w6 : Nat := 0xff00ff00

def w7 : Nat := 0xff88ff88

def w8 : Nat := 0xfff0fff0

def w9 : Nat := 0xffff0000

def w10 : Nat := 0xffff0f00

def w11 : Nat := 0xffffcc88

def w12 : Nat := 0xaff00000a0a

def w13 : Nat := 0xc0c0c0c0c0c

def w14 : Nat := 0xf000f000f00

def w15 : Nat := 0x444444444444

def w16 : Nat := 0x44ff00004444

def w17 : Nat := 0x707070707070

def w18 : Nat := 0x770077007700

def w19 : Nat := 0x888888888888

def w20 : Nat := 0x88ff00008888

def w21 : Nat := 0xaaaaaaaaaaaa

def w22 : Nat := 0xc4c4c4c4c4c4

def w23 : Nat := 0xc8c8c8c8c8c8

def w24 : Nat := 0xcc00cc00cc00

def w25 : Nat := 0xcc880000cc88

def w26 : Nat := 0xcccc0000cccc

def w27 : Nat := 0xcccccccccccc

def w28 : Nat := 0xf0f00000f0f0

def w29 : Nat := 0xf0f0f0f0f0f0

def w30 : Nat := 0xf0fcf0fcf0fc

def w31 : Nat := 0xf4f4f4f4f4f4

def w32 : Nat := 0xf500f500f500

def w33 : Nat := 0xf8f8f8f8f8f8

def w34 : Nat := 0xfafafafafafa

def w35 : Nat := 0xfcf000000000

def w36 : Nat := 0xfcf00000fcf0

def w37 : Nat := 0xfcf0fcf0fcf0

def w38 : Nat := 0xfcf80000fcf8

def w39 : Nat := 0xff00ff00ff00

def w40 : Nat := 0xfff0fff0fff0

def w41 : Nat := 0xffff00000000

def w42 : Nat := 0xffff00000f00

def w43 : Nat := 0xffff0000cc88

def w44 : Nat := 0xc000ccccccccc

def w45 : Nat := 0xaa00aa00aa00aa

def w46 : Nat := 0xcc00cc00cc00cc

def w47 : Nat := 0xcc00cccccccccc

def w48 : Nat := 0xccf0fcccccfcfc

def w49 : Nat := 0xf000f000f000f0

def w50 : Nat := 0xf400f4f4f4f4f4

def w51 : Nat := 0xf800f8f8f8f8f8

def w52 : Nat := 0xfa00fafafafafa

def w53 : Nat := 0xff000000ff0000

def w54 : Nat := 0xff0000ccffcccc

def w55 : Nat := 0xff0000ffff0000

def w56 : Nat := 0xff000a000a000a

def w57 : Nat := 0xff008800880088

def w58 : Nat := 0xff00ff00000000

def w59 : Nat := 0x20a020aaaaaaaaa

def w60 : Nat := 0x3000300ff00ff00

def w61 : Nat := 0x30fffff00000000

def w62 : Nat := 0x455040404550404

def w63 : Nat := 0x808080808080808

def w64 : Nat := 0x8aa080808aa0808

def w65 : Nat := 0xa0a0a0a0a0a0a0a

def w66 : Nat := 0xaff0aff0a0a0a0a

def w67 : Nat := 0xc000c000c000c00

def w68 : Nat := 0xc000c00cccccccc

def w69 : Nat := 0xc000c00ff00ff00

def w70 : Nat := 0xc080c080c080c08

def w71 : Nat := 0xc0c0c0c0c0c0c0c

def w72 : Nat := 0xc0c4c4c4c4c4c4c

def w73 : Nat := 0xc0ccccc0c0ccccc

def w74 : Nat := 0xc0cffff00000000

def w75 : Nat := 0xccc0ccc0ccc0ccc

def w76 : Nat := 0xcff00000cff0000

def w77 : Nat := 0xcff0c0c0cff0c0c

def w78 : Nat := 0xcff0c0cffff0c0c

def w79 : Nat := 0xcff0cff0c0c0c0c

def w80 : Nat := 0xf000f000f000f00

def w81 : Nat := 0xf007f007f007f00

def w82 : Nat := 0xf00ffff00000000

def w83 : Nat := 0xf00ffff0f000f00

def w84 : Nat := 0xf0a0f0a0f0a0f0a

def w85 : Nat := 0xf0f00000f0f0000

def w86 : Nat := 0xf0f080808080808

def w87 : Nat := 0xf0f0a0a0a0a0a0a

def w88 : Nat := 0xf0f0f000f000f00

def w89 : Nat := 0xf0f0f0f00000000

def w90 : Nat := 0xfaf0faf00aa00aa

def w91 : Nat := 0xfcf0fcf00cc00cc

def w92 : Nat := 0xfff088808880888

def w93 : Nat := 0x2222222222222222

def w94 : Nat := 0x22aa22aa22aa22aa

def w95 : Nat := 0x3030303030303030

def w96 : Nat := 0x3030f0f03030f0f0

def w97 : Nat := 0x30323032f0faf0fa

def w98 : Nat := 0x30f030f030f030f0

def w99 : Nat := 0x30f030f0fff0fff0

def w100 : Nat := 0x32323232fafafafa

def w101 : Nat := 0x32fa32fa32fa32fa

def w102 : Nat := 0x3300330033003300

def w103 : Nat := 0x33003300ff00ff00

def w104 : Nat := 0x33223322ffaaffaa

def w105 : Nat := 0x33303330fff0fff0

def w106 : Nat := 0x33330000ffff0000

def w107 : Nat := 0x3333020202020202

def w108 : Nat := 0x3333330233023302

def w109 : Nat := 0x3377000033770000

def w110 : Nat := 0x3377337700000000

def w111 : Nat := 0x33bb33bb00000000

def w112 : Nat := 0x33ff000000000000

def w113 : Nat := 0x33ff000033ff0000

def w114 : Nat := 0x33ff33ff00000000

def w115 : Nat := 0x3700370037003700

def w116 : Nat := 0x3737000000000000

def w117 : Nat := 0x3737000037370000

def w118 : Nat := 0x3737373700000000

def w119 : Nat := 0x3b003b003b003b00

def w120 : Nat := 0x3b0a3b0aff0aff0a

def w121 : Nat := 0x3b3b000000000000

def w122 : Nat := 0x3b3b00003b3b0000

def w123 : Nat := 0x3b3b3b3b00000000

def w124 : Nat := 0x3f3300003f330000

def w125 : Nat := 0x3f330f00ffff0f00

def w126 : Nat := 0x3f333f3300000000

def w127 : Nat := 0x3f3f3f0033333300

def w128 : Nat := 0x3f7700003f770000

def w129 : Nat := 0x3f773f7700000000

def w130 : Nat := 0x3f773f770f000f00

def w131 : Nat := 0x4400440044444444

def w132 : Nat := 0x4444444444444444

def w133 : Nat := 0x44ff44ff44444444

def w134 : Nat := 0x4c444c444c444c44

def w135 : Nat := 0x4f444f444f444f44

def w136 : Nat := 0x4f4f4f4f44444444

def w137 : Nat := 0x5450545054505450

def w138 : Nat := 0x5500550055005500

def w139 : Nat := 0x5555000055550000

def w140 : Nat := 0x5555040404040404

def w141 : Nat := 0x5555444444444444

def w142 : Nat := 0x5555555500000000

def w143 : Nat := 0x8800880088888888

def w144 : Nat := 0x8888888888888888

def w145 : Nat := 0x88888888cccccccc

def w146 : Nat := 0x88888888ff88ff88

def w147 : Nat := 0x8888c8c8c8c8c8c8

def w148 : Nat := 0x8888f8f88888f8f8

def w149 : Nat := 0x88ff88ff88888888

def w150 : Nat := 0x8c888c888c888c88

def w151 : Nat := 0x8f888f888f888f88

def w152 : Nat := 0x8f8f8f8f88888888

def w153 : Nat := 0xa0a0a0a0a0a0a0a0

def w154 : Nat := 0xa0aaa0aaa0aaa0aa

def w155 : Nat := 0xa2a2a2a2a2a2a2a2

def w156 : Nat := 0xaa00aa00ff00ff00

def w157 : Nat := 0xaaaa080808080808

def w158 : Nat := 0xaaaaaaaaaaaaaaaa

def w159 : Nat := 0xafaaafaaafaaafaa

def w160 : Nat := 0xbb08bb08bb08bb08

def w161 : Nat := 0xbbff888888888888

def w162 : Nat := 0xc088c088c088c088

def w163 : Nat := 0xc0c0c0c0c0c0c0c0

def w164 : Nat := 0xc0c0c0c0cccccccc

def w165 : Nat := 0xc0c0c4c4c4c4c4c4

def w166 : Nat := 0xc0c0c8c8c8c8c8c8

def w167 : Nat := 0xc0c4c0c4c0c4c0c4

def w168 : Nat := 0xc0c8c0c8c0c8c0c8

def w169 : Nat := 0xc0ccc0ccc0ccc0cc

def w170 : Nat := 0xc4c4c4c4c4c4c4c4

def w171 : Nat := 0xc4c4ffff00000000

def w172 : Nat := 0xc4ff0000c4ff0000

def w173 : Nat := 0xc4ffc4c4c4ffc4c4

def w174 : Nat := 0xc4ffc4ffc4c4c4c4

def w175 : Nat := 0xc888c8c8c888c8c8

def w176 : Nat := 0xc8c8c8c8c8c8c8c8

def w177 : Nat := 0xc8c8c8c8ffc8ffc8

def w178 : Nat := 0xc8c8ffff00000000

def w179 : Nat := 0xc8fac8fa00fa00fa

def w180 : Nat := 0xc8ff0000c8ff0000

def w181 : Nat := 0xc8ffc8c8c8ffc8c8

def w182 : Nat := 0xc8ffc8ffc8c8c8c8

def w183 : Nat := 0xcc00cc00cc00cc00

def w184 : Nat := 0xcc00cc00cccccccc

def w185 : Nat := 0xcc00cc44cc44cc44

def w186 : Nat := 0xcc00fcf0ccccfcfc

def w187 : Nat := 0xcc00ffff00000000

def w188 : Nat := 0xcc00ffffcc00cc00

def w189 : Nat := 0xcc0ccc0ccc0ccc0c

def w190 : Nat := 0xcc44cc44cc44cc44

def w191 : Nat := 0xcc880000cc880000

def w192 : Nat := 0xcc880000cc88cc88

def w193 : Nat := 0xcc88cc8800000000

def w194 : Nat := 0xcc88cc88cc88cc88

def w195 : Nat := 0xcc88ffffcc88cc88

def w196 : Nat := 0xccc0ccc0ccc0ccc0

def w197 : Nat := 0xccc0fff00000fff0

def w198 : Nat := 0xccc0ffffccc0ccc0

def w199 : Nat := 0xcccc0000cccc0000

def w200 : Nat := 0xcccc00cc00cc00cc

def w201 : Nat := 0xcccc040404040404

def w202 : Nat := 0xcccc080808080808

def w203 : Nat := 0xcccc444444444444

def w204 : Nat := 0xcccc888888888888

def w205 : Nat := 0xccccc0c0c0c0c0c0

def w206 : Nat := 0xcccccc00cc00cc00

def w207 : Nat := 0xcccccc08cc08cc08

def w208 : Nat := 0xcccccccc00000000

def w209 : Nat := 0xcccccccccccccccc

def w210 : Nat := 0xccccf8f8f8f8f8f8

def w211 : Nat := 0xcceeccee00aa00aa

def w212 : Nat := 0xccff080a080a080a

def w213 : Nat := 0xce0ace0ace0ace0a

def w214 : Nat := 0xcececece0a0a0a0a

def w215 : Nat := 0xcf0fcf0fcc00cc00

def w216 : Nat := 0xcf4fcf4fcc44cc44

def w217 : Nat := 0xcf88cf88cf88cf88

def w218 : Nat := 0xcf8fcf8fcc88cc88

def w219 : Nat := 0xcfcccfcc0f000f00

def w220 : Nat := 0xcfcecfce0f0a0f0a

def w221 : Nat := 0xeeaaeeaaeeaaeeaa

def w222 : Nat := 0xeeeeeeeeeeeeeeee

def w223 : Nat := 0xf000f000f000f000

def w224 : Nat := 0xf000f000ff00ff00

def w225 : Nat := 0xf0a0f0a0ffaaffaa

def w226 : Nat := 0xf0f00000f0f00000

def w227 : Nat := 0xf0f00000ffff0000

def w228 : Nat := 0xf0f000f000f000f0

def w229 : Nat := 0xf0f0808080808080

def w230 : Nat := 0xf0f080f080f080f0

def w231 : Nat := 0xf0f0c000cc00cc00

def w232 : Nat := 0xf0f0c4c4c4c4c4c4

def w233 : Nat := 0xf0f0f0f000f000f0

def w234 : Nat := 0xf0f0f0f0f0f0f0f0

def w235 : Nat := 0xf0f0f0f0fff0fff0

def w236 : Nat := 0xf0f0f7f0f7f0f7f0

def w237 : Nat := 0xf0f0fafafafafafa

def w238 : Nat := 0xf0f0fcf0fcf0fcf0

def w239 : Nat := 0xf0f0fcfcfcfcfcfc

def w240 : Nat := 0xf0f0fff0fff0fff0

def w241 : Nat := 0xf0faf0faf0faf0fa

def w242 : Nat := 0xf0fc00ccffff00cc

def w243 : Nat := 0xf0fcf0fcf0fcf0fc

def w244 : Nat := 0xf0ff000000000000

def w245 : Nat := 0xf0ff0000f0ff0000

def w246 : Nat := 0xf0fff0ff00000000

def w247 : Nat := 0xf0fff0fff0f0f0f0

def w248 : Nat := 0xf2faf2faf2faf2fa

def w249 : Nat := 0xf300f300f300f300

def w250 : Nat := 0xf3f3000000000000

def w251 : Nat := 0xf3f30000f3f30000

def w252 : Nat := 0xf3f3f3f300000000

def w253 : Nat := 0xf3f7f3f7f0f0f0f0

def w254 : Nat := 0xf400f400f4f4f4f4

def w255 : Nat := 0xf444f444ff44ff44

def w256 : Nat := 0xf4f0f4f0f4f4f4f4

def w257 : Nat := 0xf4f4f4f4f4f4f4f4

def w258 : Nat := 0xf7f7444444444444

def w259 : Nat := 0xf800f800f8f8f8f8

def w260 : Nat := 0xf888f888ff88ff88

def w261 : Nat := 0xf8f0f8f0f8f8f8f8

def w262 : Nat := 0xf8f80000f8f8f8f8

def w263 : Nat := 0xf8f8f8f8f8f8f8f8

def w264 : Nat := 0xfa00fa00fafafafa

def w265 : Nat := 0xfafac800fafac8c8

def w266 : Nat := 0xfafafafafafafafa

def w267 : Nat := 0xfbfbaaaafbfbaaaa

def w268 : Nat := 0xfcf0000000000000

def w269 : Nat := 0xfcf00000fcf00000

def w270 : Nat := 0xfcf00000fcf0fcf0

def w271 : Nat := 0xfcf0cc00ffffcc00

def w272 : Nat := 0xfcf0fcf000000000

def w273 : Nat := 0xfcf0fcf0ccf0ccf0

def w274 : Nat := 0xfcf0fcf0fcf0fcf0

def w275 : Nat := 0xfcf0fcf0fcfcfcfc

def w276 : Nat := 0xfcf40000fcf40000

def w277 : Nat := 0xfcf4fcf400000000

def w278 : Nat := 0xfcf4fcf4fcf4fcf4

def w279 : Nat := 0xfcf80000fcf80000

def w280 : Nat := 0xfcf88888fcf88888

def w281 : Nat := 0xfcf8fcf800000000

def w282 : Nat := 0xfcf8fcf8f0f0f0f0

def w283 : Nat := 0xfcf8fcf8fcf8fcf8

def w284 : Nat := 0xfcfcfcfcf0f0f0f0

def w285 : Nat := 0xfcfcfcfcfcfcfcfc

def w286 : Nat := 0xfefaaaaaaaaaaaaa

def w287 : Nat := 0xfefafefaaaaaaaaa

def w288 : Nat := 0xff000000ff000000

def w289 : Nat := 0xff000a000a000a00

def w290 : Nat := 0xff00330033003300

def w291 : Nat := 0xff00880088008800

def w292 : Nat := 0xff00f000f000f000

def w293 : Nat := 0xff00ff0000000000

def w294 : Nat := 0xff00ff00ff00ff00

def w295 : Nat := 0xff00ffff00000000

def w296 : Nat := 0xff0aff0a0a0a0a0a

def w297 : Nat := 0xff0cff0c0c0c0c0c

def w298 : Nat := 0xff0cff0cff0cff0c

def w299 : Nat := 0xff0cffff0c0c0c0c

def w300 : Nat := 0xff330000ff330000

def w301 : Nat := 0xff33ff3300000000

def w302 : Nat := 0xff3b0a0aff3b0a0a

def w303 : Nat := 0xff44ff4444444444

def w304 : Nat := 0xff88ff8888888888

def w305 : Nat := 0xffaaffaaffaaffaa

def w306 : Nat := 0xffc4ffc4c4c4c4c4

def w307 : Nat := 0xffc4ffc4ffc4ffc4

def w308 : Nat := 0xffc8ffc8c8c8c8c8

def w309 : Nat := 0xffc8ffc8ffc8ffc8

def w310 : Nat := 0xffccffccffccffcc

def w311 : Nat := 0xfff00000fff00000

def w312 : Nat := 0xfff00000fff0fff0

def w313 : Nat := 0xfff0ff80ff80ff80

def w314 : Nat := 0xfff0fff000000000

def w315 : Nat := 0xfff0fff0f0f0f0f0

def w316 : Nat := 0xfff0fff0ff00ff00

def w317 : Nat := 0xfff0fff0fff0fff0

def w318 : Nat := 0xfff3fff3ff00ff00

def w319 : Nat := 0xfff88888fff88888

def w320 : Nat := 0xffff000000000000

def w321 : Nat := 0xffff00000f000000

def w322 : Nat := 0xffff0000cc880000

def w323 : Nat := 0xffff0000ffff0000

def w324 : Nat := 0xffff00cc00cc00cc

def w325 : Nat := 0xffff0a0a0a0a0a0a

def w326 : Nat := 0xffff0c000c000c00

def w327 : Nat := 0xffff0c0c00000000

def w328 : Nat := 0xffff0c0c0c0c0c0c

def w329 : Nat := 0xffff0c0cffff0c0c

def w330 : Nat := 0xffff0f0000000000

def w331 : Nat := 0xffff0f000f000f00

def w332 : Nat := 0xffff0f00ffff0f00

def w333 : Nat := 0xffff3b0a3b0a3b0a

def w334 : Nat := 0xffff444444444444

def w335 : Nat := 0xffff550055005500

def w336 : Nat := 0xffff888888888888

def w337 : Nat := 0xffffaaaaaaaaaaaa

def w338 : Nat := 0xffffaaaaffffaaaa

def w339 : Nat := 0xffffc088ffffc088

def w340 : Nat := 0xffffc0ccc0ccc0cc

def w341 : Nat := 0xffffc0ccffffc0cc

def w342 : Nat := 0xffffc4c4c4c4c4c4

def w343 : Nat := 0xffffc8c8c8c8c8c8

def w344 : Nat := 0xffffc8c8ffffc8c8

def w345 : Nat := 0xffffcc0000000000

def w346 : Nat := 0xffffcc00030f0000

def w347 : Nat := 0xffffcc00cc00cc00

def w348 : Nat := 0xffffcc00ffffcc00

def w349 : Nat := 0xffffcc00ffffcccc

def w350 : Nat := 0xffffcc8800000000

def w351 : Nat := 0xffffcc88ffffcc88

def w352 : Nat := 0xffffccc0ccc0ccc0

def w353 : Nat := 0xffffcccccccccccc

def w354 : Nat := 0xffffcececececece

def w355 : Nat := 0xfffff0f0f0f0f0f0

def w356 : Nat := 0xfffff300f300f300

def w357 : Nat := 0xfffff888f888f888

def w358 : Nat := 0xfffff8f8f8f8f8f8

def w359 : Nat := 0xfffffa00fffffafa

def w360 : Nat := 0xffffff00ff00ff00

def w361 : Nat := 0xffffff00ffffff00

def w362 : Nat := 0xffffff0aff0aff0a

def w363 : Nat := 0xffffff88ff88ff88

def w364 : Nat := 0xffffffff00000000

def w365 : Nat := 0xffffffff0f000f00

def w366 : Nat := 0xffffffffaaaaaaaa

def w367 : Nat := 0xffffffffc088c088

def w368 : Nat := 0xffffffffc4c4c4c4

def w369 : Nat := 0xffffffffcc00cc00

def w370 : Nat := 0xffffffffcc88cc88

def w371 : Nat := 0xfffffffff0f0f0f0

def w372 : Nat := 0xffffffffff00ff00

def w373 : Nat := 0xffffffffffff0000

def n6_T : Nat := 0x4e4e4e4e4e4e4e4e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,64]
def n6_QM : List Nat := [1,16,32,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d2_0 : List (List Nat) := [[w158,w209,w234]]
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

def n7_T : Nat := 0x4eee4eee4eee4eee
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,2,3,5,6,7,9,10,11,14],[0,4,8,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x4000]
def n7_QM : List Nat := [1,16,0x100,0x1000,0x2000,0x8000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)

def n9_T : Nat := 0xcacacacacacacaca
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,64,0x80]
def n9_QM : List Nat := [1,4,16,32]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)

def n10_T : Nat := 0xe2e2e2e2e2e2e2e2
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,5,6,7],[0,2,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,32,64,0x80]
def n10_QM : List Nat := [1,4,8,16]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d2_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)

def n13_T : Nat := 0xe220e220e220e22
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xaaaa,3,[1,2,3],true) :=
  mkSlice (w := 1) n13_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n13_B n10_B n10_L (by decide +kernel)
def n13_Z : List SliceD := [(0xaaaa,3,[1,2,3],true),(0xf0f,3,[0,1,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n13_s0
  · exact n13_s1
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,5,9,10,11],[0,2,3,4,6,7,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,32,0x200,0x400,0x800]
def n13_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d3_0 : List (List Nat) := [[w93,w209,w234,w294],[w80,w158,w209,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 2 = n13_d3.length := by decide +kernel
def n13_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 :=
  levelStep_fast (nl := 2) (nx := n13_x3) (hintWords 4 32 [0xd8]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 1 = n13_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 :=
  lowSearch n13_B n13_l4 (by decide +kernel)

def n20_T : Nat := 0xf088f088f088f088
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n9_B n9_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[3,7,12,13,14,15],[0,1,2,4,5,6,8,9,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,0x80,0x1000,0x2000,0x4000,0x8000]
def n20_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x800]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n23_T : Nat := 0xe0aae0aae0aae0aa
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,5,7,13,14,15],[0,2,4,6,8,9,10,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,32,0x80,0x2000,0x4000,0x8000]
def n23_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x800,0x1000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0x5c5c5c5c5c5c5c5c
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,16,64]
def n24_QM : List Nat := [1,2,32,0x80]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 15 4 4 16 0x1111 0xffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d2_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 1) rfl rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 1 = n24_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 3 :=
  lowSearch n24_B n24_l2 (by decide +kernel)

def n27_T : Nat := 0x105c105c105c105c
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n27_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n27_B n24_B n24_L (by decide +kernel)
def n27_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xff,3,[0,1,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[2,1,0,2,1,2]],[2,3,4,6,12],[0,1,5,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,16,64,0x1000]
def n27_QM : List Nat := [1,2,32,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w46,w158,w209,w234]]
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
def n27_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 1) (nx := n27_x3) (hintWords 4 32 [0x9c]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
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

def n28_T : Nat := 0x10fc10fc10fc10fc
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[2,3,4,5,6,7,12],[0,1,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,16,32,64,0x80,0x1000]
def n28_QM : List Nat := [1,2,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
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

def n29_T : Nat := 0x10fc5c5c10fc5c5c
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,18,26),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n29_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n29_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xcccccccc,4,[0,2,3,4],true) :=
  mkSlice (w := 2) n29_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s3 : SliceProp true n29_R n29_T (0xf0f0f0f0,4,[0,1,3,4],true) :=
  mkSlice (w := 4) n29_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s4 : SliceProp true n29_R n29_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n29_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s5 : SliceProp true n29_R n29_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n29_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s6 : SliceProp true n29_R n29_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n29_B n28_B n28_L (by decide +kernel)
def n29_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0xf0f0f0f0,4,[0,1,3,4],true),(0xff00ff00,5,[0,1,2,4],false),(0xff,3,[0,1,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
  · exact n29_s3
  · exact n29_s4
  · exact n29_s5
  · exact n29_s6
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,2,3)]),(1,[(3,2,3)]),(0,[]),(2,[(0,0,1)]),(4,[(0,0,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[2,3,4,6,10,11,12,14,18,19,20,21,22,23,28],[0,1,5,7,8,9,13,15,16,17,24,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,16,64,0x400,0x800,0x1000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x10000000]
def n29_QM : List Nat := [1,2,32,0x80,0x100,0x200,0x2000,0x8000,0x10000,0x20000,0x1000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 11 11 65535 15 16 65536 0x100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d4_0 : List (List Nat) := [[w153,w209,w234,w288,w323]]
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
def n29_d5_0 : List (List Nat) := [[w153,w209,w234,w294,w323],[w158,w163,w209,w234,w294,w323],[w158,w209,w234,w288,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 1) (nx := n29_x4) (hintWords 16 16 [0x28a9111b5b440033]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 3 = n29_d5.length := by decide +kernel
def n29_d6_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 :=
  levelStep_fast (nl := 3) (nx := n29_x5) (hintWords 16 16 [0xb00000,0x886a698888676c00,0x8888d87a7988]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
def n29_x6 := toC16 n29_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len6 : 1 = n29_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 :=
  lowSearch n29_B n29_l6 (by decide +kernel)

def n32_T : Nat := 0x6e6e6e6e6e6e6e6e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,32,64]
def n32_QM : List Nat := [1,16,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 7 5 3 8 0x1249 0x7fff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d1_0 : List (List Nat) := [[w155,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1_0 : LevelN true n32_T 1 n32_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_d1 : List (List Nat) := n32_d1_0
theorem n32_l1 : LevelN true n32_T 1 n32_d1 := n32_l1_0
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 1 = n32_d1.length := by decide +kernel
def n32_d2_0 : List (List Nat) := [[w153,w158,w209],[w65,w158,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 1) (nx := n32_x1) (hintWords 2 64 [1]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 2 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 2) (nx := n32_x2) (hintWords 4 32 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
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

def n33_T : Nat := 0x6eee6eee6eee6eee
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n33_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n34_T : Nat := 0x2e2e2e2e2e2e2e2e
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,32]
def n34_QM : List Nat := [1,16,64,0x80]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 15 4 4 16 0x1111 0xffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d2_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2_0 : LevelN true n34_T 2 n34_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 1) rfl rfl (by decide +kernel)
def n34_d2 : List (List Nat) := n34_d2_0
theorem n34_l2 : LevelN true n34_T 2 n34_d2 := n34_l2_0
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 1 = n34_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 3 :=
  lowSearch n34_B n34_l2 (by decide +kernel)

def n35_T : Nat := 0x2eee2eee2eee2eee
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n35_B n34_B n34_L (by decide +kernel)
def n35_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n35_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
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

def n37_T : Nat := 0x1212121212121212
def n37_R : List Nat := [0,1,2]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[1,0,1]],[1,4],[0,2,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,16]
def n37_QM : List Nat := [1,4,8,32,64,0x80]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 63 2 6 64 65 0xfff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d1_0 : List (List Nat) := [[w222,w285],[w93,w95]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1_0 : LevelN true n37_T 1 n37_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_d1 : List (List Nat) := n37_d1_0
theorem n37_l1 : LevelN true n37_T 1 n37_d1 := n37_l1_0
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 2 = n37_d1.length := by decide +kernel
def n37_d2_0 : List (List Nat) := [[w158,w209,w285],[w93,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 :=
  levelStep_fast (nl := 2) (nx := n37_x1) (hintWords 2 64 [2]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 2 = n37_d2.length := by decide +kernel
def n37_d3_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 2) (nx := n37_x2) (hintWords 4 32 [0xc6]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0x12fe12fe12fe12fe
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n38_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n38_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n38_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n38_B n37_B n37_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,2,3,4,5,6,7,9,12],[0,8,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x1000]
def n38_QM : List Nat := [1,0x100,0x400,0x800,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w158,w209,w234,w266,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 1) (nx := n38_x4) (hintWords 8 21 [0x1b6d1840000,0xdb600]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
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

def n39_T : Nat := 0x12fefefe12fefefe
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n39_B n38_B n38_L (by decide +kernel)
def n39_Z : List SliceD := [(0xff00ff00,6,[0,1,2,4],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,2,4,9,10,11,12,13,14,15,17,18,19,20,25,28],[0,8,16,24,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x2000000,0x10000000]
def n39_QM : List Nat := [1,0x100,0x10000,0x1000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 25 25 511 16 9 512 0x8040201008040201008040201008040201 0xffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d6_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x14941cc210425,0x212031bdcd62c00,0x2939440000000,0xc5ed500000,0]) n39_cfg (LevelN_nil true n39_T 5) rfl rfl (by decide +kernel)
def n39_d6 : List (List Nat) := n39_d6_0
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := n39_l6_0
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)

def n40_T : Nat := 0x3a3a3a3a3a3a3a3a
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,3,4,5],[0,2,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,16,32]
def n40_QM : List Nat := [1,4,64,0x80]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 15 4 4 16 0x1111 0xffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d2_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 1) rfl rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 1 = n40_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 3 :=
  lowSearch n40_B n40_l2 (by decide +kernel)

def n41_T : Nat := 0x2eaa2eaa2eaa2eaa
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,10,14),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n41_B n40_B n40_L (by decide +kernel)
def n41_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,3,5,7,9,10,11,13],[0,2,4,6,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,32,0x80,0x200,0x400,0x800,0x2000]
def n41_QM : List Nat := [1,4,16,64,0x100,0x1000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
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

def n44_T : Nat := 0xf044f044f044f044
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n9_B n9_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[2,6,12,13,14,15],[0,1,3,4,5,7,8,9,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,64,0x1000,0x2000,0x4000,0x8000]
def n44_QM : List Nat := [1,2,8,16,32,0x80,0x100,0x200,0x400,0x800]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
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

def n47_T : Nat := 0x2ae02ae02ae02ae
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n47_B n34_B n34_L (by decide +kernel)
def n47_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n47_s0
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,32,0x80,0x200]
def n47_QM : List Nat := [1,16,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 :=
  lowSearch n47_B n47_l4 (by decide +kernel)

def n48_T : Nat := 0x2fe02fe02fe02fe
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n34_B n34_L (by decide +kernel)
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
def n48_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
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

def n49_T : Nat := 0x2feaeae02feaeae
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,18,26),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n49_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n49_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xcccccccc,4,[0,2,3,4],true) :=
  mkSlice (w := 2) n49_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n49_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0x30303030,3,[0,3,4],false) :=
  mkSlice (w := 4) n49_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s6 : SliceProp true n49_R n49_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n49_B n48_B n48_L (by decide +kernel)
def n49_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0xf0f0f0f,4,[0,1,3,4],false),(0x30303030,3,[0,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
  · exact n49_s5
  · exact n49_s6
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[]),(1,[]),(2,[]),(6,[(1,1,2)]),(3,[]),(5,[(1,1,2)]),(3,[(0,2,3)]),(4,[]),(5,[(2,1,2)]),(5,[]),(6,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[1,2,5,7,9,10,11,13,15,17,18,19,20,21,22,25],[0,4,6,8,12,14,16,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,32,0x80,0x200,0x400,0x800,0x2000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x2000000]
def n49_QM : List Nat := [1,16,64,0x100,0x1000,0x4000,0x10000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 15 15 16383 16 14 16384 0x40010004001000400100040010004001000400100040010004001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w158,w234,w285,w288,w323],[w71,w158,w234,w288,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xaa]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 2 = n49_d4.length := by decide +kernel
def n49_d5_0 : List (List Nat) := [[w158,w234,w285,w294,w323],[w71,w158,w234,w294,w323],[w158,w209,w234,w288,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_0 : LevelN true n49_T 5 n49_d5_0 :=
  levelStep_fast (nl := 2) (nx := n49_x4) (hintWords 32 12 [0x4bcc64990728400,0x83c426416801425,0x1b54a]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_d5 : List (List Nat) := n49_d5_0
theorem n49_l5 : LevelN true n49_T 5 n49_d5 := n49_l5_0
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 3 = n49_d5.length := by decide +kernel
def n49_d6_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_0 : LevelN true n49_T 6 n49_d6_0 :=
  levelStep_fast (nl := 3) (nx := n49_x5) (hintWords 32 12 [0x210842108421084,0x6b4d02bcc521084,0x721ad6b4c5315ad,0x6b5ad8b568]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_d6 : List (List Nat) := n49_d6_0
theorem n49_l6 : LevelN true n49_T 6 n49_d6 := n49_l6_0
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)

def n50_T : Nat := 0xc044c044c044c044
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[2,6,14,15],[0,1,3,4,5,7,8,9,10,11,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,64,0x4000,0x8000]
def n50_QM : List Nat := [1,2,8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_0 : LevelN true n50_T 3 n50_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_d3 : List (List Nat) := n50_d3_0
theorem n50_l3 : LevelN true n50_T 3 n50_d3 := n50_l3_0
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)

def n51_T : Nat := 0xb8b8b8b8b8b8b8b8
def n51_R : List Nat := [0,1,2]
def n51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
def n51_Z : List SliceD := []
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by simp [n51_Z]
def n51_C : List (Nat × List (Nat × Nat × Nat)) := []
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [8,16,32,0x80]
def n51_QM : List Nat := [1,2,4,64]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 0 0 15 4 4 16 0x1111 0xffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d2_0 : List (List Nat) := [[w158,w209,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l2_0 : LevelN true n51_T 2 n51_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n51_cfg (LevelN_nil true n51_T 1) rfl rfl (by decide +kernel)
def n51_d2 : List (List Nat) := n51_d2_0
theorem n51_l2 : LevelN true n51_T 2 n51_d2 := n51_l2_0
def n51_x2 := toC16 n51_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len2 : 1 = n51_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 3 :=
  lowSearch n51_B n51_l2 (by decide +kernel)

def n52_T : Nat := 0xf8b8f8b8f8b8f8b8
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
def n52_Z : List SliceD := []
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by simp [n52_Z]
def n52_C : List (Nat × List (Nat × Nat × Nat)) := []
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[3,4,5,7,11,12,13,14,15],[0,1,2,6,8,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def n52_QM : List Nat := [1,2,4,64,0x100,0x200,0x400]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 1 = n52_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 4 :=
  lowSearch n52_B n52_l3 (by decide +kernel)

def n54_T : Nat := 0x38b838b838b838b8
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n54_B n32_B n32_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[3,4,5,7,11,12,13],[0,1,2,6,8,9,10,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x2000]
def n54_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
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

def n55_T : Nat := 0x38f838f838f838f8
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n55_B n32_B n32_L (by decide +kernel)
def n55_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n55_s0
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[3,4,5,6,7,11,12,13],[0,1,2,8,9,10,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000]
def n55_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 1 = n55_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 5 :=
  lowSearch n55_B n55_l4 (by decide +kernel)

def n56_T : Nat := 0x38f8b8b838f8b8b8
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,22,30),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n56_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n56_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f0f0f0,4,[0,1,3,4],true) :=
  mkSlice (w := 4) n56_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n56_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n56_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n56_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s6 : SliceProp true n56_R n56_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n56_B n55_B n55_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xff,3,[0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
  · exact n56_s6
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(1,[]),(4,[(0,0,1)]),(6,[(0,0,1)]),(1,[(0,1,3)]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[]),(6,[(0,1,3)]),(4,[(0,1,3)]),(6,[(0,2,3)]),(0,[(2,0,3),(2,1,4)]),(4,[(0,2,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[3,4,5,7,11,12,13,15,19,20,21,22,23,27,28,29],[0,1,2,6,8,9,10,14,16,17,18,24,25,26,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x2000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x10000000,0x20000000]
def n56_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x40000000,0x80000000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 23 23 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d4_0 : List (List Nat) := [[w144,w163,w234,w294,w323],[w144,w209,w223,w234,w323],[w144,w209,w226,w234,w294],[w98,w158,w209,w234,w323],[w96,w158,w209,w234,w294],[w75,w158,w209,w234,w323],[w73,w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x7d5ec]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 7 = n56_d4.length := by decide +kernel
def n56_d5_0 : List (List Nat) := [[w144,w209,w234,w294,w323],[w158,w163,w209,w234,w294,w323],[w158,w183,w209,w234,w323],[w158,w199,w209,w234,w294],[w158,w209,w223,w234,w323],[w158,w209,w226,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 7) (nx := n56_x4) (hintWords 32 12 [0x5e5585a5494dc00,0x689c14c1ee6dd4b,0x792034c9f24ca5a,0x7f1a5c4df34cdfb,0x7bce7cd234a19d4,0x5a367a2167b19d]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 6 = n56_d5.length := by decide +kernel
def n56_d6_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 6) (nx := n56_x5) (hintWords 32 12 [0x2e0,0xcb9314e00000000,0xdba1084350739ce,0x83a1084390739ce,0x739ce]) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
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

def n60_T : Nat := 0xff004040ff004040
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n60_B n20_B n20_L (by decide +kernel)
def n60_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[6,14,24,25,26,27,28,29,30,31],[2,4,7,8,9,10,11,12,13,15,16,17,18,19,20,22])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [64,0x4000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_QM : List Nat := [4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 2 2 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d4_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [4]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 1 = n60_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 5 :=
  lowSearch n60_B n60_l4 (by decide +kernel)

def n61_T : Nat := 0x8f808f808f808f8
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n61_B n34_B n34_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n61_s0
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [8,16,32,64,0x80,0x800]
def n61_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 1 = n61_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 4 :=
  lowSearch n61_B n61_l3 (by decide +kernel)

def n62_T : Nat := 0x8f8f8f808f8f8f8
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n62_B n35_B n35_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n62_s0
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[3,4,5,6,7,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,8,9,10,16,17,18,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def n62_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 2 2 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d4_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n62_cfg (LevelN_nil true n62_T 3) rfl rfl (by decide +kernel)
def n62_d4 : List (List Nat) := n62_d4_0
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := n62_l4_0
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 1 = n62_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 5 :=
  lowSearch n62_B n62_l4 (by decide +kernel)

def n63_T : Nat := 0xfc44fc44fc44fc44
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
def n63_Z : List SliceD := []
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by simp [n63_Z]
def n63_C : List (Nat × List (Nat × Nat × Nat)) := []
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[2,6,10,11,12,13,14,15],[0,1,3,4,5,7,8,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [4,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n63_QM : List Nat := [1,2,8,16,32,0x80,0x100,0x200]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d3_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n63_cfg (LevelN_nil true n63_T 2) rfl rfl (by decide +kernel)
def n63_d3 : List (List Nat) := n63_d3_0
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := n63_l3_0
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 1 = n63_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 4 :=
  lowSearch n63_B n63_l3 (by decide +kernel)

def n64_T : Nat := 0xfc004444fc004444
def n64_R : List Nat := [0,1,2,3,4]
def n64_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,24,28),(3,18,26),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n64_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0xc0c0c0c,3,[0,3,4],true) :=
  mkSlice (w := 2) n64_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s2 : SliceProp true n64_R n64_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n64_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s3 : SliceProp true n64_R n64_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n64_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s4 : SliceProp true n64_R n64_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n64_B n63_B n63_L (by decide +kernel)
def n64_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xc0c0c0c,3,[0,3,4],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n64_s0
  · exact n64_s1
  · exact n64_s2
  · exact n64_s3
  · exact n64_s4
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(4,[])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[[]],[2,6,10,14,26,27,28,29,30,31],[0,3,4,7,8,11,12,13,15,18,19,20,21,22,24,25])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,64,0x400,0x4000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n64_QM : List Nat := [1,8,16,0x80,0x100,0x800,0x1000,0x2000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 5 5 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d3_0 : List (List Nat) := [[w209,w234,w288,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 2) rfl rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 1 = n64_d3.length := by decide +kernel
def n64_d4_0 : List (List Nat) := [[w209,w234,w294,w323,w338],[w158,w209,w234,w288,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 1) (nx := n64_x3) (hintWords 8 21 [45]) n64_cfg n64_l3 n64_len3 rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 2 = n64_d4.length := by decide +kernel
def n64_d5_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l5_0 : LevelN true n64_T 5 n64_d5_0 :=
  levelStep_fast (nl := 2) (nx := n64_x4) (hintWords 8 21 [0x9934da148]) n64_cfg n64_l4 n64_len4 rfl (by decide +kernel)
def n64_d5 : List (List Nat) := n64_d5_0
theorem n64_l5 : LevelN true n64_T 5 n64_d5 := n64_l5_0
def n64_x5 := toC16 n64_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len5 : 1 = n64_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 6 :=
  lowSearch n64_B n64_l5 (by decide +kernel)

def n65_T : Nat := 0xbbf8bbf8bbf8bbf8
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n65_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n65_B n51_B n51_L (by decide +kernel)
def n65_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n65_s0
  · exact n65_s1
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,15],[0,1,2,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000]
def n65_QM : List Nat := [1,2,4,0x400,0x4000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d3_0 : List (List Nat) := [[w132,w209,w234,w294],[w158,w209,w294,w317]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_0 : LevelN true n65_T 3 n65_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n65_cfg (LevelN_nil true n65_T 2) rfl rfl (by decide +kernel)
def n65_d3 : List (List Nat) := n65_d3_0
theorem n65_l3 : LevelN true n65_T 3 n65_d3 := n65_l3_0
def n65_x3 := toC16 n65_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len3 : 2 = n65_d3.length := by decide +kernel
def n65_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 2) (nx := n65_x3) (hintWords 4 32 [0x78]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 1 = n65_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 5 :=
  lowSearch n65_B n65_l4 (by decide +kernel)

def n67_T : Nat := 0xfff8bbf8fff8bbf8
def n67_R : List Nat := [0,1,2,3,4]
def n67_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n67_B n65_B n65_L (by decide +kernel)
def n67_Z : List SliceD := [(0xffff,5,[0,1,2,3],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n67_s0
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[3,4,5,6,8,9,11,12,15,19,20,21,22,24,25,26],[0,1,2,10,14,16,17,18])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [8,16,32,64,0x100,0x200,0x800,0x1000,0x8000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def n67_QM : List Nat := [1,2,4,0x400,0x4000,0x10000,0x20000,0x40000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 5 5 255 16 8 256 0x1010101010101010101010101010101 0xffffffffffffffffffffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d5_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l5_0 : LevelN true n67_T 5 n67_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4928d2488]) n67_cfg (LevelN_nil true n67_T 4) rfl rfl (by decide +kernel)
def n67_d5 : List (List Nat) := n67_d5_0
theorem n67_l5 : LevelN true n67_T 5 n67_d5 := n67_l5_0
def n67_x5 := toC16 n67_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len5 : 1 = n67_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 6 :=
  lowSearch n67_B n67_l5 (by decide +kernel)

def n68_T : Nat := 0x308030803080308
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s0 : SliceProp true n68_R n68_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n68_B n37_B n37_L (by decide +kernel)
def n68_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n68_s0
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[],[3,8,9],[0,1,2,4,5,6,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [8,0x100,0x200]
def n68_QM : List Nat := [1,2,4,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d4_0 : List (List Nat) := [[w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n68_cfg (LevelN_nil true n68_T 3) rfl rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 5 :=
  lowSearch n68_B n68_l4 (by decide +kernel)

def n69_T : Nat := 0x308bbf80308bbf8
def n69_R : List Nat := [0,1,2,3,4]
def n69_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n69_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s1 : SliceProp true n69_R n69_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n69_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s2 : SliceProp true n69_R n69_T (0x11111111,3,[2,3,4],false) :=
  mkSlice (w := 0) n69_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s3 : SliceProp true n69_R n69_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n69_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s4 : SliceProp true n69_R n69_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n69_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s5 : SliceProp true n69_R n69_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n69_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s6 : SliceProp true n69_R n69_T (0xff00ff00,4,[0,1,2,4],true) :=
  mkSlice (w := 8) n69_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s7 : SliceProp true n69_R n69_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n69_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s8 : SliceProp true n69_R n69_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n69_B n68_B n68_L (by decide +kernel)
def n69_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x11111111,3,[2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,5,[0,1,2,3],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n69_s0
  · exact n69_s1
  · exact n69_s2
  · exact n69_s3
  · exact n69_s4
  · exact n69_s5
  · exact n69_s6
  · exact n69_s7
  · exact n69_s8
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(0,[]),(3,[]),(0,[(0,0,2)]),(5,[(0,0,1)]),(4,[(0,0,1)]),(2,[]),(7,[(0,0,1)]),(8,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(8,[(2,1,2)]),(3,[(1,1,2)]),(1,[(0,0,2),(1,1,4)]),(7,[(1,2,3)]),(8,[(1,2,3)]),(8,[(3,2,3)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,15,19,24,25],[0,1,2,10,14,16,17,18,20,21,22,23,26,27,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x1000000,0x2000000]
def n69_QM : List Nat := [1,2,4,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 31 31 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d4_0 : List (List Nat) := [[w144,w183,w234,w317,w323],[w158,w209,w269,w274,w294],[w36,w158,w209,w274,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_0 : LevelN true n69_T 4 n69_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n69_cfg (LevelN_nil true n69_T 3) rfl rfl (by decide +kernel)
def n69_d4 : List (List Nat) := n69_d4_0
theorem n69_l4 : LevelN true n69_T 4 n69_d4 := n69_l4_0
def n69_x4 := toC16 n69_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len4 : 3 = n69_d4.length := by decide +kernel
def n69_d5_0 : List (List Nat) := [[w144,w183,w234,w294,w323],[w144,w209,w234,w294,w317,w323],[w80,w144,w209,w234,w294,w323],[w158,w209,w234,w274,w294,w323],[w158,w209,w274,w294,w323],[w158,w183,w209,w234,w317,w323],[w158,w209,w234,w243,w294,w323],[w46,w80,w158,w209,w234,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_0 : LevelN true n69_T 5 n69_d5_0 :=
  levelStep_fast (nl := 3) (nx := n69_x4) (hintWords 64 10 [0x3df1cd3cf38e000,0x6da6173d348d45f,0x1a51f860]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5 : List (List Nat) := n69_d5_0
theorem n69_l5 : LevelN true n69_T 5 n69_d5 := n69_l5_0
def n69_x5 := toC16 n69_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len5 : 8 = n69_d5.length := by decide +kernel
def n69_d6_0 : List (List Nat) := [[w144,w209,w234,w294,w323],[w71,w158,w209,w234,w294,w323],[w158,w183,w209,w234,w294,w323],[w46,w158,w209,w234,w294,w323],[w158,w209,w234,w294,w317,w323],[w80,w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_0 : LevelN true n69_T 6 n69_d6_0 :=
  levelStep_fast (nl := 8) (nx := n69_x5) (hintWords 64 10 [0x30c30c30c300000,0x34d34d34c30c30c,0x40d34d34d34d35f,0x4d3492413421420,0x5423415030000d2,0xc33576185d5596,0x64d35134d3540c3,0x54411f344004004,0x354515563895506,0x54d3513576185c7,0x50454600019590d,0x3576185c53545a5,0x24982658d34d546,0x45691a680240249,0x5152d551450d58d,0x5985d759d75429c,0x34d54b0002d7618,0x8576185c8509551,0x79451552654b2cb,30]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6 : List (List Nat) := n69_d6_0
theorem n69_l6 : LevelN true n69_T 6 n69_d6 := n69_l6_0
def n69_x6 := toC16 n69_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len6 : 6 = n69_d6.length := by decide +kernel
def n69_d7_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l7_0 : LevelN true n69_T 7 n69_d7_0 :=
  levelStep_fast (nl := 6) (nx := n69_x6) (hintWords 64 10 [0x7c0,0x354000000000000,0x358357362361360,0x6175d46149148d4,0x5d8]) n69_cfg n69_l6 n69_len6 rfl (by decide +kernel)
def n69_d7 : List (List Nat) := n69_d7_0
theorem n69_l7 : LevelN true n69_T 7 n69_d7 := n69_l7_0
def n69_x7 := toC16 n69_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len7 : 1 = n69_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 8 :=
  lowSearch n69_B n69_l7 (by decide +kernel)

def n70_T : Nat := 0x308fff80308fff8
def n70_R : List Nat := [0,1,2,3,4]
def n70_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n70_B n38_B n38_L (by decide +kernel)
def n70_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n70_s0
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,24,25],[0,1,2,16,17,18,20,21,22,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x1000000,0x2000000]
def n70_QM : List Nat := [1,2,4,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 25 25 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d6_0 : List (List Nat) := [[w158,w209,w234,w294,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l6_0 : LevelN true n70_T 6 n70_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0,0x94000000000000,0x7358b5250730841,0xb56939448480c6f,0x317]) n70_cfg (LevelN_nil true n70_T 5) rfl rfl (by decide +kernel)
def n70_d6 : List (List Nat) := n70_d6_0
theorem n70_l6 : LevelN true n70_T 6 n70_d6 := n70_l6_0
def n70_x6 := toC16 n70_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len6 : 1 = n70_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 7 :=
  lowSearch n70_B n70_l6 (by decide +kernel)

def n71_T : Nat := 0x308fff8bbf8bbf8
def n71_R : List Nat := [0,1,2,3,4,5]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,36,52),(5,10,42)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0x5555555555555555,7,[1,2,3,4,5],false) :=
  mkSlice (w := 0) n71_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false) :=
  mkSlice (w := 1) n71_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s2 : SliceProp true n71_R n71_T (0x1111111111111111,4,[2,3,4,5],false) :=
  mkSlice (w := 0) n71_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s3 : SliceProp true n71_R n71_T (0xcccccccccccccccc,7,[0,2,3,4,5],false) :=
  mkSlice (w := 2) n71_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s4 : SliceProp true n71_R n71_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) :=
  mkSlice (w := 0) n71_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s5 : SliceProp true n71_R n71_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],true) :=
  mkSlice (w := 4) n71_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s6 : SliceProp true n71_R n71_T (0xff00ff00ff00ff,5,[0,1,2,4,5],false) :=
  mkSlice (w := 0) n71_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s7 : SliceProp true n71_R n71_T (0xff00ff00ff00ff00,6,[0,1,2,4,5],true) :=
  mkSlice (w := 8) n71_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s8 : SliceProp true n71_R n71_T (0xffff0000ffff,6,[0,1,2,3,5],false) :=
  mkSlice (w := 0) n71_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s9 : SliceProp true n71_R n71_T (0xffff0000ffff0000,8,[0,1,2,3,5],false) :=
  mkSlice (w := 16) n71_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s10 : SliceProp true n71_R n71_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n71_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s11 : SliceProp true n71_R n71_T (0xffffffff00000000,7,[0,1,2,3,4],false) :=
  mkSlice (w := 32) n71_B n70_B n70_L (by decide +kernel)
def n71_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0x1111111111111111,4,[2,3,4,5],false),(0xcccccccccccccccc,7,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],true),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xff00ff00ff00ff00,6,[0,1,2,4,5],true),(0xffff0000ffff,6,[0,1,2,3,5],false),(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xffff,5,[0,1,2,3],false),(0xffffffff00000000,7,[0,1,2,3,4],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n71_s0
  · exact n71_s1
  · exact n71_s2
  · exact n71_s3
  · exact n71_s4
  · exact n71_s5
  · exact n71_s6
  · exact n71_s7
  · exact n71_s8
  · exact n71_s9
  · exact n71_s10
  · exact n71_s11
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[(0,0,1)]),(9,[(3,0,1)]),(9,[(1,0,2)]),(9,[(2,0,2)]),(9,[(1,0,3)]),(9,[(2,0,3)]),(9,[]),(9,[(1,0,4)]),(9,[(2,0,4)]),(9,[(0,1,2)]),(9,[(1,1,2)]),(9,[(2,1,2)]),(9,[(3,1,2)]),(9,[(0,1,3)]),(9,[(1,1,3)]),(9,[(2,1,3)]),(9,[(3,1,3)]),(9,[(0,1,4)]),(9,[(1,1,4)]),(9,[(2,1,4)]),(9,[(3,1,4)]),(9,[(0,2,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(9,[(3,2,3)]),(9,[(0,2,4)]),(9,[(1,2,4)]),(9,[(2,2,4)]),(9,[(3,2,4)]),(9,[(0,3,4)]),(9,[(1,3,4)]),(9,[(2,3,4)]),(9,[(3,3,4)]),(0,[]),(3,[(1,0,1)]),(9,[(1,0,2),(0,1,5)]),(1,[(1,0,1)]),(9,[(3,0,1),(3,2,5)]),(7,[(1,1,2)]),(7,[(3,1,2)]),(0,[(3,0,2)]),(4,[(0,1,2),(0,0,1)]),(11,[(0,0,1),(1,2,5)]),(0,[(0,0,2)]),(5,[(0,1,2)]),(7,[]),(11,[(0,1,3)]),(7,[(0,0,1),(1,2,5)]),(9,[(0,0,1),(1,2,5)]),(9,[(0,0,1),(3,2,5)]),(4,[(0,0,1)]),(5,[]),(11,[]),(3,[(1,0,1),(3,2,3)]),(5,[(3,2,3)]),(3,[(3,2,3),(1,0,1)]),(0,[(3,2,3)]),(5,[(0,3,4)]),(3,[(1,0,1),(0,3,4)]),(0,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(2,0,4)]),(0,[(0,3,4)]),(4,[(0,0,1),(0,3,4)]),(3,[]),(9,[(1,0,3),(0,1,5)]),(9,[(0,1,3),(0,0,1)]),(4,[(0,0,1),(0,1,2)]),(0,[(0,0,2),(1,1,5)]),(9,[(0,0,1),(0,1,3)]),(5,[(0,1,2),(2,3,5)]),(3,[(1,1,2)]),(6,[(0,0,1)]),(0,[(0,0,2),(1,1,2)]),(7,[(1,1,2),(0,3,5)]),(3,[(1,1,2),(0,3,5)]),(3,[(0,1,3),(1,2,5)]),(7,[(1,1,2),(0,4,5)]),(3,[(1,1,2),(0,4,5)]),(11,[(0,0,1),(0,1,3)]),(11,[(0,1,3),(1,2,5)]),(0,[(0,0,2),(2,1,5)]),(2,[]),(7,[(0,0,1),(1,1,2)]),(2,[(0,2,3)]),(6,[(0,0,1),(0,3,4)]),(3,[(2,1,2)]),(11,[(0,1,3),(2,2,5)]),(7,[(3,1,2),(0,0,1)]),(3,[(2,1,2),(3,2,4)]),(9,[(0,0,1),(3,1,3)]),(0,[(0,0,2),(2,3,5)]),(3,[(0,3,4),(1,2,5)]),(6,[(0,3,4),(0,0,1)]),(3,[(3,2,3)]),(11,[(0,0,1)]),(11,[(0,1,3),(3,0,5)]),(0,[(0,0,2),(1,4,5)]),(0,[(0,0,2),(1,2,4)]),(7,[(3,1,4)]),(11,[(0,1,3),(0,0,1)]),(7,[(0,0,1)]),(0,[(1,1,2),(0,0,2)]),(1,[(1,1,2)]),(11,[(0,1,3),(1,2,3)]),(4,[(0,0,1),(3,1,2)]),(11,[(0,0,1),(1,2,3)]),(0,[(0,0,2),(3,1,2)]),(3,[(1,1,2),(0,1,3)]),(1,[(3,1,3),(1,1,2)]),(7,[(3,2,3)]),(3,[(2,2,4),(1,1,5)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(0,[(3,1,2),(0,0,2)]),(1,[(3,1,2)]),(11,[(3,2,3),(0,1,3)]),(11,[(3,2,3),(0,0,1)]),(1,[(3,1,4)]),(7,[(3,2,4)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,0,2),(0,3,4)]),(3,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(3,0,2)]),(3,[(0,3,4)]),(3,[(0,3,4),(2,2,4)]),(1,[(0,3,4),(1,0,5)]),(1,[(3,0,3),(0,4,5)]),(0,[(1,1,2)]),(9,[(1,2,3),(3,0,1)]),(9,[(1,2,3),(0,0,1)]),(11,[(1,2,3)]),(0,[(1,1,2),(0,0,5)]),(1,[]),(11,[(1,2,3),(0,1,5)]),(9,[(0,0,1),(1,2,3)]),(9,[(0,0,1),(3,2,3)]),(0,[(2,2,4),(1,1,5)]),(11,[(0,0,1),(1,4,5)]),(9,[(0,0,1),(2,2,3)]),(0,[(1,1,2),(0,3,5)]),(4,[(0,2,3),(0,0,1)]),(8,[(0,0,1)]),(7,[(0,0,1),(1,3,5)]),(10,[(0,0,1)]),(0,[(1,1,2),(0,4,5)]),(1,[(1,1,2),(0,4,5)]),(4,[(0,2,4),(0,0,1)]),(4,[(0,0,1),(0,2,4)]),(7,[(0,0,1),(2,2,5)]),(0,[(3,1,2)]),(9,[(0,0,1),(1,3,5)]),(9,[(0,0,1),(3,3,5)]),(3,[(3,1,2),(1,0,5)]),(4,[(0,0,1),(1,2,5)]),(3,[(3,1,2)]),(9,[(0,0,1),(0,2,3)]),(7,[(0,0,1),(0,2,3)]),(0,[(3,1,2),(2,3,5)]),(9,[(3,2,3),(3,0,1)]),(4,[(3,2,3),(0,0,1)]),(3,[(3,1,2),(2,3,5)]),(4,[(0,0,1),(3,2,3)]),(9,[(3,2,3),(0,0,1)]),(11,[(3,2,3)]),(0,[(3,1,4)]),(0,[(1,1,4)]),(9,[(0,0,1),(1,4,5)]),(9,[(0,0,1),(3,4,5)]),(3,[(3,1,4),(1,0,5)]),(4,[(0,0,1),(1,4,5)]),(11,[(0,0,1),(2,2,5)]),(3,[(3,1,4)]),(0,[(3,1,4),(2,0,5)]),(4,[(2,1,4),(0,0,1)]),(9,[(0,0,1),(1,1,4)]),(9,[(0,0,1),(2,1,4)]),(4,[(0,0,1),(2,1,4)]),(11,[(0,0,1),(0,1,2)]),(1,[(0,3,4)]),(3,[(3,1,4),(3,3,5)]),(3,[(3,1,4),(0,3,5)]),(9,[(0,0,1),(1,2,4)]),(9,[(0,0,1),(3,2,4)]),(0,[(3,1,4),(2,3,5)]),(9,[(3,2,4),(3,0,1)]),(4,[(2,3,4),(0,0,1)]),(3,[(3,1,4),(2,3,5)]),(11,[(0,0,1),(0,2,4)]),(9,[(0,0,1),(0,2,4)]),(4,[(0,0,1),(2,3,4)]),(9,[(3,2,4),(0,0,1)]),(0,[(0,3,4),(3,1,4)]),(3,[(0,3,4),(3,1,4)]),(0,[(3,1,4),(0,3,4)]),(4,[(0,3,4),(0,0,1)]),(0,[(0,3,4),(1,1,4)]),(3,[(3,1,4),(0,3,4)]),(11,[(0,0,1),(3,3,4)]),(0,[(3,2,3),(2,4,5)]),(9,[(0,3,4),(3,0,1)]),(3,[(3,2,3),(2,4,5)]),(9,[(0,0,1),(3,3,4)]),(11,[(3,3,4),(0,0,1)]),(0,[(0,2,4)]),(3,[(0,2,4),(1,0,5)]),(11,[(0,0,1),(1,3,5)]),(9,[(0,3,4),(0,0,1)]),(3,[(0,2,4)]),(0,[(0,2,4),(2,0,5)]),(0,[(0,0,2),(3,4,5)]),(0,[(2,0,4),(2,2,5)]),(11,[(2,1,3),(0,0,1)]),(7,[(2,1,4),(0,0,1)]),(3,[(0,3,4),(0,2,4)]),(3,[(0,2,4),(3,3,5)]),(3,[(0,2,4),(0,3,5)]),(9,[(0,0,1),(0,3,4)]),(9,[(0,0,1),(2,3,4)]),(0,[(0,2,4),(2,3,5)]),(3,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(0,3,4)]),(0,[(0,3,4),(0,2,4)]),(0,[(0,3,4),(2,2,4)]),(3,[(0,2,4),(0,3,4)]),(0,[(3,2,4)]),(3,[(3,2,4),(1,0,5)]),(1,[(3,2,4),(1,0,5)]),(0,[(1,2,4)]),(11,[(0,0,1),(2,3,5)]),(3,[(3,2,4)]),(0,[(3,2,4),(2,0,5)]),(1,[(3,2,4),(2,0,5)]),(9,[(0,0,1),(1,3,4)]),(9,[(3,3,4),(3,0,1)]),(9,[(3,3,4),(0,0,1)]),(4,[(3,2,4),(0,0,1)]),(9,[(1,0,4),(0,1,5)]),(9,[(3,0,1),(3,4,5)]),(0,[(0,3,4),(2,0,5)]),(3,[(0,3,4),(2,1,5)]),(9,[(2,1,4),(0,0,1)]),(11,[(2,1,4),(0,0,1)]),(3,[(0,3,4),(1,1,5)]),(11,[(0,0,1),(1,2,4)]),(9,[(0,0,1),(2,2,4)]),(11,[(0,0,1),(1,3,4)]),(3,[(0,3,4),(2,2,5)]),(11,[(2,3,4),(0,0,1)]),(3,[(2,0,1)]),(9,[(2,0,2),(2,1,5)]),(0,[(1,0,1)]),(9,[(3,0,1),(1,2,5)]),(4,[(3,0,1)]),(11,[(3,0,1),(1,2,5)]),(7,[(3,0,1),(1,2,5)]),(3,[(3,2,3),(2,0,1)]),(1,[(3,2,3)]),(4,[(3,2,3),(3,0,1)]),(4,[(3,0,1),(0,2,4)]),(3,[(2,0,1),(0,3,4)]),(4,[(3,0,1),(0,3,4)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(9,[(3,0,1),(1,1,2)]),(5,[(3,0,1)]),(9,[(2,1,2),(3,0,1)]),(7,[(2,1,2),(3,0,1)]),(9,[(3,0,1),(2,1,2)]),(1,[(2,0,1),(2,3,5)]),(0,[(2,0,1),(2,3,5)]),(3,[(0,1,3)]),(11,[(3,0,1),(2,1,2)]),(11,[(2,1,2),(0,0,5)]),(11,[(2,1,2)]),(7,[(3,0,1),(2,1,2)]),(1,[(2,0,1),(3,2,3)]),(1,[(3,2,3),(2,0,1)]),(1,[(2,0,1),(0,3,4)]),(11,[(2,1,2),(3,0,1)]),(5,[(3,0,1),(0,3,4)]),(9,[(3,0,1),(1,2,3)]),(7,[(3,0,1)]),(9,[(3,0,1),(3,2,3)]),(1,[(2,2,4),(1,1,5)]),(11,[(3,0,1)]),(9,[(3,0,1),(2,2,3)]),(11,[(3,0,1),(1,2,3)]),(4,[(0,2,3),(3,0,1)]),(1,[(1,1,2),(0,3,5)]),(8,[(3,0,1)]),(4,[(3,0,1),(0,2,3)]),(10,[(3,0,1)]),(4,[(0,2,4),(3,0,1)]),(3,[(1,1,2),(0,3,4)]),(9,[(3,0,1),(1,3,5)]),(9,[(3,0,1),(3,3,5)]),(3,[(3,1,2),(2,0,5)]),(4,[(3,0,1),(1,2,5)]),(9,[(3,0,1),(0,2,3)]),(7,[(3,0,1),(0,2,3)]),(1,[(3,1,2),(2,3,5)]),(4,[(3,0,1),(3,2,3)]),(11,[(3,2,3),(3,0,1)]),(1,[(1,1,4)]),(9,[(3,0,1),(1,4,5)]),(3,[(3,1,4),(2,0,5)]),(4,[(3,0,1),(1,4,5)]),(11,[(3,0,1),(2,2,5)]),(9,[(3,0,1),(1,2,4)]),(9,[(3,0,1),(3,2,4)]),(1,[(3,1,4),(2,3,5)]),(4,[(2,3,4),(3,0,1)]),(4,[(3,0,1),(2,3,4)]),(9,[(3,0,1),(0,2,4)]),(1,[(0,3,4),(3,1,4)]),(4,[(0,3,4),(3,0,1)]),(1,[(3,1,4),(0,3,4)]),(11,[(3,0,1),(3,3,4)]),(1,[(3,2,3),(2,4,5)]),(9,[(3,0,1),(3,3,4)]),(11,[(3,3,4),(3,0,1)]),(1,[(0,2,4)]),(3,[(0,2,4),(2,0,5)]),(11,[(3,0,1),(1,3,5)]),(9,[(3,0,1),(0,3,4)]),(3,[(0,2,4),(1,1,5)]),(9,[(3,0,1),(2,3,4)]),(1,[(0,2,4),(2,3,5)]),(1,[(0,2,4),(0,3,4)]),(1,[(0,3,4),(0,2,4)]),(1,[(3,2,4)]),(3,[(3,2,4),(2,0,5)]),(0,[(3,2,4),(1,0,5)]),(1,[(1,2,4)]),(11,[(3,0,1),(2,3,5)]),(11,[(3,0,1),(0,1,3)]),(9,[(3,0,1),(1,3,4)]),(4,[(3,2,4),(3,0,1)]),(3,[(0,3,4),(2,0,5)]),(9,[(2,0,4),(2,1,5)]),(11,[(3,0,1),(1,4,5)]),(9,[(3,0,1),(2,2,4)]),(1,[(0,3,4),(1,2,5)]),(4,[]),(0,[(0,0,1)]),(1,[(1,0,3)]),(1,[(3,0,2)]),(7,[(1,0,2),(0,1,5)]),(1,[(1,0,2)]),(1,[(3,2,3),(1,0,5)]),(1,[(3,0,3)]),(3,[(1,0,1),(2,3,5)]),(0,[(0,0,1),(2,3,5)]),(4,[(0,0,1),(2,3,5)]),(11,[(1,0,2),(0,1,5)]),(1,[(1,0,4)]),(1,[(0,0,2)]),(5,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(2,0,4)]),(7,[(1,0,2)]),(9,[(1,0,2),(2,1,3)]),(4,[(0,1,2)]),(1,[(2,0,2)]),(9,[(1,0,2),(1,3,5)]),(9,[(1,0,2),(3,3,5)]),(3,[(1,0,1),(3,2,5)]),(4,[(0,1,2),(2,0,5)]),(9,[(1,0,2),(3,1,3)]),(9,[(1,0,2),(0,1,3)]),(1,[(0,0,2),(2,3,5)]),(8,[(1,0,2)]),(10,[(1,0,2)]),(4,[(0,1,2),(2,3,5)]),(9,[(0,1,3),(2,0,2)]),(11,[(1,0,2)]),(9,[(0,1,3),(1,0,2)]),(11,[(0,1,3),(1,0,2)]),(4,[(2,1,2)]),(9,[(1,0,2),(1,1,3)]),(3,[(0,2,3),(1,0,1)]),(1,[(2,0,2),(2,3,5)]),(9,[(2,1,3),(2,0,2)]),(0,[(2,0,2),(2,3,5)]),(9,[(2,1,3),(1,0,2)]),(0,[(2,0,2)]),(11,[(2,1,3)]),(11,[(2,1,3),(1,0,2)]),(9,[(1,0,2),(2,1,4)]),(4,[(0,1,4)]),(1,[(0,0,4)]),(1,[(2,0,4)]),(9,[(1,0,2),(1,4,5)]),(9,[(1,0,2),(3,4,5)]),(11,[(1,0,2),(3,1,5)]),(9,[(1,0,2),(0,1,4)]),(1,[(0,0,4),(2,3,5)]),(9,[(1,0,2),(3,1,4)]),(3,[(2,3,4),(1,0,1)]),(9,[(0,1,4),(2,0,2)]),(0,[(0,0,4),(2,3,5)]),(9,[(0,1,4),(1,0,2)]),(0,[(0,0,4)]),(7,[(0,1,4)]),(4,[(0,3,4),(0,1,4)]),(1,[(0,3,4),(0,0,4)]),(3,[(0,3,4),(1,0,1)]),(1,[(0,0,4),(0,3,4)]),(0,[(0,0,4),(0,3,4)]),(4,[(3,2,3)]),(11,[(1,0,2),(3,3,4)]),(9,[(0,3,4),(2,0,2)]),(4,[(3,2,3),(2,4,5)]),(9,[(1,0,2),(3,3,4)]),(11,[(3,3,4),(1,0,2)]),(3,[(0,2,4),(1,0,1)]),(9,[(1,0,2),(0,3,4)]),(3,[(1,0,1),(0,2,4)]),(4,[(0,2,4)]),(11,[(1,0,2),(3,3,5)]),(9,[(0,3,4),(1,0,2)]),(9,[(1,0,2),(2,3,4)]),(4,[(0,3,4),(0,2,4)]),(3,[(3,2,4),(1,0,1)]),(4,[(3,2,4)]),(11,[(1,0,2),(0,3,5)]),(9,[(1,0,2),(1,3,4)]),(9,[(3,3,4),(1,0,2)]),(9,[(3,3,4),(2,0,2)]),(4,[(0,3,4)]),(9,[(1,0,2),(1,1,4)]),(9,[(2,0,4),(1,2,5)]),(9,[(2,0,2),(3,4,5)]),(11,[(1,0,2),(3,4,5)]),(4,[(0,3,4),(2,0,5)]),(1,[(0,0,1)]),(7,[(2,0,2),(2,1,5)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(3,[(2,0,1),(0,3,5)]),(1,[(0,0,1),(2,3,5)]),(4,[(3,0,1),(2,3,5)]),(11,[(2,0,2),(2,1,5)]),(0,[(1,0,4)]),(0,[(3,2,3),(1,0,5)]),(3,[(2,0,1),(1,2,5)]),(4,[(0,1,2),(1,0,5)]),(9,[(2,0,2),(1,3,5)]),(9,[(2,0,2),(3,3,5)]),(7,[(2,0,2)]),(9,[(2,0,2),(2,1,3)]),(9,[(2,0,2),(3,1,3)]),(9,[(2,0,2),(0,1,3)]),(8,[(2,0,2)]),(10,[(2,0,2)]),(3,[(2,0,1),(3,2,3)]),(11,[(2,0,2)]),(11,[(2,0,2),(0,1,3)]),(4,[(0,3,4),(1,0,5)]),(11,[(2,0,2),(1,4,5)]),(9,[(2,0,2),(1,1,3)]),(3,[(0,2,3),(2,0,1)]),(11,[(2,1,3),(2,0,2)]),(0,[(2,0,4)]),(9,[(2,0,2),(1,4,5)]),(11,[(2,0,2),(1,1,5)]),(9,[(2,0,2),(2,1,4)]),(9,[(2,0,2),(0,1,4)]),(3,[(2,3,4),(2,0,1)]),(9,[(2,0,2),(3,1,4)]),(0,[(0,3,4),(0,0,4)]),(3,[(0,3,4),(2,0,1)]),(11,[(2,0,2),(3,3,4)]),(9,[(2,0,2),(3,3,4)]),(11,[(3,3,4),(2,0,2)]),(11,[(2,0,2),(1,3,5)]),(9,[(2,0,2),(0,3,4)]),(3,[(2,0,1),(0,2,4)]),(9,[(2,0,2),(2,3,4)]),(11,[(2,0,2),(2,3,5)]),(9,[(2,0,2),(1,3,4)]),(3,[(3,2,4),(2,0,1)]),(9,[(1,0,4),(3,2,5)]),(1,[(0,3,4),(2,1,5)]),(9,[(2,0,2),(1,1,4)]),(4,[(1,0,2)]),(9,[(1,0,3),(0,1,2)]),(9,[(1,0,3),(1,1,2)]),(7,[(2,1,2)]),(9,[(1,0,3),(2,1,2)]),(10,[(1,0,3)]),(11,[(1,0,3)]),(8,[(1,0,3),(0,1,5)]),(10,[(1,0,3),(0,1,4)]),(11,[(1,0,3),(0,1,5)]),(4,[(1,0,2),(0,1,5)]),(9,[(2,1,2),(1,0,3)]),(11,[(2,1,2),(1,0,3)]),(9,[(2,1,2),(2,0,3)]),(1,[(3,0,1)]),(1,[(3,0,4)]),(7,[(0,1,4),(1,2,5)]),(1,[(1,0,1),(0,4,5)]),(3,[(1,0,2),(3,1,2)]),(4,[(2,0,2),(0,1,5)]),(5,[(1,0,2),(0,1,5)]),(3,[(3,1,2),(1,0,2)]),(3,[(3,1,4),(1,0,2)]),(3,[(1,1,2),(1,0,5)]),(1,[(0,1,4),(1,0,5)]),(1,[(1,0,1),(0,3,5)]),(1,[(1,0,1),(3,4,5)]),(3,[(1,0,2),(3,1,5)]),(7,[(0,2,3)]),(11,[(3,2,3),(3,1,5)]),(11,[(3,2,3),(0,1,5)]),(1,[(0,1,4)]),(9,[(1,0,3),(2,1,4)]),(11,[(1,0,3),(3,1,5)]),(9,[(1,0,3),(1,4,5)]),(9,[(1,0,3),(3,4,5)]),(3,[(1,0,2),(3,4,5)]),(9,[(1,0,3),(0,1,4)]),(9,[(1,0,3),(3,1,4)]),(4,[(0,1,4),(1,0,2)]),(9,[(0,1,4),(2,0,3)]),(9,[(0,1,4),(1,0,3)]),(5,[(1,0,2)]),(9,[(3,2,3),(1,0,3)]),(11,[(3,2,3),(1,0,3)]),(9,[(1,0,3),(1,2,3)]),(4,[(2,0,2)]),(9,[(1,0,3),(3,2,3)]),(11,[(1,0,3),(3,2,3)]),(4,[(2,0,4),(1,2,5)]),(4,[(1,0,2),(2,1,5)]),(9,[(1,0,3),(3,2,5)]),(11,[(1,0,3),(3,2,5)]),(1,[(0,0,1),(2,4,5)]),(9,[(1,0,3),(1,2,4)]),(4,[(1,0,2),(3,4,5)]),(11,[(1,0,3),(0,2,5)]),(9,[(1,0,3),(3,2,4)]),(9,[(1,0,3),(0,2,4)]),(9,[(3,2,4),(2,0,3)]),(9,[(3,2,4),(1,0,3)]),(4,[(2,0,2),(2,1,5)]),(9,[(2,0,3),(2,1,5)]),(11,[(2,0,3),(2,1,5)]),(3,[(3,1,4),(2,0,2)]),(3,[(2,0,2),(1,1,5)]),(7,[(0,1,2)]),(9,[(2,0,3),(1,2,5)]),(11,[(2,0,3),(1,2,5)]),(9,[(2,0,3),(0,1,2)]),(9,[(2,0,3),(1,1,2)]),(9,[(2,0,3),(2,1,2)]),(10,[(2,0,3)]),(11,[(2,0,3)]),(11,[(2,0,3),(2,1,2)]),(3,[(2,0,2),(1,4,5)]),(11,[(2,0,3),(1,1,5)]),(9,[(2,0,3),(1,4,5)]),(9,[(2,0,3),(3,4,5)]),(9,[(2,0,3),(2,1,4)]),(0,[(0,0,4),(1,1,5)]),(0,[(1,0,1),(0,4,5)]),(9,[(2,0,3),(0,1,4)]),(9,[(2,0,3),(3,1,4)]),(4,[(2,0,2),(0,1,4)]),(9,[(2,0,3),(1,2,4)]),(9,[(2,0,3),(3,2,4)]),(9,[(2,0,3),(0,2,4)]),(3,[(2,0,2),(3,1,4)]),(9,[(3,2,3),(2,1,5)]),(9,[(0,1,3),(1,2,5)]),(9,[(2,1,2),(2,3,5)]),(9,[(2,1,2),(0,3,5)]),(8,[]),(10,[]),(1,[(0,0,2),(3,1,5)]),(11,[(2,1,2),(0,3,5)]),(9,[(2,1,2),(1,3,5)]),(1,[(2,0,1),(1,2,5)]),(4,[(3,1,3)]),(9,[(2,1,2),(3,1,3)]),(1,[(2,0,1),(2,2,5)]),(3,[(0,1,2)]),(4,[(3,1,2)]),(6,[]),(11,[(2,1,2),(2,3,5)]),(9,[(0,1,2),(0,3,5)]),(9,[(0,2,3),(2,1,5)]),(9,[(3,1,3),(1,2,5)]),(9,[(1,1,2),(2,3,5)]),(6,[(0,3,4)]),(11,[(2,1,2),(2,4,5)]),(9,[(2,1,2),(0,0,5)]),(9,[(2,1,2),(3,0,5)]),(4,[(3,1,3),(1,0,5)]),(4,[(3,1,3),(0,0,1)]),(9,[(2,1,2),(1,4,5)]),(9,[(2,1,2),(1,1,4)]),(5,[(3,3,4)]),(9,[(2,1,2),(2,4,5)]),(3,[(0,1,4)]),(5,[(1,2,4)]),(3,[(0,1,4),(1,2,5)]),(5,[(2,2,4)]),(3,[(0,1,4),(2,2,5)]),(9,[(2,2,3),(2,1,5)]),(9,[(0,1,3),(1,1,2)]),(9,[(0,1,3),(2,1,2)]),(1,[(2,0,1),(0,0,2)]),(9,[(2,1,2),(0,1,3)]),(11,[(2,1,2),(0,1,3)]),(4,[(1,1,3)]),(11,[(0,1,3),(2,4,5)]),(3,[(3,2,3),(2,1,5)]),(4,[(3,2,3),(1,1,5)]),(11,[(3,3,4)]),(11,[(3,3,4),(2,1,2)]),(3,[(0,2,4),(2,1,5)]),(7,[(0,3,4)]),(8,[(0,3,4)]),(9,[(3,3,4),(1,1,5)]),(11,[(2,1,2),(1,4,5)]),(9,[(2,1,2),(3,4,5)]),(4,[(0,3,4),(1,1,5)]),(11,[(1,0,4)]),(11,[(2,1,2),(1,0,4)]),(11,[(2,0,4),(2,1,5)]),(9,[(2,1,2),(1,0,4)]),(11,[(2,0,4)]),(11,[(2,0,4),(2,1,2)]),(9,[(0,2,4),(2,1,5)]),(9,[(2,1,2),(2,1,4)]),(7,[(1,0,1)]),(9,[(0,1,3),(2,0,5)]),(9,[(0,1,3),(1,0,5)]),(11,[(0,1,3),(1,0,5)]),(1,[(3,0,4),(2,2,5)]),(9,[(0,1,3),(1,0,3)]),(9,[(0,1,3),(2,0,3)]),(7,[(2,0,1)]),(1,[(0,0,2),(3,3,5)]),(11,[(0,1,3),(2,0,5)]),(0,[(3,0,4),(2,2,5)]),(9,[(0,1,3),(2,2,5)]),(3,[(3,2,3),(1,1,2)]),(9,[(0,1,3),(1,2,3)]),(4,[(0,1,2),(0,3,5)]),(4,[(0,1,2),(0,4,5)]),(1,[(0,0,2),(1,1,5)]),(4,[(0,1,2),(3,4,5)]),(7,[(3,1,3),(1,1,2)]),(3,[(1,1,2),(1,2,4)]),(9,[(1,2,3),(0,1,5)]),(9,[(2,1,2),(3,3,5)]),(9,[(1,1,2),(0,3,5)]),(3,[(1,1,2),(2,2,4)]),(3,[(1,1,2),(3,4,5)]),(7,[(1,1,2),(3,4,5)]),(1,[(0,0,2),(2,1,5)]),(3,[(3,2,3),(2,1,2)]),(3,[(2,1,2),(3,2,3)]),(4,[(3,2,4),(2,1,5)]),(9,[(0,1,3),(1,4,5)]),(9,[(0,1,3),(1,1,4)]),(9,[(0,1,3),(1,3,4)]),(7,[(3,1,3)]),(9,[(0,1,3),(2,4,5)]),(1,[(0,0,2),(1,1,2)]),(9,[(1,2,3),(2,1,3)]),(9,[(1,2,3),(0,1,3)]),(9,[(0,1,3),(3,2,3)]),(9,[(3,1,2),(2,3,5)]),(9,[(3,2,3),(0,1,3)]),(1,[(3,1,2),(0,0,2)]),(9,[(3,2,3),(2,1,3)]),(4,[(2,3,4)]),(8,[(3,2,4)]),(1,[(0,0,2),(0,3,4)]),(11,[(1,0,4),(0,1,5)]),(11,[(0,1,3),(1,0,4)]),(9,[(0,1,3),(1,0,4)]),(11,[(2,0,4),(0,1,3)]),(11,[(0,1,3),(1,4,5)]),(9,[(0,1,3),(3,4,5)]),(9,[(3,3,4),(2,1,5)]),(9,[(0,1,3),(2,1,4)]),(11,[(2,1,4),(0,1,3)]),(11,[(0,1,3),(1,3,4)]),(9,[(0,1,3),(2,3,4)]),(9,[(3,1,4),(2,3,5)]),(11,[(2,3,4),(0,1,3)]),(1,[(2,0,2),(1,1,5)]),(9,[(2,1,3),(1,2,5)]),(11,[(2,1,3),(1,2,5)]),(9,[(1,1,2),(1,3,5)]),(9,[(1,1,2),(3,3,5)]),(3,[(0,2,3)]),(4,[(2,1,2),(2,3,5)]),(11,[(2,1,3),(2,4,5)]),(0,[(2,0,2),(2,4,5)]),(1,[(2,0,2),(2,4,5)]),(9,[(2,1,3),(2,4,5)]),(4,[(2,1,2),(2,4,5)]),(4,[(1,1,2)]),(11,[(3,2,3),(1,0,5)]),(11,[(3,2,3),(2,0,5)]),(9,[(2,1,3),(1,2,3)]),(9,[(2,1,3),(3,2,3)]),(11,[(3,2,3),(2,4,5)]),(1,[(2,0,2),(3,1,2)]),(11,[(2,1,3),(3,2,3)]),(9,[(2,1,3),(1,4,5)]),(7,[(3,2,4),(0,3,4)]),(11,[(0,2,4)]),(7,[(3,2,4),(2,3,5)]),(1,[(2,0,2),(1,4,5)]),(11,[(2,1,3),(1,4,5)]),(9,[(1,1,3),(1,4,5)]),(9,[(1,1,4),(3,3,5)]),(1,[(2,0,2),(0,3,4)]),(7,[(0,3,4),(1,0,5)]),(11,[(2,1,3),(1,0,4)]),(9,[(2,1,3),(1,0,4)]),(11,[(2,0,4),(2,1,3)]),(9,[(2,1,3),(1,3,4)]),(9,[(2,1,3),(2,3,4)]),(3,[(1,1,4)]),(9,[(0,1,4),(1,2,5)]),(1,[(0,0,4),(1,1,5)]),(11,[(1,1,2)]),(9,[(1,2,4),(0,1,5)]),(9,[(2,1,2),(0,4,5)]),(9,[(1,1,2),(0,4,5)]),(9,[(1,1,2),(2,4,5)]),(3,[(1,1,4),(0,3,4)]),(4,[(0,1,4),(0,3,4)]),(3,[(0,3,4),(1,1,4)]),(4,[(0,1,4),(3,3,5)]),(9,[(2,3,4),(2,1,5)]),(9,[(0,1,3),(0,4,5)]),(9,[(0,1,4),(2,3,5)]),(9,[(3,1,3),(0,4,5)]),(9,[(3,1,3),(2,4,5)]),(3,[(2,2,4)]),(1,[(0,0,4),(2,2,5)]),(11,[(3,1,3)]),(4,[(0,1,4),(2,2,5)]),(3,[(2,2,4),(0,3,4)]),(3,[(2,3,4)]),(4,[(0,1,4),(2,3,5)]),(11,[(3,1,4)]),(3,[(3,1,2),(0,4,5)]),(9,[(1,2,3),(3,4,5)]),(8,[(0,1,4)]),(3,[(3,1,2),(3,4,5)]),(1,[(1,1,2),(0,0,5)]),(9,[(0,1,2),(1,3,5)]),(9,[(0,1,2),(3,3,5)]),(9,[(2,3,4),(1,2,5)]),(9,[(1,2,3),(3,2,4)]),(11,[(0,2,4),(1,2,3)]),(10,[(1,2,3)]),(9,[(1,2,3),(0,2,4)]),(9,[(3,2,4),(2,2,3)]),(1,[(3,1,4),(1,1,2)]),(9,[(3,2,4),(1,2,3)]),(3,[(3,1,4),(1,1,2)]),(7,[(0,3,4),(3,2,4)]),(4,[(0,2,3)]),(11,[(1,2,3),(0,4,5)]),(9,[(1,2,3),(0,4,5)]),(1,[(1,1,2),(0,3,4)]),(8,[(1,2,3)]),(11,[(1,2,3),(1,0,4)]),(1,[(1,1,2),(3,4,5)]),(9,[(1,2,3),(1,0,4)]),(11,[(2,0,4),(1,2,3)]),(9,[(1,2,3),(1,3,4)]),(9,[(1,2,3),(2,3,4)]),(4,[(0,3,4),(2,2,5)]),(9,[(2,2,4),(1,3,5)]),(9,[(2,2,3),(3,4,5)]),(11,[(1,2,3),(3,4,5)]),(9,[(3,2,3),(2,0,5)]),(9,[(3,2,3),(1,0,5)]),(7,[(3,0,2)]),(1,[(0,1,2)]),(1,[(0,1,4),(2,2,5)]),(9,[(3,2,3),(2,0,3)]),(7,[(0,0,2)]),(0,[(0,1,2)]),(0,[(0,1,4),(2,2,5)]),(9,[(3,2,3),(1,1,5)]),(1,[(3,1,2),(2,0,5)]),(11,[(3,2,3),(2,1,5)]),(9,[(0,1,2),(2,3,5)]),(7,[(0,2,3),(0,4,5)]),(9,[(3,2,3),(1,4,5)]),(9,[(3,2,3),(1,3,4)]),(7,[(0,2,3),(2,4,5)]),(7,[(0,2,4)]),(9,[(3,2,3),(2,4,5)]),(11,[(3,2,3),(1,4,5)]),(9,[(3,2,3),(3,4,5)]),(4,[(0,3,4),(1,2,5)]),(1,[(3,1,2),(0,3,4)]),(11,[(3,2,3),(1,0,4)]),(9,[(3,2,3),(1,0,4)]),(11,[(2,0,4),(3,2,3)]),(9,[(3,2,3),(2,3,4)]),(9,[(0,2,4),(2,3,5)]),(4,[(2,1,4)]),(9,[(3,2,4),(2,1,5)]),(1,[(3,1,4),(2,0,5)]),(11,[(0,1,2)]),(9,[(2,1,4),(1,2,5)]),(9,[(0,1,2),(0,4,5)]),(9,[(0,1,2),(2,4,5)]),(4,[(2,1,4),(0,3,4)]),(8,[(3,2,4),(2,1,5)]),(4,[(2,2,4)]),(9,[(3,2,4),(2,3,5)]),(1,[(3,1,4),(2,2,5)]),(11,[(0,2,3)]),(3,[(3,1,4),(2,2,5)]),(9,[(3,2,3),(0,4,5)]),(9,[(0,2,3),(0,4,5)]),(9,[(0,2,3),(2,4,5)]),(4,[(2,2,4),(0,3,4)]),(4,[(0,3,4),(2,2,4)]),(9,[(2,1,4),(2,3,5)]),(9,[(0,3,4),(2,1,5)]),(9,[(2,1,3),(0,4,5)]),(1,[(0,2,4),(2,0,5)]),(7,[(2,1,4)]),(4,[(0,2,4),(2,1,5)]),(8,[(0,3,4),(2,1,5)]),(1,[(0,2,4),(1,1,5)]),(7,[(1,2,4)]),(9,[(0,3,4),(1,2,5)]),(9,[(1,2,4),(0,3,5)]),(9,[(1,2,3),(2,4,5)]),(4,[(0,2,4),(0,3,4)]),(4,[(0,2,4),(0,3,5)]),(4,[(0,2,4),(3,3,5)]),(4,[(0,2,4),(2,3,5)]),(7,[(2,3,4)]),(9,[(2,1,4),(1,3,5)]),(9,[(2,1,3),(3,4,5)]),(11,[(0,1,3),(0,0,5)]),(10,[(1,1,2)]),(0,[(3,2,4),(1,1,5)]),(1,[(3,2,4),(1,1,5)]),(9,[(3,3,4),(1,2,5)]),(3,[(3,2,4),(1,1,5)]),(9,[(1,2,3),(1,4,5)]),(9,[(1,2,4),(3,3,5)]),(9,[(1,0,4),(0,1,4)]),(1,[(3,0,2),(1,4,5)]),(9,[(1,0,4),(1,1,5)]),(9,[(1,0,4),(2,1,5)]),(9,[(1,0,4),(1,1,4)]),(9,[(1,0,4),(2,1,4)]),(1,[(0,3,4),(2,0,5)]),(11,[(2,1,4),(1,0,4)]),(1,[(0,0,1),(1,4,5)]),(1,[(0,3,4),(1,1,5)]),(9,[(1,0,4),(3,2,4)]),(11,[(1,0,4),(1,2,4)]),(1,[(0,1,2),(1,4,5)]),(9,[(1,0,4),(1,2,5)]),(9,[(1,0,4),(2,2,5)]),(9,[(1,0,4),(1,2,4)]),(9,[(1,0,4),(2,2,4)]),(11,[(1,0,4),(3,2,5)]),(11,[(1,0,4),(1,3,4)]),(9,[(1,0,4),(3,3,4)]),(9,[(1,0,4),(1,3,5)]),(9,[(1,0,4),(2,3,5)]),(9,[(1,0,4),(1,3,4)]),(9,[(1,0,4),(2,3,4)]),(9,[(1,0,4),(0,3,4)]),(1,[(0,3,4),(2,2,5)]),(11,[(2,3,4),(1,0,4)]),(1,[(0,3,4),(0,0,5)]),(11,[(2,0,4),(1,2,5)]),(1,[(0,3,4),(3,1,5)]),(9,[(2,1,4),(0,0,5)]),(9,[(2,1,4),(3,0,5)]),(4,[(0,3,4),(2,1,5)]),(9,[(1,1,2),(3,4,5)]),(9,[(3,1,3),(1,4,5)]),(11,[(2,1,4)]),(11,[(1,2,4)]),(9,[(0,1,2),(1,4,5)]),(11,[(1,2,4),(0,1,5)]),(9,[(0,2,3),(1,4,5)]),(0,[(0,3,4),(1,2,5)]),(11,[(1,3,4)]),(11,[(1,3,4),(0,1,5)]),(11,[(2,3,4),(2,1,5)]),(9,[(2,3,4),(2,2,5)]),(7,[(3,2,3),(0,4,5)]),(11,[(2,3,4),(1,2,5)]),(0,[(0,3,4),(2,2,5)]),(11,[(2,3,4)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[[]],[3,4,6,8,19,20,21,22,24,27,28,36,42,51,56,57],[0,1,2,10,14,16,17,18,30,33,34,52,55,59,60,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,16,64,0x100,0x80000,0x100000,0x200000,0x400000,0x1000000,0x8000000,0x10000000,0x1000000000,0x40000000000,0x8000000000000,0x100000000000000,0x200000000000000]
def n71_QM : List Nat := [1,2,4,0x400,0x4000,0x10000,0x20000,0x40000,0x40000000,0x200000000,0x400000000,0x10000000000000,0x80000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 910 910 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d2_0 : List (List Nat) := [[w99,w183,w336],[w161,w183,w235],[w183,w235,w336],[w6,w273,w336]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l2_0 : LevelN true n71_T 2 n71_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n71_cfg (LevelN_nil true n71_T 1) rfl rfl (by decide +kernel)
def n71_d2 : List (List Nat) := n71_d2_0
theorem n71_l2 : LevelN true n71_T 2 n71_d2 := n71_l2_0
def n71_x2 := toC16 n71_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len2 : 4 = n71_d2.length := by decide +kernel
def n71_d3_0 : List (List Nat) := [[w6,w183,w274,w336],[w6,w98,w183,w336],[w6,w161,w183,w234],[w89,w183,w317,w336],[w8,w183,w234,w336],[w0,w183,w234,w336],[w183,w224,w234,w336],[w144,w231,w234,w294],[w6,w183,w234,w336],[w183,w240,w336,w364],[w183,w235,w320,w336],[w7,w183,w234,w336]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l3_0 : LevelN true n71_T 3 n71_d3_0 :=
  levelStep_fast (nl := 4) (nx := n71_x2) (hintWords 1024 6 [0xe4390e4390e3f8e,0x390]) n71_cfg n71_l2 n71_len2 rfl (by decide +kernel)
def n71_d3_1 : List (List Nat) := [[w183,w236,w336,w364],[w183,w235,w294,w336],[w183,w235,w336,w364],[w6,w183,w235,w336],[w183,w234,w235,w336],[w183,w235,w336],[w6,w183,w233,w336],[w6,w196,w234,w336],[w6,w274,w337,w353],[w2,w274,w337,w360],[w183,w204,w235,w320],[w46,w203,w235,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l3_1 : LevelN true n71_T 3 n71_d3_1 :=
  levelStep_fast (nl := 4) (nx := n71_x2) (hintWords 1024 6 [0x390e4790]) n71_cfg n71_l2 n71_len2 rfl (by decide +kernel)
def n71_d3 : List (List Nat) := (n71_d3_0 ++ n71_d3_1)
theorem n71_l3 : LevelN true n71_T 3 n71_d3 := (LevelN_append n71_l3_0 n71_l3_1)
def n71_x3 := toC16 n71_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len3 : 24 = n71_d3.length := by decide +kernel
def n71_d4_0 : List (List Nat) := [[w183,w234,w263,w294,w345],[w6,w183,w234,w263,w320],[w234,w263,w294,w347,w364],[w188,w234,w263,w294,w364],[w183,w234,w262,w294,w364],[w54,w234,w263,w294,w364],[w47,w234,w263,w294,w320],[w4,w113,w144,w234,w294],[w183,w234,w280,w294,w364],[w113,w144,w272,w274,w294],[w4,w113,w144,w274,w294],[w113,w144,w274,w364,w372]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 2 64 []) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_1 : List (List Nat) := [[w4,w98,w144,w294,w323],[w183,w274,w294,w336,w364],[w144,w188,w274,w294,w364],[w98,w183,w294,w336,w364],[w98,w144,w294,w347,w364],[w98,w144,w188,w294,w364],[w161,w183,w234,w294,w364],[w144,w183,w234,w317,w345],[w144,w215,w317,w323,w364],[w144,w183,w227,w317,w364],[w89,w144,w183,w317,w320],[w183,w234,w317,w336,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_1 : LevelN true n71_T 4 n71_d4_1 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0xe444ee438fe3853,0xe4b91]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_2 : List (List Nat) := [[w144,w234,w317,w347,w364],[w144,w188,w234,w317,w364],[w144,w183,w234,w312,w364],[w144,w183,w234,w331,w364],[w80,w183,w234,w336,w364],[w80,w144,w234,w347,w364],[w80,w144,w188,w234,w364],[w89,w183,w234,w294,w336],[w89,w144,w234,w294,w347],[w183,w234,w336,w360,w364],[w39,w183,w234,w336,w364],[w6,w183,w234,w320,w336]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_2 : LevelN true n71_T 4 n71_d4_2 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0xe5f96e5791e5393,0xe6396]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_3 : List (List Nat) := [[w183,w234,w294,w336,w371],[w183,w234,w336,w363,w364],[w18,w183,w234,w336,w364],[w183,w234,w293,w294,w336],[w183,w234,w336,w364,w372],[w6,w183,w234,w294,w336],[w6,w183,w234,w336,w364],[w6,w183,w234,w336],[w63,w234,w294,w347,w364],[w144,w234,w294,w347,w371],[w144,w234,w294,w345,w347],[w144,w183,w240,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_3 : LevelN true n71_T 4 n71_d4_3 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0xe6f96e5b9ae6793,0xe8393e7f9ee779c,0x397e3f8e]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_4 : List (List Nat) := [[w146,w196,w234,w323,w364],[w6,w144,w196,w234,w320],[w196,w234,w294,w336,w364],[w144,w234,w294,w352,w364],[w144,w198,w234,w294,w364],[w89,w209,w294,w317,w336],[w6,w209,w234,w317,w336],[w2,w40,w144,w234,w294],[w2,w144,w234,w294,w331],[w6,w80,w209,w234,w336],[w127,w144,w234,w294,w364],[w209,w224,w234,w294,w336]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_4 : LevelN true n71_T 4 n71_d4_4 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0xe53a1e4489e87a1,0x89]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_5 : List (List Nat) := [[w89,w102,w234,w294,w336],[w49,w89,w209,w294,w336],[w48,w144,w234,w294,w364],[w47,w148,w234,w294,w364],[w29,w47,w144,w234,w294],[w209,w234,w294,w315,w336],[w102,w234,w293,w294,w336],[w209,w234,w293,w336,w363],[w18,w209,w234,w293,w336],[w144,w186,w234,w294,w364],[w206,w234,w294,w336,w364],[w209,w240,w294,w336,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_5 : LevelN true n71_T 4 n71_d4_5 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0x397]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_6 : List (List Nat) := [[w209,w228,w294,w336,w364],[w209,w234,w294,w357,w364],[w92,w209,w234,w294,w364],[w189,w234,w294,w336,w364],[w72,w234,w294,w336,w364],[w209,w234,w313,w336,w364],[w81,w209,w234,w336,w364],[w17,w86,w209,w294,w364],[w209,w236,w294,w336,w364],[w209,w230,w294,w336,w364],[w185,w234,w294,w336,w364],[w144,w234,w290,w360,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_6 : LevelN true n71_T 4 n71_d4_6 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0x39a]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_7 : List (List Nat) := [[w2,w144,w240,w294,w320],[w3,w209,w257,w294,w295],[w50,w209,w234,w294,w320],[w31,w209,w234,w293,w294],[w31,w208,w209,w234,w294],[w2,w31,w209,w234,w294],[w6,w31,w209,w234,w294],[w160,w234,w251,w294,w364],[w71,w234,w258,w294,w364],[w177,w183,w234,w323,w364],[w6,w176,w183,w234,w320],[w183,w234,w294,w343,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_7 : LevelN true n71_T 4 n71_d4_7 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 2 64 []) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_8 : List (List Nat) := [[w176,w234,w294,w347,w364],[w176,w188,w234,w294,w364],[w54,w176,w234,w294,w364],[w209,w234,w294,w308,w320],[w102,w234,w294,w343,w364],[w184,w234,w265,w294,w364],[w103,w209,w234,w294,w325],[w209,w234,w293,w325,w362],[w32,w209,w234,w293,w325],[w202,w234,w294,w353,w364],[w209,w234,w294,w333,w364],[w209,w212,w234,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_8 : LevelN true n71_T 4 n71_d4_8 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 2 64 []) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_9 : List (List Nat) := [[w202,w234,w294,w354,w364],[w2,w107,w234,w294,w325],[w207,w234,w294,w325,w364],[w108,w234,w294,w325,w364],[w80,w194,w234,w341,w364],[w80,w124,w194,w234,w364],[w80,w126,w194,w234,w323],[w191,w226,w283,w294,w364],[w5,w191,w234,w294,w323],[w5,w109,w234,w294,w323],[w5,w194,w234,w279,w294],[w38,w194,w234,w281,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_9 : LevelN true n71_T 4 n71_d4_9 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 2 64 []) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_10 : List (List Nat) := [[w5,w38,w194,w234,w294],[w130,w194,w234,w323,w364],[w80,w194,w234,w339,w364],[w80,w128,w194,w234,w364],[w80,w194,w234,w323,w367],[w80,w129,w194,w234,w323],[w80,w194,w234,w323,w330],[w10,w80,w194,w234,w323],[w80,w194,w234,w321,w364],[w42,w80,w194,w234,w364],[w80,w194,w234,w323,w350],[w11,w80,w194,w234,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_10 : LevelN true n71_T 4 n71_d4_10 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 2 64 []) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_11 : List (List Nat) := [[w80,w194,w234,w322,w364],[w43,w80,w194,w234,w364],[w80,w194,w234,w320,w373],[w83,w194,w234,w323,w364],[w80,w195,w234,w323,w364],[w80,w192,w234,w323,w364],[w77,w175,w234,w294,w364],[w147,w234,w294,w328,w364],[w140,w209,w234,w294,w327],[w158,w209,w274,w294,w346],[w209,w274,w287,w294,w320],[w209,w272,w274,w294,w337]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_11 : LevelN true n71_T 4 n71_d4_11 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 2 64 []) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_12 : List (List Nat) := [[w37,w158,w209,w272,w294],[w158,w209,w270,w272,w294],[w209,w268,w274,w287,w294],[w44,w158,w268,w274,w294],[w60,w158,w209,w268,w274],[w209,w272,w274,w286,w294],[w209,w274,w305,w320,w366],[w158,w209,w274,w335,w364],[w274,w294,w337,w353,w364],[w2,w274,w294,w320,w337],[w209,w274,w337,w360,w364],[w6,w209,w274,w320,w337]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_12 : LevelN true n71_T 4 n71_d4_12 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0xe8ba3e8fa2]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_13 : List (List Nat) := [[w6,w21,w209,w274,w320],[w27,w158,w274,w360,w364],[w6,w27,w158,w274,w320],[w2,w158,w274,w320,w360],[w2,w39,w158,w274,w320],[w2,w158,w183,w234,w331],[w204,w234,w294,w347,w364],[w209,w238,w294,w337,w364],[w183,w204,w234,w360,w364],[w6,w183,w204,w234,w320],[w2,w183,w234,w337,w360],[w2,w158,w183,w240,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_13 : LevelN true n71_T 4 n71_d4_13 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0xe8f96e93a3]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_14 : List (List Nat) := [[w156,w158,w209,w234,w324],[w6,w46,w203,w234,w320],[w40,w145,w158,w234,w294],[w209,w210,w234,w294,w364],[w2,w29,w204,w234,w294],[w209,w232,w234,w294,w364],[w8,w209,w240,w294,w337],[w141,w209,w240,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_14 : LevelN true n71_T 4 n71_d4_14 :=
  levelStep_fast (nl := 24) (nx := n71_x3) (hintWords 1024 6 [0x3a5]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4 : List (List Nat) := (((n71_d4_0 ++ (n71_d4_1 ++ n71_d4_2)) ++ ((n71_d4_3 ++ n71_d4_4) ++ (n71_d4_5 ++ n71_d4_6))) ++ (((n71_d4_7 ++ n71_d4_8) ++ (n71_d4_9 ++ n71_d4_10)) ++ ((n71_d4_11 ++ n71_d4_12) ++ (n71_d4_13 ++ n71_d4_14))))
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := (LevelN_append (LevelN_append (LevelN_append n71_l4_0 (LevelN_append n71_l4_1 n71_l4_2)) (LevelN_append (LevelN_append n71_l4_3 n71_l4_4) (LevelN_append n71_l4_5 n71_l4_6))) (LevelN_append (LevelN_append (LevelN_append n71_l4_7 n71_l4_8) (LevelN_append n71_l4_9 n71_l4_10)) (LevelN_append (LevelN_append n71_l4_11 n71_l4_12) (LevelN_append n71_l4_13 n71_l4_14))))
def n71_x4 := toC16 n71_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len4 : 176 = n71_d4.length := by decide +kernel
def n71_d5_0 : List (List Nat) := [[w183,w234,w263,w294,w348,w364],[w113,w183,w234,w263,w294,w364],[w183,w234,w263,w323,w364,w372],[w6,w183,w234,w263,w323,w364],[w183,w234,w263,w294,w320,w364],[w41,w183,w234,w263,w294,w364],[w209,w234,w263,w294,w295,w364],[w2,w53,w234,w263,w294,w364],[w47,w234,w263,w294,w323,w364],[w51,w209,w234,w294,w323,w364],[w55,w209,w234,w263,w294,w364],[w209,w234,w263,w293,w294,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_0 : LevelN true n71_T 5 n71_d5_0 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xe3c2c0b82ce3829,0xa791e3c2f0ab90,0xe794e53930cb92,0xc039]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_1 : List (List Nat) := [[w184,w234,w263,w294,w323,w364],[w209,w234,w259,w294,w323,w364],[w27,w234,w263,w294,w320,w364],[w33,w209,w234,w294,w320,w364],[w113,w144,w234,w274,w294,w364],[w144,w183,w234,w269,w294,w364],[w144,w183,w234,w272,w294,w323],[w113,w144,w274,w294,w323,w364],[w113,w144,w274,w294,w364],[w144,w274,w294,w323,w364,w369],[w144,w183,w269,w274,w294,w364],[w36,w144,w183,w274,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_1 : LevelN true n71_T 5 n71_d5_1 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xe5445110420f03b,0x1304b12849e5849,0x10842144511344c,0x11f99e639711c51,0x421284210847]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_2 : List (List Nat) := [[w144,w183,w272,w274,w294,w323],[w4,w144,w183,w274,w294,w323],[w144,w183,w274,w323,w364,w372],[w144,w183,w274,w294,w320,w364],[w41,w144,w183,w274,w294,w364],[w98,w144,w294,w323,w364,w369],[w98,w144,w183,w323,w364,w372],[w98,w144,w183,w294,w320,w364],[w41,w98,w144,w183,w294,w364],[w112,w144,w183,w234,w294,w364],[w144,w183,w187,w234,w294,w364],[w113,w144,w234,w294,w364,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_2 : LevelN true n71_T 5 n71_d5_2 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xe6f99e639a13797,0xe7458e705414854,0xe839f150571539e,0x110441705c16c5b]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_3 : List (List Nat) := [[w113,w144,w183,w234,w317,w364],[w113,w144,w183,w234,w364,w372],[w144,w183,w234,w317,w348,w364],[w85,w144,w183,w317,w323,w364],[w89,w144,w183,w317,w323,w364],[w144,w183,w234,w317,w320,w364],[w41,w144,w183,w234,w317,w364],[w151,w183,w234,w323,w364],[w80,w144,w183,w234,w320,w364],[w41,w80,w144,w183,w234,w364],[w152,w183,w234,w294,w323,w364],[w144,w215,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_3 : LevelN true n71_T 5 n71_d5_3 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x1b06be8442e6442,0xe9067e8c6ee886d,0x13ba410869e9ba5,0x120701bfa810ba7,0xea44711c2e0b86a,0xb7ac1d3abea84e,0x3a2]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_4 : List (List Nat) := [[w144,w183,w227,w234,w294,w364],[w89,w144,w183,w234,w294,w320],[w183,w234,w294,w320,w336,w364],[w183,w234,w294,w336,w364],[w144,w183,w234,w294,w347,w364],[w144,w234,w294,w320,w347,w364],[w144,w234,w294,w347,w364],[w24,w144,w234,w294,w320,w364],[w144,w183,w234,w320,w360,w364],[w39,w144,w183,w234,w320,w364],[w6,w144,w196,w234,w323,w364],[w144,w196,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_4 : LevelN true n71_T 5 n71_d5_4 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xebbad11054153a3,0xe779bec7b0ebfa4,0xeaba514c531e879,0xedbb5ed3b3eb7b2,0x16c54e7bb9ee3b7,0x1f7bae407c11054,0x153aeeefabe987e,0xebc7c16c54ef054,0xefbb01f05bef47c,0xefc6417bc1f03bf]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_5 : List (List Nat) := [[w41,w144,w196,w234,w294,w364],[w152,w209,w294,w317,w323,w364],[w144,w209,w227,w294,w317,w364],[w89,w144,w209,w294,w317,w320],[w209,w234,w294,w319,w364],[w209,w234,w294,w317,w336,w364],[w40,w144,w209,w234,w294,w364],[w144,w209,w234,w294,w331,w364],[w80,w209,w234,w294,w336,w364],[w144,w164,w234,w294,w361,w364],[w144,w164,w234,w294,w320],[w209,w234,w260,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_5 : LevelN true n71_T 5 n71_d5_5 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x23ba4f0c5ee8fc2,0xf13c31e7c0e948e,0xf1ba9f143f2248f,0xf23c7ea88923c00,0xe43914cb22c88f,0x2cc541508f14c53,0x210b02c0b42bcae,71]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_6 : List (List Nat) := [[w144,w209,w224,w234,w294,w320],[w89,w209,w234,w294,w336],[w209,w234,w294,w304,w320],[w28,w47,w144,w234,w294,w364],[w47,w144,w234,w294,w320],[w144,w209,w234,w294,w315,w320],[w209,w234,w293,w294,w336],[w20,w149,w209,w234,w294,w364],[w28,w144,w184,w234,w294,w364],[w209,w234,w294,w336,w355,w364],[w29,w209,w234,w294,w336,w364],[w209,w234,w294,w336,w360,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_6 : LevelN true n71_T 5 n71_d5_6 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x14c8f17854153c9,0xf2badf248f30c89,0x2c8b215054f2fc3,0xf37cc29ca60e439,0x358d51f0b22c88f,0x14c53e50d72bcae,0x23fce23c8f14c53,0x14c8ff3c390e48f,0x3788923fcff43b5,0x23c8ff4c64f4bd1,0xebc39298c30f4c3,0xde2988f1e7d4]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_7 : List (List Nat) := [[w39,w209,w234,w294,w336,w364],[w209,w223,w234,w294,w336,w364],[w49,w209,w234,w294,w336,w364],[w209,w229,w234,w294,w336,w364],[w209,w234,w294,w336,w358,w364],[w17,w209,w234,w294,w336,w364],[w86,w209,w234,w294,w336,w364],[w209,w234,w291,w294,w336,w364],[w209,w234,w294,w336,w363,w364],[w18,w209,w234,w294,w336,w364],[w57,w209,w234,w294,w336,w364],[w144,w234,w290,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_7 : LevelN true n71_T 5 n71_d5_7 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xf5c8fec0def5bd5,0x227d91e48f227d8,0xf73dbf6879f2c8f,0xf77dd298c323c3d,0x378a6f44791f7b3,0xf8079f4bb4f7fde,0x3e11ec7b23c3d]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_8 : List (List Nat) := [[w27,w29,w144,w234,w294,w364],[w27,w144,w234,w294,w360,w364],[w144,w206,w234,w294,w320,w364],[w144,w209,w240,w294,w320,w364],[w209,w234,w257,w294,w295,w364],[w50,w209,w234,w294,w323,w364],[w55,w209,w234,w257,w294,w364],[w209,w234,w257,w293,w294,w320],[w184,w234,w257,w294,w323,w364],[w209,w234,w254,w294,w323,w364],[w31,w209,w234,w294,w320,w364],[w31,w209,w234,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_8 : LevelN true n71_T 5 n71_d5_8 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xf50f01efe13c0ef,0x3f3e2ef7d51f05b,0x3efe5f9102f93e3,0xfa3e50e439f9fe6]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_9 : List (List Nat) := [[w132,w234,w251,w294,w298,w364],[w71,w160,w234,w294,w323,w364],[w71,w76,w132,w234,w294,w364],[w71,w132,w234,w250,w294,w364],[w71,w74,w132,w234,w294,w364],[w71,w132,w234,w318,w323,w364],[w69,w71,w132,w234,w323,w364],[w71,w77,w132,w234,w294,w364],[w71,w132,w234,w294,w295,w364],[w71,w234,w294,w303,w323,w364],[w55,w71,w132,w234,w294,w364],[w71,w132,w234,w293,w294,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_9 : LevelN true n71_T 5 n71_d5_9 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x4251542beafa7e9]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_10 : List (List Nat) := [[w79,w132,w234,w294,w323,w364],[w71,w133,w234,w294,w323,w364],[w71,w132,w234,w294,w328,w364],[w71,w234,w294,w320,w334,w364],[w136,w209,w294,w317,w323,w364],[w132,w209,w227,w294,w317,w364],[w89,w132,w209,w294,w317,w320],[w40,w132,w209,w234,w294,w364],[w132,w209,w234,w294,w331,w364],[w209,w234,w255,w294,w323,w364],[w132,w209,w224,w234,w294,w320],[w132,w209,w234,w294,w315,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_10 : LevelN true n71_T 5 n71_d5_10 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 512 7 [0x470a6011cc721317,0xb2]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_11 : List (List Nat) := [[w16,w133,w209,w234,w294,w364],[w209,w234,w294,w334,w355,w364],[w132,w200,w234,w294,w320,w364],[w132,w209,w240,w294,w320,w364],[w209,w234,w294,w309,w344,w364],[w176,w180,w209,w234,w294,w364],[w116,w176,w209,w234,w294,w364],[w176,w178,w209,w234,w294,w364],[w118,w176,w209,w234,w294,w320],[w176,w183,w234,w323,w364,w372],[w6,w176,w183,w234,w323,w364],[w176,w183,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_11 : LevelN true n71_T 5 n71_d5_11 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x56c7d1f55d56451,0xfb3eb0b8b208c53,0x3ec56d62fbbed]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_12 : List (List Nat) := [[w41,w176,w183,w234,w294,w364],[w176,w181,w209,w234,w294,w364],[w176,w209,w234,w294,w295,w364],[w2,w53,w176,w234,w294,w364],[w209,w234,w294,w308,w323,w364],[w55,w176,w209,w234,w294,w364],[w176,w209,w234,w293,w294,w320],[w182,w209,w234,w294,w323,w364],[w176,w209,w234,w294,w343,w364],[w209,w234,w294,w320,w343,w364],[w209,w234,w294,w343,w364],[w23,w209,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_12 : LevelN true n71_T 5 n71_d5_12 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xfc7f1fc022577ef,0x5956514c7d08c53,0x7d14c53fcbed]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_13 : List (List Nat) := [[w27,w176,w234,w294,w320,w364],[w209,w234,w266,w294,w347,w364],[w209,w234,w266,w294,w324,w364],[w179,w209,w234,w294,w323,w364],[w103,w209,w234,w266,w294,w320],[w47,w209,w234,w266,w294,w320],[w184,w234,w266,w294,w349,w364],[w209,w234,w264,w294,w359,w364],[w27,w34,w209,w234,w294,w364],[w201,w209,w234,w294,w320,w364],[w122,w209,w234,w294,w307,w364],[w170,w172,w209,w234,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_13 : LevelN true n71_T 5 n71_d5_13 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x14cb200bee5987d,0x14d735cff3]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_14 : List (List Nat) := [[w121,w170,w209,w234,w294,w364],[w170,w171,w209,w234,w294,w364],[w122,w209,w234,w294,w364,w368],[w170,w173,w209,w234,w294,w364],[w170,w209,w234,w294,w295,w364],[w209,w234,w294,w306,w323,w364],[w55,w170,w209,w234,w294,w364],[w170,w209,w234,w293,w294,w320],[w174,w209,w234,w294,w323,w364],[w170,w209,w234,w294,w342,w364],[w209,w234,w294,w320,w342,w364],[w22,w209,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_14 : LevelN true n71_T 5 n71_d5_14 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 512 7 [0x3e476f929eedf2f9]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_15 : List (List Nat) := [[w183,w209,w234,w294,w325,w364],[w65,w209,w234,w294,w347,w364],[w209,w234,w294,w302,w364],[w65,w209,w234,w294,w324,w364],[w46,w209,w234,w294,w325,w364],[w120,w209,w234,w294,w323,w364],[w65,w103,w209,w234,w294,w320],[w208,w209,w234,w294,w325],[w209,w234,w294,w296,w320],[w209,w234,w293,w294,w325],[w12,w66,w209,w234,w294,w364],[w209,w234,w294,w325,w353,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_15 : LevelN true n71_T 5 n71_d5_15 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0xfba729c572439,0xf1cafd0d1715ca,0x14c53fd1c50e439,0x14dc56bdcf2c8b2,0xfdbf5379ca0e439,0x3c73c3d717f7]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_16 : List (List Nat) := [[w27,w209,w234,w294,w325,w364],[w202,w209,w234,w294,w320,w364],[w209,w234,w294,w325,w360,w364],[w39,w209,w234,w294,w325,w364],[w209,w234,w294,w310,w325,w364],[w102,w209,w234,w294,w325,w364],[w202,w209,w234,w294,w325,w364],[w209,w234,w294,w325,w354,w364],[w22,w209,w234,w294,w325,w364],[w107,w209,w234,w294,w325,w364],[w209,w234,w289,w294,w325,w364],[w209,w234,w294,w325,w362,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_16 : LevelN true n71_T 5 n71_d5_16 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x71453fdc3d7143c,0x714de72439379cf,0x715cafe7f8729c5,0xf43c73ffa14ffa,0x73ff5ff7fcfedc5,0xde]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_17 : List (List Nat) := [[w32,w209,w234,w294,w325,w364],[w56,w209,w234,w294,w325,w364],[w194,w209,w234,w279,w294,w364],[w194,w209,w234,w281,w294,w323],[w194,w234,w284,w294,w323,w364],[w80,w194,w208,w234,w323,w364],[w80,w169,w194,w234,w323,w364],[w80,w194,w199,w234,w323,w364],[w26,w80,w194,w234,w323,w364],[w2,w80,w194,w234,w323,w364],[w209,w218,w234,w294,w323,w364],[w191,w234,w283,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_17 : LevelN true n71_T 5 n71_d5_17 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x1c507afd8e49e2,0x3ff7fc1c8fa9f4,0x40208100442400]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_18 : List (List Nat) := [[w109,w234,w283,w294,w323,w364],[w234,w283,w294,w323,w364,w370],[w1,w234,w283,w294,w323,w364],[w85,w194,w283,w294,w323,w364],[w194,w234,w279,w283,w294,w364],[w194,w234,w279,w294,w364],[w38,w194,w234,w283,w294,w364],[w194,w234,w281,w283,w294,w323],[w194,w234,w281,w294,w323],[w5,w194,w234,w283,w294,w323],[w70,w109,w234,w294,w323,w364],[w70,w234,w294,w323,w364,w370]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_18 : LevelN true n71_T 5 n71_d5_18 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x1fc3d87ba01840,0x1ec080100f61ec,0x1f80927b0f6404,0x1ec3fd01a029fd,0x1f80987b0f6405,0x101a021f5]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_19 : List (List Nat) := [[w194,w234,w282,w294,w323,w364],[w80,w193,w194,w234,w323,w364],[w194,w234,w253,w294,w323,w364],[w80,w110,w194,w234,w323,w364],[w80,w194,w217,w234,w323,w364],[w80,w162,w194,w234,w323,w364],[w80,w194,w234,w323,w332,w364],[w80,w194,w234,w245,w323,w364],[w80,w194,w234,w323,w364,w365],[w80,w194,w234,w246,w323,w364],[w80,w191,w194,w234,w323,w364],[w80,w194,w234,w323,w351,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_19 : LevelN true n71_T 5 n71_d5_19 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x4073ec0b4fa9f4,0x40a813020fb1f6,0x40e4010360640b,0x41182080900c0f]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_20 : List (List Nat) := [[w25,w80,w194,w234,w323,w364],[w80,w109,w194,w234,w323,w364],[w80,w194,w234,w323,w364,w370],[w1,w80,w194,w234,w323,w364],[w80,w194,w234,w320,w323,w364],[w80,w194,w234,w323,w364,w373],[w9,w80,w194,w234,w323,w364],[w41,w80,w194,w234,w323,w364],[w194,w218,w234,w294,w323,w364],[w80,w104,w209,w234,w323,w364],[w209,w220,w234,w294,w323,w364],[w80,w124,w209,w234,w305,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_20 : LevelN true n71_T 5 n71_d5_20 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x41582905209c12,0x7ff05e0b1f8]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_21 : List (List Nat) := [[w80,w126,w209,w234,w305,w323],[w68,w80,w234,w305,w323,w364],[w190,w209,w234,w276,w294,w364],[w190,w209,w234,w277,w294,w323],[w209,w216,w234,w294,w323,w364],[w97,w209,w234,w294,w323,w364],[w158,w209,w234,w294,w326,w364],[w158,w209,w234,w294,w356,w364],[w158,w209,w234,w318,w329,w364],[w69,w158,w209,w234,w329,w364],[w158,w183,w234,w294,w328,w364],[w71,w158,w234,w294,w347,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_21 : LevelN true n71_T 5 n71_d5_21 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x24210801901400,0x1dd242]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_22 : List (List Nat) := [[w64,w77,w209,w234,w294,w364],[w62,w77,w209,w234,w294,w364],[w2,w77,w158,w234,w294,w364],[w158,w209,w234,w294,w299,w364],[w78,w158,w209,w234,w294,w364],[w158,w209,w234,w293,w294,w328],[w209,w234,w294,w328,w337,w364],[w157,w209,w234,w294,w328,w364],[w140,w209,w234,w294,w328,w364],[w13,w209,w234,w294,w337,w364],[w27,w71,w234,w294,w337,w364],[w71,w203,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_22 : LevelN true n71_T 5 n71_d5_22 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x3d1082120c084,0x41a83214c42007,0x13b1c9]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_23 : List (List Nat) := [[w209,w221,w234,w269,w294,w364],[w209,w221,w234,w272,w294,w323],[w94,w209,w234,w269,w294,w364],[w94,w209,w234,w272,w294,w323],[w158,w209,w234,w272,w294,w348],[w112,w158,w209,w274,w294,w364],[w158,w187,w209,w274,w294,w364],[w113,w158,w209,w272,w274,w294],[w4,w113,w158,w209,w274,w294],[w113,w158,w209,w274,w364,w372],[w158,w209,w272,w274,w294,w348],[w4,w158,w209,w274,w294,w348]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_23 : LevelN true n71_T 5 n71_d5_23 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x28c516a1026049,0x39751a94829826,0x836a2dccb98]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_24 : List (List Nat) := [[w158,w209,w274,w294,w347,w364],[w37,w158,w209,w234,w294,w364],[w137,w158,w209,w269,w294,w364],[w158,w209,w268,w274,w294,w364],[w61,w158,w209,w274,w294,w364],[w4,w158,w209,w269,w294,w364],[w158,w209,w272,w274,w294,w320],[w41,w158,w209,w272,w274,w294],[w209,w272,w274,w287,w294,w323],[w59,w209,w272,w274,w294,w323],[w158,w209,w272,w274,w294,w338],[w139,w158,w209,w272,w274,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_24 : LevelN true n71_T 5 n71_d5_24 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x1695188f929026,0x5383b0711f23e,0x42083e1320f252,77]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_25 : List (List Nat) := [[w44,w158,w272,w274,w294,w323],[w158,w209,w272,w274,w316,w323],[w60,w158,w209,w272,w274,w323],[w158,w209,w268,w272,w274,w294],[w35,w158,w209,w272,w274,w294],[w4,w158,w209,w274,w294,w338],[w4,w139,w158,w209,w274,w294],[w158,w209,w274,w305,w320,w364],[w138,w158,w209,w274,w320,w364],[w209,w274,w294,w320,w337,w364],[w21,w209,w274,w294,w320,w364],[w142,w158,w209,w274,w294,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_25 : LevelN true n71_T 5 n71_d5_25 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x42184108e11421,0x41f09b08945c1e,0x42509e14e12294,0x42884f0982984f,0x5385414d46429,0x252]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_26 : List (List Nat) := [[w27,w158,w274,w294,w320,w364],[w37,w158,w209,w274,w294,w364],[w158,w209,w274,w320,w360,w364],[w39,w158,w209,w274,w320,w364],[w98,w112,w158,w209,w294,w364],[w98,w158,w187,w209,w294,w364],[w98,w158,w209,w294,w347,w364],[w158,w209,w215,w317,w323,w364],[w158,w183,w209,w227,w317,w364],[w89,w158,w183,w209,w317,w320],[w158,w209,w234,w317,w347,w364],[w158,w183,w209,w234,w331,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_26 : LevelN true n71_T 5 n71_d5_26 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x42883d0b215925,0x4f04c13e16c2b,0x39e50e14d4b42e,0x3a405ce8dd1287,0x10bdd4ba6]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_27 : List (List Nat) := [[w80,w158,w209,w234,w347,w364],[w158,w209,w234,w271,w294,w364],[w89,w158,w209,w234,w294,w347],[w209,w234,w294,w337,w347,w364],[w24,w209,w234,w294,w337,w364],[w183,w204,w234,w294,w320,w364],[w183,w209,w234,w337,w360,w364],[w144,w158,w234,w294,w347,w364],[w158,w209,w238,w294,w320,w364],[w27,w158,w183,w234,w360,w364],[w158,w183,w209,w240,w320,w364],[w30,w158,w209,w234,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_27 : LevelN true n71_T 5 n71_d5_27 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x43075ca3545bab,0x2aa86072618807,0x2428510ce19078,0x4311082121a432,0x686aef61582d]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_28 : List (List Nat) := [[w46,w80,w134,w234,w323,w364],[w80,w158,w209,w234,w324,w364],[w46,w158,w209,w234,w331,w364],[w91,w158,w209,w234,w294,w320],[w46,w158,w209,w224,w234,w320],[w158,w209,w234,w242,w294,w364],[w89,w158,w209,w234,w294,w324],[w209,w234,w294,w324,w337,w364],[w142,w158,w209,w234,w294,w324],[w46,w203,w234,w294,w320,w364],[w46,w158,w209,w240,w320,w364],[w103,w158,w209,w234,w317,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_28 : LevelN true n71_T 5 n71_d5_28 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x2cc596605662cb,0x2ee86f0d829acf]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_29 : List (List Nat) := [[w158,w197,w209,w234,w294,w364],[w125,w158,w209,w234,w294,w364],[w105,w158,w209,w234,w294,w320],[w40,w158,w208,w209,w234,w294],[w158,w208,w209,w234,w294,w331],[w158,w209,w234,w294,w352,w364],[w138,w158,w209,w227,w317,w364],[w89,w138,w158,w209,w317,w320],[w39,w209,w234,w317,w337,w364],[w40,w209,w234,w294,w337,w364],[w40,w158,w209,w240,w294,w364],[w40,w142,w158,w209,w234,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_29 : LevelN true n71_T 5 n71_d5_29 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x2f65e8bb97a2f3,0x308484724033c1,0x870bf41cb0a]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_30 : List (List Nat) := [[w124,w159,w209,w234,w294,w364],[w126,w159,w209,w234,w294,w323],[w68,w159,w234,w294,w323,w364],[w126,w158,w209,w234,w294,w332],[w158,w209,w234,w294,w340,w364],[w68,w158,w234,w294,w332,w364],[w209,w234,w294,w331,w337,w364],[w14,w209,w234,w294,w337,w364],[w80,w209,w234,w337,w360,w364],[w39,w80,w209,w234,w337,w364],[w158,w209,w234,w305,w315,w320],[w138,w158,w209,w234,w315,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_30 : LevelN true n71_T 5 n71_d5_30 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 1024 6 [0x90b0801e42bcc51,0x1c9]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_31 : List (List Nat) := [[w184,w234,w261,w294,w323,w364],[w184,w234,w256,w294,w323,w364],[w131,w234,w275,w294,w323,w364],[w209,w234,w239,w294,w337,w364],[w209,w234,w290,w294,w337,w364],[w29,w204,w209,w234,w294,w364],[w204,w209,w234,w294,w360,w364],[w205,w209,w234,w294,w337,w364],[w209,w234,w292,w294,w337,w364],[w165,w209,w234,w294,w320,w364],[w87,w209,w234,w294,w353,w364],[w87,w209,w234,w294,w360,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_31 : LevelN true n71_T 5 n71_d5_31 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x4396bc210ff084,0xec0f30ca1d0ec,0x1656d2211b2884,0x3c2724f0c3b]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_32 : List (List Nat) := [[w206,w209,w234,w294,w337,w364],[w88,w209,w234,w294,w337,w364],[w200,w209,w234,w294,w337,w364],[w39,w209,w240,w294,w337,w364],[w209,w234,w240,w294,w337,w364],[w209,w240,w294,w337,w364],[w39,w209,w228,w294,w337,w364],[w166,w209,w234,w294,w320,w364],[w158,w209,w234,w290,w360,w364],[w158,w209,w234,w292,w360,w364],[w158,w209,w240,w294,w337,w364],[w158,w209,w240,w294,w353,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_32 : LevelN true n71_T 5 n71_d5_32 :=
  levelStep_fast (nl := 176) (nx := n71_x4) (hintWords 2048 5 [0x43c5fac28e4acf,0x43d5faf843eb08,0x2fa]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5 : List (List Nat) := (((((n71_d5_0 ++ n71_d5_1) ++ (n71_d5_2 ++ n71_d5_3)) ++ ((n71_d5_4 ++ n71_d5_5) ++ (n71_d5_6 ++ n71_d5_7))) ++ (((n71_d5_8 ++ n71_d5_9) ++ (n71_d5_10 ++ n71_d5_11)) ++ ((n71_d5_12 ++ n71_d5_13) ++ (n71_d5_14 ++ n71_d5_15)))) ++ ((((n71_d5_16 ++ n71_d5_17) ++ (n71_d5_18 ++ n71_d5_19)) ++ ((n71_d5_20 ++ n71_d5_21) ++ (n71_d5_22 ++ n71_d5_23))) ++ (((n71_d5_24 ++ n71_d5_25) ++ (n71_d5_26 ++ n71_d5_27)) ++ ((n71_d5_28 ++ n71_d5_29) ++ (n71_d5_30 ++ (n71_d5_31 ++ n71_d5_32))))))
theorem n71_l5 : LevelN true n71_T 5 n71_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n71_l5_0 n71_l5_1) (LevelN_append n71_l5_2 n71_l5_3)) (LevelN_append (LevelN_append n71_l5_4 n71_l5_5) (LevelN_append n71_l5_6 n71_l5_7))) (LevelN_append (LevelN_append (LevelN_append n71_l5_8 n71_l5_9) (LevelN_append n71_l5_10 n71_l5_11)) (LevelN_append (LevelN_append n71_l5_12 n71_l5_13) (LevelN_append n71_l5_14 n71_l5_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n71_l5_16 n71_l5_17) (LevelN_append n71_l5_18 n71_l5_19)) (LevelN_append (LevelN_append n71_l5_20 n71_l5_21) (LevelN_append n71_l5_22 n71_l5_23))) (LevelN_append (LevelN_append (LevelN_append n71_l5_24 n71_l5_25) (LevelN_append n71_l5_26 n71_l5_27)) (LevelN_append (LevelN_append n71_l5_28 n71_l5_29) (LevelN_append n71_l5_30 (LevelN_append n71_l5_31 n71_l5_32))))))
def n71_x5 := toC16 n71_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len5 : 396 = n71_d5.length := by decide +kernel
def n71_d6_0 : List (List Nat) := [[w183,w234,w263,w294,w323,w364],[w53,w209,w234,w263,w294,w364],[w209,w234,w263,w293,w294,w323,w364],[w58,w209,w234,w263,w294,w323,w364],[w209,w234,w263,w294,w320,w364],[w144,w183,w234,w274,w294,w323,w364],[w144,w183,w274,w294,w323,w364],[w98,w144,w183,w294,w323,w364],[w113,w144,w183,w234,w294,w364],[w114,w144,w183,w234,w294,w323,w364],[w144,w183,w234,w317,w323,w364],[w80,w144,w183,w234,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_0 : LevelN true n71_T 6 n71_d6_0 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 1024 6 [0xe3f8e0a02209c26,0xa4290ac2b0a82a,0xb42c0b0290a429,0xb82c0b02c0b42d,0xe4b91e402f0bc2e,0xbc22088220d793,0xc0300d82f0c832,0x94230dc37e502f,0xe031e54370dc2f,0xe5c330c833e5822,0xcf9a08b99e6030,0x8c3a0e8300bf9b,0x883a0883ae4825,0xa83a0e83a08b9c,0xf8320c83d0c42a,0xab9d0e4390e43e,0xe642f0bc390d034,0x9843098300c02a,0x11b9e108420982b,0xe7c3f1204210847,0x10c4310c4ee8044,0x1404313c4310c43,0x11c4711c4611842,0x1184611fa3e8ba1,0x14852e9fa6e97a4,0x14029eaba911fa8,0x108421544210c42,0x140501405014050,0x11c471545514056,0x11fac15c5711fab,0x110441685aebbad,0xec3af1104410842,0x1685a16b8f1685a,0x1744711fa2e7847,0xecc47ec847ec45d,0xfc611802b17c47,0x18c6318862113af,0x12065194660b465,0xb42d1204812029,0x120671204812048,0xecbb41a05510846,0x108421906a1a469,0x193b610bb510842,0xedc4e1904e19064,0x1a86aee46a11fb8,0x11c47120640fc3f,0x1c4720b4711384e,0x1cc711c4710a471,0x1d04711c4211c71,0x3bbee84210874]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_1 : List (List Nat) := [[w89,w144,w183,w234,w294,w323,w364],[w144,w183,w234,w294,w320,w364],[w144,w196,w234,w294,w323,w364],[w89,w144,w209,w294,w317,w323,w364],[w144,w209,w234,w294,w311,w364],[w144,w209,w234,w294,w314,w323],[w144,w209,w234,w294,w317,w320,w364],[w80,w151,w209,w234,w294,w323,w364],[w151,w209,w234,w294,w323,w364],[w80,w144,w209,w234,w245,w294,w364],[w144,w209,w234,w245,w294,w364],[w80,w144,w209,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_1 : LevelN true n71_T 6 n71_d6_1 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 1024 6 [0x11c6411fbd0afbc,0x1782e1d875ef844,0x1e3921dc77effb6,0x1e3c1f00781e078,0xea4781e02e1e078,0xf13c3f08591efad,0x1784e17854ebfc5,0x1384210bbaedc5e,0x193c7193c6193bf,0x1104e1384e13854,0x20c832102d20c44,0xb48320c830a483,0x2148320c8320c2d,0x144591104611883,0x190421085e17851,0xf2fcaf27c819064,0xf37b620bcc22046,0x22c8b2308b2008b,0x2348b22c8b0b48b,0xfc4a1908b22fce,0x218000008f1283f,0x240912408f2348a,0x2402d2409024092,0x190902409023c90,0x24c4d1348f1344d,0x23c641906924c93,0x1187bf27b7f3c8f,0x23469193cd0c869,0x254940845e23fd0,0x258951fc8421047,0xee447260340d097,0x9c2649426098,0x2749d27c9e27447,0x11c3f0fc9d2749d,0x270000008f280a0,0xf448f23400000a1,0x26bbaf485e23c8d,0x7419074]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_2 : List (List Nat) := [[w152,w209,w234,w294,w323,w364],[w144,w164,w234,w294,w323,w364],[w144,w209,w224,w234,w294,w323,w364],[w144,w209,w227,w234,w294,w364],[w89,w144,w209,w234,w294,w320],[w144,w209,w234,w294,w295,w364],[w209,w234,w294,w304,w323,w364],[w47,w144,w234,w294,w323,w364],[w144,w209,w234,w294,w315,w323,w364],[w55,w144,w209,w234,w294,w364],[w144,w209,w234,w293,w294,w320],[w149,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_2 : LevelN true n71_T 6 n71_d6_2 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 1024 6 [0xb42d290a521084,0x2a7cb2a3bc29ca6,0x2b4ac2b0ac2a8aa,0x2b0ac2b0ac2b0ac,0x2b8ab23c5111c47,0x2c0b02c0b02acaf,0x2c7d42c48f23fd3,0x11c3f11c21f54b1,0x2e0b7f588d00088,0x2dcb72e4b72dcb7,0x2ebbe0fc3f2dcb7,0x19064000002ecba,0x2fc8f2f7cc2d8bc,0x3008f300c02fcbf,0x2dbd623cb517bd4,0x2e0c10c80000000,0x23cc1304c1308c1,0x2acc4efcc1307d7,0xc83ef34ab23cc4,0xe50c73183e0c88f,0x318c6318c6318c6,0xfcc80fcc8190c6,0x320c5320c80fc8f,0x3148f0c832,0x3304732464190c5,0x25c960cc3321084,0x337d83348f29ca6,0x144d2344d0340cd,0xe58cf2bcae33c8f,0x340d0340d0340d0,0x350d323fd923cd0,0x34cd3f68d323cd4,0x8d24c210cc33,0xfc3f368daf6c90,0x360c9000000c832,0x368da36b9831cda,0x328db36c47368da,0x23cdd3739931cdc,0x370dc370dd377d8,0x354d5370dcf708f,0x33cdf153da23cd5,0x24c8ff6ccf23cdf,0x360d917893,0x1908f23c6419000,0xcc33210e238484,0x29ca6f748f380e3,0x19064390e138464,0x390e4]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_3 : List (List Nat) := [[w144,w184,w234,w294,w323,w364],[w144,w209,w234,w247,w294,w323,w364],[w209,w234,w294,w320,w336,w364],[w209,w234,w294,w336,w364],[w27,w144,w234,w294,w320,w364],[w144,w209,w234,w294,w320,w355,w364],[w144,w209,w234,w294,w320,w360,w364],[w39,w144,w209,w234,w294,w320,w364],[w53,w209,w234,w257,w294,w364],[w209,w234,w257,w293,w294,w323,w364],[w58,w209,w234,w257,w294,w323,w364],[w209,w234,w257,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_3 : LevelN true n71_T 6 n71_d6_3 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 1024 6 [0x39b9a39ce6398e6,0x398e6398e60b4e6,0x23c51164443982e,0x19064f788f2bcae,0x84331384e1384e,0x1e4791e7c00008d,0x1e4793b4ec1e479,0xe439237e0f7c8d,0x237e2f848d23c89,0x298a60f4a72248f,0x1e479298a7298a6,0x1e479f04791e479,0x1e47d1e4791e479,0x1e4791e4791e479,0xf9be5f4be4f3fe3,0x2248922489fa3e7,0xfb3ebfabe9f5c89,0x2248922489f7089,0x3b8ee2983d298a6,0x2bcae2b87bfb7c5,0x3bb9c2bcaf2bcae,0xfb88d3b8ee3b8ee,0x3c48f237ef23cf1,0x3c83d0e7df3c0f0,0xb53d08f0f8f3,0x1eff0fbc5bf1be1,0x3640023c64234f5,0xe80fbf11efc5,0x23cf73dbc7f88d9,0xd8fe3f0fc3e0f8,0x3fcfffc8fe3ecfb,0x404fe400250c4f9,0xcd023f03340436,0xfd8f8fd7f43eff3,0x3ecfefdc333f033,0x3e0f80c4f940d03,0x410392c82540d03,0x410fc410fc0e4fc,0xe4390e504410fd,0xd0fd0d039fe7f8,0x3ecfb3f7f53f8fe]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_4 : List (List Nat) := [[w71,w132,w234,w294,w298,w323,w364],[w71,w132,w234,w249,w294,w323,w364],[w71,w132,w234,w251,w294,w364],[w71,w132,w234,w252,w294,w323,w364],[w53,w71,w132,w234,w294,w364],[w71,w132,w234,w293,w294,w323,w364],[w58,w71,w132,w234,w294,w323,w364],[w71,w132,w234,w294,w320,w364],[w89,w132,w209,w294,w317,w323,w364],[w132,w209,w234,w294,w311,w364],[w132,w209,w234,w294,w314,w323],[w132,w209,w234,w294,w317,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_4 : LevelN true n71_T 6 n71_d6_4 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x3fb20afe884055,0x10c7f842485109,0x10b2164388710d,0x10c218430843fa,0x10a2144248490c,0x3ff20a441ff3fd,0x112802425fec00,0x1091f83f089913,0x3807100885109,0x4032284508385d,0x40680b01084905,0x10921441603908,0x40820e1ec1e83d,0x11522a43c8bbfd,0x11522a45604915,0xfc1f84548a911,0x40521442882104,0x11b81442484916,0x11f10222e0640b,0x12124048016920,0x3f24412890120,0x11d2300040083f,0x12412024091921,0x9124624416891,0x4d20413448891,0x11e2044088104d,0x3924648c8c919,0x11e2330307e125,0x23848e06921]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_5 : List (List Nat) := [[w80,w135,w209,w234,w294,w323,w364],[w135,w209,w234,w294,w323,w364],[w80,w132,w209,w234,w245,w294,w364],[w132,w209,w234,w245,w294,w364],[w80,w132,w209,w234,w294,w320,w364],[w136,w209,w234,w294,w323,w364],[w132,w209,w224,w234,w294,w323,w364],[w132,w209,w227,w234,w294,w364],[w89,w132,w209,w234,w294,w320],[w132,w209,w234,w294,w295,w364],[w209,w234,w294,w303,w323,w364],[w132,w209,w234,w294,w315,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_5 : LevelN true n71_T 6 n71_d6_5 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x6604208439084,0x1270e449839072,0x1282524a01a034,0xa213a00495928,0xa02584b096101,0x10020fc1f92d,0x1210020049692b,0x11c24648607123,0x12f04208497119,0xed2600b416875,0x13326502899131,0x8481e4cc99932,0x12100246c2883f,0x13626c2f85bc10,0xba07e0fc9b137,0x11923200400938,0xb227102c9a939,0xc01802c89d123,0x13582048c9a11c,0xc11f800400801,0x1232784f09d8be,0xab2083109e13c,0x1231f8412060ab,0x3f219c318820fc,0x13e27c4f89f13e,0xc807e0fe010c8,0x13d2463f07e0c8,0x1192324f400801,0x2104300ca113f,0x13024e49819833,0x3306650ca18ed,0x1242408a2884,0x208891]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_6 : List (List Nat) := [[w55,w132,w209,w234,w294,w364],[w132,w209,w234,w293,w294,w320],[w133,w209,w234,w294,w323,w364],[w132,w184,w234,w294,w323,w364],[w132,w209,w234,w247,w294,w323,w364],[w209,w234,w294,w320,w334,w364],[w132,w209,w234,w294,w320,w355,w364],[w132,w209,w234,w294,w320,w360,w364],[w39,w132,w209,w234,w294,w320,w364],[w176,w209,w234,w294,w309,w323,w364],[w115,w176,w209,w234,w294,w323,w364],[w117,w176,w209,w234,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_6 : LevelN true n71_T 6 n71_d6_6 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0xfc07e0fca3947,0x14427e004008fc,0xdb28efd0670da,0x1487ea3386e404,0xb22922c8918b2,0xdf29052091948,0xcf19e3546ac05,0x11c20440891c11,0x1002004a2146,0x11924648c8c919,0x33042530a5821,0x412246528a6833,0x11980e52c76930,0x211ce538a7119,0x2d1cefd873021,0xe705c39c738e7,0x11924614484108,0x14f29e53ca7919,0x10807e21019833,0x15281254800921,0x1522a429ca9952,0x1540720e490c13,0xb21da55091923,0xb22604c098130,0xb207304c1c8ed,0x126855491904,0x124646490956,0x10482b0503d946,0x2d24651800950,0x232b421028c16,0x232b4210ae15b,0x2304608c28c17,0x2204408c11823,0x15e833060ad95b,0x1612be580af95e,0xa257caf851]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_7 : List (List Nat) := [[w118,w176,w209,w234,w294,w323,w364],[w176,w183,w234,w294,w323,w364],[w53,w176,w209,w234,w294,w364],[w176,w209,w234,w293,w294,w323,w364],[w58,w176,w209,w234,w294,w323,w364],[w176,w209,w234,w294,w320,w364],[w101,w183,w209,w234,w294,w323,w364],[w101,w209,w234,w294,w323,w364],[w113,w183,w209,w234,w266,w294,w364],[w113,w209,w234,w266,w294,w364],[w183,w209,w234,w266,w294,w320,w364],[w209,w234,w266,w294,w300,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_7 : LevelN true n71_T 6 n71_d6_7 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x23830210b1963,0x842c82120d162,0x510560ac4202d,0x510a20b41682d,0x420840b817051,0x23046144ad022,0x42084588b1051,0x41b2b656c21042,0x15b83f07a0ec1c,0x15b04408811035,0x15b04608c19032,0x3106009480420,0x3706e56c4f837,0x5104414611421,0x5184b09211823,0xb204656c28822,0x42784c0c418025,0x342c506214c28,0x41d07c0ea0d034,0x42a0440e81103a,0x1620740e81d022,0x3e07c0c819162,0x232c5090ad95b,0x1642d40b442023,0x16c2d659010821,0x16e2da0d01a164,0x20a2008b716e,0x1712e255cab802,0x372e65c801002,0x17306e5c41b974,0x1732e50ac2d175,0x1672f008a0e976,0x20045f0bd978,0x17c2ae55cbf17d,0x1722f85f0be02d,0x2e65c8bd168]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_8 : List (List Nat) := [[w46,w209,w234,w266,w294,w320,w364],[w100,w209,w234,w294,w323,w364],[w103,w209,w234,w266,w294,w323,w364],[w106,w209,w234,w266,w294,w364],[w208,w209,w234,w266,w294,w320],[w209,w234,w266,w294,w295,w364],[w47,w209,w234,w266,w294,w323,w364],[w52,w209,w234,w294,w323,w364],[w55,w209,w234,w266,w294,w364],[w209,w234,w266,w293,w294,w320],[w184,w209,w234,w266,w294,w323,w364],[w184,w234,w266,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_8 : LevelN true n71_T 6 n71_d6_8 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x1672e65d8b942c,0x21042614c3182,0x18931061c1682d,0x1720050b442189,0x1572ae0080142e,0x18c2ce59cc598b,0x18f31c62cc698a,0x19432664cc1976,0x42e2e65cc590b2,0x220040080118a,0x173074088cb195,0x18430865cc7022,0x4202e6658cb196,0xc63340881113e,0x13e33666cab957,0x20044f89f13e,0x5133859cb3999,0x19e0a25c801084,0x2104214428c2f,0x1a231061cb616b,0x1572ae088111a2,0x19c004008a3947,0xda33451e1199f,0x19a85e5cca4424,0x1a1342694d28dc,0xb22e62c8a48b2,0x1762e6520a4148,0x2004008cf9a4,0x1672e65ccb3967,0x512e400842051,0x4301ce144d30e7,0x2d1ce39873173,0x16705c39c738e7,0x1782f05e0bc167]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_9 : List (List Nat) := [[w209,w234,w264,w294,w323,w364],[w27,w209,w234,w266,w294,w320,w364],[w34,w209,w234,w294,w320,w364],[w209,w234,w266,w294,w320,w360,w364],[w39,w209,w234,w266,w294,w320,w364],[w170,w209,w234,w294,w307,w323,w364],[w119,w170,w209,w234,w294,w323,w364],[w122,w170,w209,w234,w294,w364],[w123,w170,w209,w234,w294,w323,w364],[w53,w170,w209,w234,w294,w364],[w170,w209,w234,w293,w294,w323,w364],[w58,w170,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_9 : LevelN true n71_T 6 n71_d6_9 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x14a04208428851,0x18830e5ce1894d,0x4293506a0b3967,0x42a306008d68b2,0x1ae8670a619173,0x18716461c591af,0x1738645c8c4188,0x1b13626c4d89b0,0x156310620d8173,0x1a40045ccb3972,0x2d2e6690011a9,0xf93686cc7cc34,0xf91f23e414435,0x1b33663e07c0f9,0x1b636a6d61bc36,0x518701461a1b7,0xf986c6e8dc1b6,0xfc1f03e0d9c39,0x43a3663e47c8fc,0xff04a3ec18838,0x43c1f21461d901,0x511f01461f43d,0x7c9b3]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_10 : List (List Nat) := [[w170,w209,w234,w294,w320,w364],[w209,w213,w234,w294,w323,w364],[w65,w113,w209,w234,w294,w364],[w65,w183,w209,w234,w294,w320,w364],[w65,w209,w234,w294,w300,w364],[w46,w65,w209,w234,w294,w320,w364],[w209,w214,w234,w294,w323,w364],[w65,w103,w209,w234,w294,w323,w364],[w65,w106,w209,w234,w294,w364],[w65,w208,w209,w234,w294,w320],[w65,w209,w234,w294,w295,w364],[w209,w234,w294,w296,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_10 : LevelN true n71_T 6 n71_d6_10 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x43f04a3ec1883d,0x340a70da20c40,0xf820840c1a1b9,0xfc1f840c818f8,0x43d3666cc82104,0x2b0563e47c9b9,0x1bd3780acc002b,0x3437e6f842084,0x5a0b46f4de834,0x5a2ee1687f85a,0x1572ae00c0185a,0x1c638a71001803,0x4420f0714e3174,0x1c538910cd6039,0x1c83807207c1c7,0x17e2fe5f8e617e,0x1c42fc5f8bf02d,0x30065f8bf444,0x1c4396704ab957,0x1c538e712229c5,0x1ce322734e0446,0x1cf05a0b442084,0x2188e740e81af,0x18f31f120e2003,0x18f32063ce998f,0x1572ae00c0198f,0x1d53a4750e01c0,0x1d632e754ea9c5,0x44938a65cc8197,0x1c53a271ccb997,0x44838a64cc9993,0xf800600c019d2,0x1841f0714818f8,0x1a318d0e863184,0xf818c318630c6,0x19b33655cab8f8,0x1c038075c01803,0x84108144289d8,0x1c535e73cdf9be,0x3b476a251da]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_11 : List (List Nat) := [[w55,w65,w209,w234,w294,w364],[w65,w209,w234,w293,w294,w320],[w66,w209,w234,w294,w323,w364],[w65,w184,w234,w294,w323,w364],[w209,w234,w294,w320,w325,w364],[w209,w234,w294,w325,w364],[w27,w65,w209,w234,w294,w320,w364],[w65,w209,w234,w294,w320,w360,w364],[w39,w65,w209,w234,w294,w320,w364],[w71,w194,w234,w294,w323,w364],[w194,w209,w234,w283,w294,w323,w364],[w110,w194,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_11 : LevelN true n71_T 6 n71_d6_11 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x1571f03e06d0da,0x1db3b000c01957,0xda34636a1e0da,0x1a31b90f46e0da,0xdd1bb128e28dd,0x44b38a3706e0dc,0x1a50a67146e0dc,0x1dd38e684d09a5,0x1c000600c019db,0x51380714e29c0,0xe01c621042051,0x1c035e73e261c5,0x511cc778ef1c0,0xe605a398738e6,0x1c50a2398170e6,0x1c8390720e01c0,0x1c489d134e21c8,0x1c939471620c4f,0x1e130e724e49c9,0x4518a0710e49c9,0x3d35e728e29c4,0x1af39e73ce79cf,0x1c9392724e49cf,0x4548a711a29442,0x44939515e2b455,0x1c9394728e51ca,0x1e2392724e49c9,0x1c9392724e49c9,0x4598b0724e49c9,0x1ca89672a2dc5a,0x1cf39e728e51ca,0x1e38820f4e783d,0x1c589c3b8e8803,0x338a700e2450,0x33be6b01c9dd,0x8420a716289dd,0x1e70481bcd9084,0x403d679c1682d,0x1ed3da7b0f5840,0x1112227b8289ec,0x1ee0667b8f71ee,0x1f210809042051,0x1633db1742045c,0x2d1087ccb1884,0x7b4f606f]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_12 : List (List Nat) := [[w194,w208,w234,w294,w323,w364],[w80,w194,w209,w234,w323,w364],[w89,w194,w209,w234,w294,w323,w364],[w194,w234,w283,w294,w323,w364],[w70,w194,w234,w294,w323,w364],[w193,w194,w234,w294,w323,w364],[w110,w194,w234,w294,w323,w364],[w80,w194,w234,w323,w364],[w89,w194,w234,w294,w323,w364],[w209,w234,w284,w294,w305,w323,w364],[w104,w209,w234,w294,w323,w364],[w80,w208,w209,w234,w305,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_12 : LevelN true n71_T 6 n71_d6_12 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x18610861442185,0x340687b442034,0x1ee3d9178f71ec,0x1eb3240b416992,0x1f30de7ac20040,0x1ec3da7b22f992,0x1f63f07dcfb1ed,0x720cc0b6301f6,0x1f93dc28c51872,0x4623f3184fc9ee,0x1f98c67e62f9f9,0x6f0de7b028c64,0x1ee3dc7e81a051,0x263dc7c8f7051,0x4688cf19a329fb,0x1ee3dc7b828905,0x6f05a0b437c69,0x46c0811acf5c6a,0x1ec8da7ac20040,0x1ed3db1bcf6c6e,0x240a26c8f71ec,0x1eb3ce0ac159e7,0x1ed3d87ac20040,0x1ee0a27b8f61ed,0x4700a27fcf39ee,0x1ed3dc7b828c71,0x1ee3d91c8f7186,0x1eb3240ac15992,0x1f33d87ac20040,0x1923d87b4f69ed,0x1ed3d87b4f6473,0x1ec8e87b8b19ed,0x2d05a188379ee,0x1eb0de1bcf602d,0x1853d87ac20040,0x623da7b4f69ec,0x1ed0c47b0f6c75,0x1ee8ee7e63b1f8,0x1f88f07e03302d,0x47b3f11e8fc479,0x47c3dc7b8f71ee,0x4808e71fe3f47d,0x1ee3dc7ba3ac81,0x1ee3dc7b8f71ee,0x1ec90b21241c82,0x12f3da144f6486,0x1eb0ec0b416876,0x2033dc7ac20040,0x1ee3dc7b8f61ed,0x1ed3d87b8f71ed,0x331080ccfa45e,0x18530a619029f5,0x20604208419833,0x48732481504207,0x45f90e1c9029e9]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_13 : List (List Nat) := [[w84,w208,w209,w234,w294,w323,w364],[w80,w169,w209,w234,w305,w323,w364],[w80,w209,w234,w246,w305,w323,w364],[w167,w209,w234,w294,w323,w364],[w164,w209,w234,w294,w305,w323,w364],[w209,w225,w234,w294,w323,w364],[w190,w209,w234,w278,w294,w323,w364],[w111,w190,w209,w234,w294,w323,w364],[w71,w190,w234,w294,w323,w364],[w89,w190,w209,w234,w294,w323,w364],[w168,w209,w234,w294,w323,w364],[w208,w209,w234,w241,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_13 : LevelN true n71_T 6 n71_d6_13 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x1e40660d019c88,0x21091283c391f7,0x47b9167e63048a,0x10506628d0a872,0x513006d042084,0x2163fe0d01a051,0x510a286442051,0x210424bc3a851,0x1e943686d03a06,0xfa0a20cd10a1c,0x22391a88a46021,0x7005a084dd1ba,0xfa0e008410a23,0x5144688c1682d,0x5191c44488a21,0x10606689028870,0x512d457010821,0x1f744a0d01a051,0x3491e0cd12a26]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_14 : List (List Nat) := [[w209,w211,w234,w294,w323,w364],[w45,w209,w234,w284,w294,w323,w364],[w90,w209,w234,w294,w323,w364],[w67,w158,w209,w234,w294,w320,w364],[w158,w209,w234,w251,w294,w298,w364],[w158,w209,w234,w249,w251,w294,w364],[w71,w76,w158,w209,w234,w294,w364],[w58,w158,w209,w234,w249,w323,w364],[w158,w209,w234,w249,w294,w320,w364],[w71,w209,w234,w251,w267,w294,w364],[w71,w158,w209,w234,w250,w294,w364],[w71,w74,w158,w209,w234,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_14 : LevelN true n71_T 6 n71_d6_14 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x334608bce7191,0x23246221042033,0x5146a08419a34,0x8410829052851,0x2419208f919231,0x24413490c1a039,0x10d48cfe9221e7,0x24500c0b52390c,0x2450169248690c,0x3606c9151f9e7,0xb2488145fe248,0x49149a9292483d,0x254a49081a241,0x2574aa9592aa54,0x2530729601c839,0x1e74a696482bfd,0x2534b49680300b,0x7fc02c05a42]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_15 : List (List Nat) := [[w71,w158,w209,w234,w318,w323,w364],[w69,w71,w158,w209,w234,w323,w364],[w71,w113,w158,w234,w294,w364],[w71,w158,w183,w234,w294,w320,w364],[w71,w77,w158,w209,w234,w294,w364],[w77,w158,w209,w234,w294,w364],[w71,w158,w209,w234,w294,w295,w364],[w158,w209,w234,w294,w297,w323,w364],[w55,w71,w158,w209,w234,w294,w364],[w71,w158,w209,w234,w293,w294,w320],[w79,w158,w209,w234,w294,w323,w364],[w71,w158,w209,w234,w294,w328,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_15 : LevelN true n71_T 6 n71_d6_15 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x3ff4852492ea5d,0x24292697d2fa5e,0x4548e99d30400,0x2684d09882e845,0x1742ae55c82905,0x2610f014428974,0x11192a99017494,0x3606c915331e7,0x8492d00524105,0xe02021042497,0x24200c0180a817,0x26a4d49a534a42,0x49927c31a4c269,0x3f80490935a42,0x24100c9b442021,0x1471b40fd20c9a,0x390725206e404,0x4054df26d2926e,0x8404202c29915,0x3980c01920a70,0x4084e20e52d839,0x169c52c905]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_16 : List (List Nat) := [[w158,w209,w234,w294,w320,w328,w364],[w158,w209,w234,w294,w328,w364],[w13,w158,w209,w234,w294,w320,w364],[w71,w209,w234,w294,w320,w337,w364],[w21,w71,w209,w234,w294,w320,w364],[w27,w71,w158,w234,w294,w320,w364],[w209,w221,w234,w274,w294,w323,w364],[w114,w209,w221,w234,w294,w323,w364],[w183,w209,w221,w234,w317,w323,w364],[w183,w209,w234,w248,w294,w323,w364],[w94,w209,w234,w274,w294,w323,w364],[w94,w114,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_16 : LevelN true n71_T 6 n71_d6_16 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x27200c2c81ec9c,0x49d4e69cc778ef,0x49410927842084,0xef1de050090ef,0x2d4e69cc0d819,0x64b09c64d82d,0xb207a01938806,0x24193e9c803258,0xb20729064fc9c,0x1159401e53a242,0x2779420e41ea75,0x1154f49e53c242,0x4a04843b93da59,0x8406609028826,0x27e94419926021,0x2b10839d3fca3,0x2d05c9fc31280,0x2262c8210b7033,0x27d94808442033,0x2e04259142ca5,0x1430e6]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_17 : List (List Nat) := [[w94,w183,w209,w234,w317,w323,w364],[w113,w158,w209,w234,w274,w294,w364],[w158,w183,w209,w234,w269,w294,w364],[w158,w183,w209,w234,w272,w294,w323],[w113,w158,w209,w274,w294,w364],[w114,w158,w209,w274,w294,w323,w364],[w158,w183,w209,w269,w274,w294,w364],[w158,w183,w209,w272,w274,w294,w323],[w4,w158,w183,w209,w274,w294,w323],[w158,w183,w209,w274,w294,w320,w364],[w158,w209,w234,w274,w294,w320,w364],[w158,w209,w269,w274,w294,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_17 : LevelN true n71_T 6 n71_d6_17 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x2872d25a424066,0x51510145cf00d,0x4a49449a121262,0x23e5148f8b239f,0x4a351212931287,0x4a6516135d04a5,0x23e518a3026a42,0x23e47c8f8b4a3e,0x3a2510146544a7,0x28849814544288,0x51510a394428e,0x28c4992ae554a9,0x4651e13c23043,0x3a409e13d1f4a7,0x16908ca28b4a3e,0x4a9958a2dd304a,0x4aa95aa35d384d,0x4a795ca1d463a9,0x2609e11827a52,0x4f08ca301c84f,0x4af4820e4b4969,0x4a09e0981a242,0x4b0066a314604a,0x16947c8f823046,0x28a0952ca58969,0x9660cc19833]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_18 : List (List Nat) := [[w158,w209,w272,w274,w294,w323,w364],[w158,w209,w272,w274,w294,w323],[w4,w158,w209,w274,w294,w323],[w158,w209,w274,w294,w320,w364],[w98,w113,w158,w209,w294,w364],[w98,w114,w158,w209,w294,w323,w364],[w98,w158,w183,w209,w294,w320,w364],[w112,w158,w183,w209,w234,w294,w364],[w158,w183,w187,w209,w234,w294,w364],[w113,w158,w183,w209,w234,w317,w364],[w89,w158,w183,w209,w317,w323,w364],[w158,w183,w209,w234,w317,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_18 : LevelN true n71_T 6 n71_d6_18 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x1690a211821a8c,0x4f09e8fa58a93,0x4b609a1365acb4,0x4ba09b2e65c4b7,0x4bb52813c2684d,0x28b09b2fa5ecbc,0x4f09813019833,0x29452813c2784d,0x33528a52604bf,0x12524aa554a833,0x28c986a32614c1,0x4f09e13d464c4,0x4698c494234c5,0x4f09e49492925,0x2609f2d263cb1,0x25204d324134c8,0x23e09e13c2784f,0x1742e8a1d43a3e,0x29652e5d0ba297,0x28750ea1d43a96,0x51530a6265cca,0x5052c1454c24c,0x5650f3282aa99,0x4ca998a59d6a3e,0x270ac1542b252,0x29c536a68b2056,0x2684a532a53baf,0x601aec134268,0x1694849a265ca8,0x4cd5105d1d9169,0x3b799eeda6706e,0x125105340d629f,0x2e99e5a433846]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_19 : List (List Nat) := [[w80,w158,w183,w209,w234,w320,w364],[w158,w209,w215,w234,w294,w323,w364],[w158,w183,w209,w227,w234,w294,w364],[w89,w158,w183,w209,w234,w294,w320],[w183,w209,w234,w294,w320,w337,w364],[w21,w183,w209,w234,w294,w320,w364],[w158,w183,w209,w234,w294,w347,w364],[w158,w209,w234,w294,w320,w347,w364],[w158,w209,w234,w294,w347,w364],[w24,w158,w209,w234,w294,w320,w364],[w27,w158,w183,w234,w294,w320,w364],[w158,w183,w209,w234,w320,w360,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_19 : LevelN true n71_T 6 n71_d6_19 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x2a57740ba68aa3,0x7313428e691ac,0x650e084423bd,0x2419a6efa66a41,0x25207333953833,0x3977e03529053,0x4c399eaa26a1ac,0x2419ad355209c9,0x2ab9ae1e53a242,0x4c45581e155cd8,0x2ad55a9e1211b1,0x25253d332573c2,0x2ae538ab94daae,0x2af00d355e180d,0x5b0b6f102dcd9,0x5b10821221c2b,0x5b0b605009495,0x2ae2ae55e694d0,0x2ae4a40800f4d4,0x655c0180329a,0x2af00ca68d64da,0x29b5601e26b3c5,0x4db484906632b1,0x241991361e32b2,0x2b39b616d21241,0x2b4]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_20 : List (List Nat) := [[w39,w158,w183,w209,w234,w320,w364],[w158,w209,w234,w243,w294,w320,w364],[w46,w80,w159,w209,w234,w323,w364],[w46,w80,w154,w209,w234,w323,w364],[w46,w80,w158,w209,w234,w245,w364],[w46,w80,w158,w209,w234,w320,w364],[w91,w158,w209,w234,w294,w323,w364],[w46,w158,w209,w224,w234,w323,w364],[w46,w158,w209,w227,w234,w294,w364],[w46,w89,w158,w209,w234,w294,w320],[w158,w209,w234,w294,w320,w324,w364],[w158,w209,w234,w294,w324,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_20 : LevelN true n71_T 6 n71_d6_20 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x3c7568a726e2b5,0x2b756c94920cc9,0x2d0720d26ea41,0x2c50e4b10392b9,0xa39be801644de,0x84042b24c0ce0,0x4e10ecb2d20806,0x2419c738837242,0x399c2b39212cd,0x2cc01f389544e4,0xf600cb2d65ce5,0x84109116160f6,0x121ec9ba732d0,0x4df4dc3d87b014,0x2d19c8b40ab957,0x2cb00cb41372d2,0x32cb]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_21 : List (List Nat) := [[w46,w209,w234,w294,w320,w337,w364],[w21,w46,w209,w234,w294,w320,w364],[w39,w46,w158,w209,w234,w320,w364],[w158,w209,w234,w284,w294,w320],[w103,w158,w209,w234,w317,w323,w364],[w103,w158,w209,w234,w294,w320],[w106,w158,w209,w234,w294,w317,w364],[w80,w106,w158,w209,w234,w294,w364],[w105,w158,w209,w234,w294,w323,w364],[w158,w208,w209,w234,w294,w317,w320],[w158,w209,w219,w234,w294,w323,w364],[w80,w158,w208,w209,w234,w294,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_21 : LevelN true n71_T 6 n71_d6_21 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x274482b5272ad4,0x2d69ceb556a242,0x2d89d0b5d21278,0x2e25c490920ad9,0x390722c971ae3,0x2dc4849096e0b2,0x2da4e4b79712e2,0x395beb69212e2,0x2e4072948c2184,0x2ee0cc06d7281a,0xb21653a5212ee,0x2520720e5732af,0x2ef5de07c0f2e7,0x242484bb22442e,0x2ef5d6bbd77aec,0x2ee4a53a575a42,0x2429d4904abaee,0x2110890675af2,0x2ee5dcbd003241,0x169d890a74cec,0x211093b57a984,0x4ee0720e520806,0x61292f5]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_22 : List (List Nat) := [[w158,w196,w209,w234,w294,w320,w364],[w158,w209,w227,w294,w317,w364],[w89,w158,w209,w294,w317,w320],[w209,w234,w294,w317,w320,w337,w364],[w21,w209,w234,w294,w317,w320,w364],[w39,w158,w209,w234,w317,w320,w364],[w40,w158,w209,w234,w294,w320,w364],[w40,w158,w209,w234,w294,w364],[w159,w169,w209,w234,w294,w323,w364],[w159,w209,w234,w246,w294,w323,w364],[w80,w150,w209,w234,w294,w323,w364],[w154,w209,w234,w246,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_22 : LevelN true n71_T 6 n71_d6_22 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x2419de8f97bbc9,0x2d10a1181a242,0x4f059d02de6085,0x4ce08c1197eafc,0x2fb5fcb397e2ce,0x2ce5f8bf153aff,0x39072b357e2cd,0x3036060e581b03,0x2fb5f42081a034,0x4f1599031e6957,0x4cf600bf57eb00,0x1ac5fec09812cc,0x2cc598b317eacc,0x2fd072c20e4afd,0x2d4482c26792d4,0x30b4e89096a4f3,0x1ac4f0909862fd,0x2fd61f3c98730d,0x2f400cbe921241,0x2f45fac2187cf3,0x1b07e0fc42084,0x31162006587cf4,0x3d000cbd0032f4,0x4f5624c3d87c0d,0x30f61ec3d894ed,0x84042c4937312,0x4f75893d98a051,0x4f813028c4a884,0x511300844ab17,0xa30421c823895,0xc6c28928]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_23 : List (List Nat) := [[w80,w134,w209,w234,w294,w323,w364],[w158,w169,w209,w234,w245,w294,w364],[w80,w124,w158,w209,w234,w294,w364],[w80,w126,w158,w209,w234,w294,w323],[w158,w169,w209,w234,w294,w320,w364],[w80,w158,w209,w234,w244,w294,w364],[w80,w82,w158,w209,w234,w294,w364],[w68,w80,w158,w234,w294,w323,w364],[w80,w158,w209,w234,w294,w331,w364],[w158,w209,w234,w294,w320,w331,w364],[w158,w209,w234,w294,w331,w364],[w14,w158,w209,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_23 : LevelN true n71_T 6 n71_d6_23 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x720a24a042072,0x242590c700c4de,0x519ecc711e89a,0x519ef22553072,0x4fa63b229214f9,0x31e44c9081a241,0x725900e590b20,0x6030b219109a,0x4f803090964323,0x32591690a7d851,0x1864cc8993039,0x40e7a2c9c034fc,0x4d110821194328,0x3269dc0fc1fce0,0x1e650ca00d819,0x6642c9929020,0x3215f401993006,0x13f593806]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_24 : List (List Nat) := [[w80,w209,w234,w294,w320,w337,w364],[w21,w80,w209,w234,w294,w320,w364],[w80,w158,w209,w234,w320,w360,w364],[w39,w80,w158,w209,w234,w320,w364],[w158,w164,w209,w234,w294,w320],[w158,w209,w224,w234,w294,w320],[w47,w158,w209,w234,w294,w320],[w158,w209,w234,w294,w315,w320],[w143,w184,w234,w294,w323,w364],[w131,w184,w234,w294,w323,w364],[w158,w184,w234,w275,w294,w323,w364],[w27,w209,w234,w294,w337,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_24 : LevelN true n71_T 6 n71_d6_24 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x2424833f67e241,0x32b6553fe7f274,0x241482cb13c242,0x32265ccb67f242,0xb20a73fd2932d,0x3d418814c298b2,0x33166ccd8620c4,0x2df072cc521242,0xb34a494939333,0x3361882d009812,0xab156cdc62053,0x4107accbd978c4,0x33a680d00590b2,0x534a4ce921242,0x33b678cf271252,0x39682c9d7d2fa,0x2cc68007c0f33d,0x53670ce1a0340,0x2521642c8298b2,0x34255e0e41cae7,0x531ae04c090d6,0x42f1be37ded0df,0x24268a14c29853,0x2520a637da2a42,0xdf19e33da40df,0x242484d1da38cf,0x50069cd3a08bdb,0x391640e459501,0x349484909a48b2,0x34e28a5141c853,0x1a13420e59e839,0x34f48490993b4c,0xe71cc06da801a,0xe61cc39a810e6,0xe61cc3987302e,0x510500ac7302e,0x640c8738dd08f,0xe66aad55aab55,0xe705c39e818e6,0x5041ce0b8738e7,0x11923248c28851,0x5040be17c2f85f,0x35d482d58738e6,0x4d639327e829c9,0x35f07b4196a2d4,0x3626c201c1eb60,0x3636c72803c807,0x3cb64]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_25 : List (List Nat) := [[w204,w209,w234,w294,w320,w364],[w209,w234,w294,w337,w355,w364],[w87,w209,w234,w294,w320,w364],[w209,w234,w294,w337,w360,w364],[w39,w209,w234,w294,w337,w364],[w203,w209,w234,w294,w320,w364],[w209,w234,w237,w294,w320,w364],[w19,w27,w209,w234,w294,w320,w364],[w15,w27,w209,w234,w294,w320,w364],[w158,w209,w234,w239,w294,w320,w364],[w158,w209,w234,w290,w294,w320,w364],[w27,w158,w209,w234,w294,w360,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_25 : LevelN true n71_T 6 n71_d6_25 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x790720e4768b2,0x2aa0f229c530a6,0x799ae23c538a6,0x7911a1e43c879,0x2aa5541e43c879,0x50811eaaa8388d,0xec1d8aa84788d,0x3660f327c3cd09,0x368392905b3b66,0x3d5a93f56a50a,0x36c00edac1eb6a,0xb2a160e403b6d,0x1af39e73ce4987,0x3935e73db71c9,0x396dc714e250c,0x1c9392710e49c9,0x1c9392db8e49c9,0x1e16dc714e250d,0x156a10b526c1e1,0x2420f2b503cd0e,0x50d2ad3f96a36f,0x36fa1e7256a1c9,0x2d46e0558ab242,0x36f6de909b7ad4,0x3736e40f5b883d,0x3746dedcc03807,0x5100f21e66b007,0x4fda2744a889c9,0x375482724e4d14,0x707adc9b883d,0x4ff9e401dba373,0x3d6eedddbb376,0xed2600e41c8a7,0x1521dade098123,0x1212a539ca94a1,0x2764ec548a9152,0x1534ec48c91a76,0x3792e60e68a953,0x1b13625c81e9af,0x1876f4620c39b1,0x1ae6f25cc1c988,0xa70f2484769ae,0x15211a29c47b7b,0x3d246df07687d,0x37e032df6828b2,0x3d164fb5bf019,0x206fe081bfd06,0x2d1a2c0b4ab516,0x2736df7b7f]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6_26 : List (List Nat) := [[w158,w205,w209,w234,w294,w320,w364],[w158,w209,w234,w294,w355,w360,w364],[w158,w209,w234,w292,w294,w320,w364],[w158,w206,w209,w234,w294,w320,w364],[w88,w158,w209,w234,w294,w320,w364],[w158,w200,w209,w234,w294,w320,w364],[w39,w158,w209,w240,w294,w320,w364],[w158,w209,w234,w240,w294,w320,w364],[w158,w209,w240,w294,w320,w364],[w39,w158,w209,w228,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_26 : LevelN true n71_T 6 n71_d6_26 :=
  levelStep_fast (nl := 396) (nx := n71_x5) (hintWords 2048 5 [0x147054241e8b2,0x1567063c80a382,0x3117080b68b9ac,0x384a140f45901a,0x3f0a2e081c2020,0x2af0220514d50e,0x1c032c85c385b,0x510828ca287b27,0xf6028b2c0a2cb,0x2fa5f4e29c4b88,0x30fa240e529511,0x195e80641cb0f,0x308a31055f8af4,0x38b716c2184513,0x5199d13717eb8b,0x4f461ee2d7eb08,0x252714e29c5afd,0x3285f4be97d2fa,0x4a5451c4b89]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6 : List (List Nat) := ((((n71_d6_0 ++ (n71_d6_1 ++ n71_d6_2)) ++ (n71_d6_3 ++ (n71_d6_4 ++ n71_d6_5))) ++ ((n71_d6_6 ++ (n71_d6_7 ++ n71_d6_8)) ++ ((n71_d6_9 ++ n71_d6_10) ++ (n71_d6_11 ++ n71_d6_12)))) ++ (((n71_d6_13 ++ (n71_d6_14 ++ n71_d6_15)) ++ ((n71_d6_16 ++ n71_d6_17) ++ (n71_d6_18 ++ n71_d6_19))) ++ ((n71_d6_20 ++ (n71_d6_21 ++ n71_d6_22)) ++ ((n71_d6_23 ++ n71_d6_24) ++ (n71_d6_25 ++ n71_d6_26)))))
theorem n71_l6 : LevelN true n71_T 6 n71_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n71_l6_0 (LevelN_append n71_l6_1 n71_l6_2)) (LevelN_append n71_l6_3 (LevelN_append n71_l6_4 n71_l6_5))) (LevelN_append (LevelN_append n71_l6_6 (LevelN_append n71_l6_7 n71_l6_8)) (LevelN_append (LevelN_append n71_l6_9 n71_l6_10) (LevelN_append n71_l6_11 n71_l6_12)))) (LevelN_append (LevelN_append (LevelN_append n71_l6_13 (LevelN_append n71_l6_14 n71_l6_15)) (LevelN_append (LevelN_append n71_l6_16 n71_l6_17) (LevelN_append n71_l6_18 n71_l6_19))) (LevelN_append (LevelN_append n71_l6_20 (LevelN_append n71_l6_21 n71_l6_22)) (LevelN_append (LevelN_append n71_l6_23 n71_l6_24) (LevelN_append n71_l6_25 n71_l6_26)))))
def n71_x6 := toC16 n71_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len6 : 322 = n71_d6.length := by decide +kernel
def n71_d7_0 : List (List Nat) := [[w209,w234,w263,w294,w323,w364],[w144,w183,w234,w294,w323,w364],[w144,w209,w234,w294,w317,w323,w364],[w80,w144,w209,w234,w294,w323,w364],[w89,w144,w209,w234,w294,w323,w364],[w53,w144,w209,w234,w294,w364],[w144,w209,w234,w293,w294,w323,w364],[w58,w144,w209,w234,w294,w323,w364],[w144,w209,w234,w294,w320,w364],[w209,w234,w257,w294,w323,w364],[w71,w132,w234,w294,w323,w364],[w132,w209,w234,w294,w317,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_0 : LevelN true n71_T 7 n71_d7_0 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 1024 6 [0x88220882208822,0x88250902208c22,0x882208822e3822,0x88300c0300c030,0x882a0882208822,0xc8320c8210c421,0xc0300c0320c032,0xc8320c8300c030,0xb4330b4330cc32,0xc0300c0330c033,0xd02a0d02a0cc30,0xc0300c0300c033,0xc3910a82ae438f,0xac300c0300c392,0xac2b1002d0ac2b,0xaf8e0ac2b0ac2b,0xb42b0ac2b0ac2b,0x1042b0ac2b0ac2d,0xac2b1044110441,0x1082b0ac2b0b82b,0xff9510847e5393,0x11044110441643f,0x1385e13847e5844,0x10b9819042e5c5e,0x1104410844e6447,0xe68421384211044,0x190441104411044,0x1904e1384e13847,0x1104411044e6c44,0x1fc7f0c87f2007f,0x847f1fc2d0b47f,0x847f0842d0b47f,0x1187f2087f2047f,0x11846e606411846,0xfc460ff9c19046,0x1a446118860fc46,0x19087190320c832,0xc8862183221832,0x1a4642183222b9d,0x21800e788619069,0xe7c8f1908600000,0xe80641785e1905e,0x257a2257a108486,0xfc3f2682108495,0x21c9b0c8861909a,0x21fa30000000087,0x2548f1785e23fa4,0xb42d254950c89e,0x254a3254a225495,0x2889a26b9911c9a,0xc8640c8742689a,0x1d064288a20c832,0x2908f084a2e9474,0x2ac21084a4293a6,0x2ac8f0fc3f0fcab,0x1906423cb517ba7,0xb62dba8,0x290bc0cba92d88f,0x1d8a429032290b8,0xd034290a42f8a4,0x2acbe2af9a290a4,0xcb9d2ac5e2acab,0xc832178322f832,0x2fbaa178be23cbe,0xe0380e0380e0be,0xfc3f1745d17438,0xc8a11905d0fc5d,0xc8a119064,0x190c53146419000,0xe038004380e3ab,0xe0380e0380e38f,0xe0380e0380e038,0x1745d1745d0e038,0x1745d1745d1905d,0x174ca1745d1745d,0x3289f1909f1909f,0x190ca3286423c9f,0x32c2132f9031ccb,0x32c2132c21eb08f,0x32cce32ccb0b4cb,0xfccf32ccb0d0cb,0xffad23ccf0fccf,0x33ccf33cd833c47,0x23c32eb83233c5e,0x3645e24c9336093,0x23c0000000360d8,0x190d832464ebcd8,0x178d81905e1785e,0x38064084d8363b0,0x39421084e0383b1,0x394640fc3f0fce5,0x17832193b30cbb2,0x32400190c9190e8,0x380d8190c900000,0x3802d380e0e44e9,0x190e00d0e03a8e0,0x3ac5e394e53a8e5,0x1785e190643a8ea,0x43d0f4ea1785e,0xf43d0f7920f43d,0xf43d0f43d0f43d,0xf43d0f7b5ed03d,0xf4340f43d0f43d,0x1ec7b1ec3d0f43d,0x1ec7b1ef9b1ec7b,0xfc7b0fc7b1ec7b,0x1ec7b0fc7bed87b,0x1785e1ec7b1ec7b,0xfba50fba00f87b,0xf88d0c83eedc32,0x237aa1783e1785e,0x17864237b9193b8,0x5e1785e17bb0,0x3e0f83e0f800000,0x3e8f83e4f83e0f8,0x3e0f83e0f83e031,0x3e0fb3ecfb3ecfb,0x94843e0f83e0f8,0x3f0fc0ccfc3f084,0x3ecfb3ecfc3ecfc,0x3f0fc3f4fc3f0fb,0xb4330b4330ccfc,0x3ecfb3ec333ec33,0xd0fd0d0fd0ccfb,0x3ecfb3ecfb3ec33,0x3efbc3f4fdeefba,0x414fb3ecfb3efbd,0xfd050850608505,0xefd08ef90841c3f,0xf010b42d0b42d0b,0x41505f050f43d08,0x415054150541505,0x425094250941505,0x415114150541509,0x3f0fc3f0fc41505,0x42509425093f109,0x425093f0fc3f0fc,0x45bc3f090942509,0x42509f1509f1116,0x3f0662047f42509,0x1982d1986619833,0xb42d1988419866,0x198801988419884,0x3f0461184619882,0x1183f1184611846,0x3f0fc3f0464603f,0x3f1183f11946919,0x3f11df18fc46118,0x461194791e46518,0x4600100518007c7,0x47119473c848d19,0x463c94651c]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_1 : List (List Nat) := [[w80,w132,w209,w234,w294,w323,w364],[w89,w132,w209,w234,w294,w323,w364],[w53,w132,w209,w234,w294,w364],[w132,w209,w234,w293,w294,w323,w364],[w58,w132,w209,w234,w294,w323,w364],[w132,w209,w234,w294,w320,w364],[w176,w209,w234,w294,w323,w364],[w183,w209,w234,w266,w294,w323,w364],[w46,w209,w234,w266,w294,w323,w364],[w208,w209,w234,w266,w294,w323,w364],[w53,w209,w234,w266,w294,w364],[w209,w234,w266,w293,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_1 : LevelN true n71_T 7 n71_d7_1 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 1024 6 [0x1c872f2c72f2884,0x2683f0fc9a21084,0x4691a4a8fc46119,0xf351af300100401,0x2889548d1c47123,0x1c8720b4721c8fc,0x2687228c7227872,0x3f09a2789a268fc,0x2789e3f0fc3f119,0x2109ef392e4b919,0x210751d7cf1d523,0x470ab0fc3f2ac84,0x4d7d04651948d34,0x4d5230040100535,0x3f0be291393f3d1,0x1d4752e0751d875,0x2e0fc2ac751d434,0x3f0fcf18ab2acab,0x2e0fc3f11c3f0b8,0x2e0b8f491c2e123,0x401004010040100,0x1743f1743f1745d,0x3f12d465193f12d,0x4f5194640100401,0x380e3d34653d,0x40100403ba40100,0x401004010040100,0x1745d1745d40100,0x1745d1745d177c2,0x465011745d1745d,0x48d015010146501,0x338cb4654050119,0xf512350484507bb,0x5042d5048450484,0x505410d141504c7,0xfccf0fccff0ccf,0xf54fc33ccf33d44,0x409025110248cfc,0x401511445191c,0x4fd19f594448c01,0x4651c4711c46544,0x21144513d747144,0x2114a52bd852919,0xfc3f0fce539484,0x467da3f3d939519,0x4653f46550470fc,0x4653f004014fc01,0xb54aef0ea38144,0x3954a0d14a3a54a,0x3a4e9544e53a7c4,0x4711c4711c46519,0x2c8b20003d0f4e9,0x2c8b22c8b22cbbd,0xf6cb22c8b22c8b2,0x2c8b22c8b22c8b2,0x2c8b22c8b20d0b2,0x1efc51ec7b1ec7b,0x1ec7b1ec7b1ec7b,0x1ec7b0fc7b1ec3f,0xf25041ec7b1ec7b,0x413dc3f104f3904,0x4111c47104484fc,0xf7919f7521f491c,0x4711cf5d1c46521,0x21001004014711c,0x560300882209484,0x1442df7c5108831,0x8c2308c23f802d,0x5883458851f8423,0x882208822f8834,0x8822f8c2208832,0x8c2308c2308822,0x88220882308c23,0xc8320896208822,0x8c230c8230c832,0xc8320c83208c23,0xf902308c2308c23,0xf9c23f996258be5,0x5a16708c2308c23,0x5916455d695a557,0xfa564fa08421084,0x8025c1705bc22,0x5d973fad70fa802,0x590225a4225cd76,0x59c2208964593e3,0x5d578088225dc22,0x591775a5695a42b,0x59177591640b564,0xfb1785e1675dc2e,0x5e57955d7059d77,0x5a8840b56a0b557,0x5a17a0896a21084,0x5a1670080200968,0x89735d97659fed,0x5fc220882259d6a,0x5e5795e5805f422,0x5a96a0b56a5a97f,0x609675fd815a97f,0x55d835d97ffb982,0x211856155761184,0x5cfef6157321084,0x98a62bf059d67,0x8bf16297300802,0x8822641850898c,0x61191638225d822,0x615926158461190,0xd0346158561590,0x643f25d9905cd90,0x88350883559d90,0x661986615766167,0x401004010040157,0x59d670080200900,0xdd98fcd6766599,0x40100f91000dd98,0xdd670dd6740100,0xc380dd9d0dd73,0x661986619866038,0x401004019866198,0x59d004010040100,0x5cd41f95676759d,0x669a067c22fd022,0x685a155da155ccb,0x50484505a16859f,0x50484fd57350484,0x50541505a35042d,0x99f67da45d834,0x59ff667d7300802,0x5d9765d96767d9c,0x67d9ffdd7667d67]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_2 : List (List Nat) := [[w58,w209,w234,w266,w294,w323,w364],[w209,w234,w266,w294,w320,w364],[w170,w209,w234,w294,w323,w364],[w65,w183,w209,w234,w294,w323,w364],[w46,w65,w209,w234,w294,w323,w364],[w65,w208,w209,w234,w294,w323,w364],[w53,w65,w209,w234,w294,w364],[w65,w209,w234,w293,w294,w323,w364],[w58,w65,w209,w234,w294,w323,w364],[w65,w209,w234,w294,w320,w364],[w71,w209,w234,w294,w305,w323,w364],[w194,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_2 : LevelN true n71_T 7 n71_d7_2 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x22044088b3967,0x1a72aefe5fc167,0x84294528ab9a7,0x3fa29459c42084,0x16733859cd4976,0x19c004008ce002,0x1aa294f98cf967,0x1aa34e380d59a6,0x14a3545281694a,0x1762ce59cd5034,0x1ac3545d8bb176,0x3e71640e8d603a,0x3ec1642c8590b2,0x3a2e40e9f703a,0x1760440e9fd822,0x3a2ec5d81d3f2,0x1ac3580f40183d,0x1ac2ae6b0d61ac,0x1ac3586b0ab9ac,0xb23586b0d61ac,0xb21642c8590b2,0x3fc1642c8590b2,0xb21642c8590b2,0x1721642c81a0b2,0x1672e4ff8b3bfd,0x1762ec5d9fb976,0x2100400801176,0xfb1f03e018821,0x3ff0a23e0129b2,0xf98000b42882d,0x4011f23e47c8f9,0x343720d0dc851,0xf81f03e07c402,0xf81f03e07c0fc,0xf91f23e47c8f8,0xf81f03e07c0f9,0xfc1f83f07e0f8,0xf91f23e47e0f9,0xfc1f83f07e0f9,0xf91f23e47c8f9,0x4053726e602403,0xf91f23e6030f9,0x4070a20ac108f9,0x2b05608415821,0x2b1f00ac1582b,0x2b0560b415977,0x1c00560b815975,0x332d2144ab9c1,0xf82ae55cb4969,0x300670ce19c2,0x1c581070c28803,0x1691f0714e39c7,0x1c31f07007c0f8,0x1692d27207c0f8,0x1c838070ce1969,0x2130070e049c8,0x2d3000b4c0021,0x1792ae70ce0021,0x1c13963e0ab979,0x1c000600c019c1,0x1c738e702051c1,0x17f3003e0c01c5,0x17d30060016980,0xf8380600c0980,0x1791f05f47c0f8,0x1c02fa5f4bc979,0x212fb02ce69cd,0x191043030e2991,0x1911f0644c8821,0x19131c644c9190,0x1913220d01a191,0x18438a55ce89c7,0x1572ae610c2033,0x1d281a700e01c5,0x1c500600c019d2,0x1d23a83e2071d2,0xf838e3e07c0f8,0x1d2308610e9184,0x1d281e71ce91c5,0x380700e01c1d2,0xf838c7001c038,0x1573307007c1c6,0x32ae660cc198,0x1d738070001803,0x38071040e01d7,0x388060e01c038,0x380700e001038,0x380700e01c038,0x1c01fe6607f998,0xff38a3fce00ff,0x1983306607f9d9,0x198330660cc198,0xcb380764ec9c0,0xcb04268c65c04,0x21196086089c5,0xcb1960b4658cb,0xcb06832c6599a,0xf80a23e0e28cb,0x15734255cee1db,0x1a134276cd09a1,0x33b676cee9c7,0x4123b671401803,0x1c738076cec1c0,0x1c73b6700e39c7,0x1c004276cedc13,0x211c03820a0e0,0xf81f0700e0021,0x15782a144e00f8,0x1a734e0ccd39c0,0x1c03be71cab957,0x33b000ce01d8,0xe03b6700ec003,0x2d1c06a870405,0x341c06ac700e0,0x1ab34e780d58e0,0x1c738e700e01ab,0x3d07a6ace39c7,0x3d80c0f41e83d,0x3d07a0f40103d,0x41607a0f41e83d,0x3d07a0f41ec17,0x3d0680f41e83d,0x1033580f41e83d,0x40b207024819ac,0x4181f040ce2103,0x10381e71c7c103,0x1ac35840ce39c7,0x1ac2ae6b0d61ac,0x1ac3586b0ab9ac,0x1c43586b0d61ac,0x1c0389068e0419,0x1c738e71e099c7,0x1e400600c019c7,0x2d3ce798379e5,0x3320a0ccf382d,0x10510821082884,0x1e93d0010021e8,0x6f3c87a4f51ea,0x6f0de79c3786f,0x1ef20a4160d905,0x1e43c87c0379ef,0x10520c7c4f2105,0x1ee24e21042111,0x1ee06614419c1c,0x970562583786f,0x400801002006f,0x343da0d0f6851,0x6f0de7b837c1d,0x6f0de1be0d86f,0x2d0de1bc3782d,0x400801003786f,0x4008010020040,0x6f0de1be0f06f,0x2d3dc1bc379ed,0x4083e0b4f702d,0x1ed3dc10020040,0x40080102101ee,0x2d3da7b416840,0x8010020040]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_3 : List (List Nat) := [[w194,w234,w294,w323,w364],[w208,w209,w234,w294,w305,w323,w364],[w80,w209,w234,w305,w323,w364],[w84,w209,w234,w294,w323,w364],[w89,w209,w234,w294,w305,w323,w364],[w190,w209,w234,w294,w323,w364],[w209,w234,w241,w294,w323,w364],[w45,w71,w209,w234,w294,w323,w364],[w45,w208,w209,w234,w294,w323,w364],[w45,w89,w209,w234,w294,w323,w364],[w67,w158,w209,w234,w294,w323,w364],[w71,w158,w209,w234,w294,w298,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_3 : LevelN true n71_T 7 n71_d7_3 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x2d3dd08a109ee,0x400801bc1582d,0x1ed3db08c20040,0x1ee05a0b4f7424,0x400801021282d,0x4263dc7b4f7040,0x2d08010020040,0x400800b4f69ed,0x1e44087a820040,0x2d324790f4c27,0x8430a614c902d,0x42830a7a442084,0x6f41201002209,0x18583c61437a0a,0x6f3d41bc37985,0x20b85461614992,0x3430a6450620b,0x1f63ec83906a0d,0x724220b4f242b,0x21342684c39212,0x42c42885107213,0x723f2790fc9e4,0x720e50943941f,0x20f41e1c839072,0x2103f30a507a0f,0x720e41c8391f9,0x1e441e83d07a0f,0x20f41e790f21e4,0x720e41c907a0f,0x20f41e1c851872,0x1ff0660cd07a0f,0x841090b4199ff,0x9537c790f216b,0x21742e85cf21bf,0x21806886019a17,0x1e43fe79019834,0x1ff05a7fc169ff,0x42a42e85d0ba17,0x1e43c87fd0c1ff,0x2173c8790f202d,0x1e43c885d0ba17,0x2173c8790f2218,0x21805a85d0ba17,0x21742e85c16a18,0x42e0de1bcf4a17,0x2d05a1d90d1ea,0x841081d43a876,0x21d85e1d4f4884,0x21e3c887402004,0x750eb0983ac20,0x753c8790fd1fa,0x1e43c87a8f21e4,0x2200681d45221f,0x22112e08410a20,0x22106614419c30,0x1272c849838070,0x22244488911070,0x344460d111851,0x700e01c038431,0x700e01c038432,0x2224441c016870,0x700e01c111222,0x2d4421c111870,0x22244488816a21,0x43344288d10a22,0x2d44488911222,0x2224440b511a23,0x21244a84911222,0x3344b0d019a25,0x2d44a0b512833,0x22744e89d13a25,0x2144a8a112c35,0x2d424848109bf,0x22744e84909212,0x21242484913a27,0x2122d61c909212,0x22744e89d0916c,0x2280688a019a27,0x22744e89c19834,0x2d4508a016a27,0x2144e89d13a27,0x10604241810906,0x10620c41819833,0x10620c84a19070,0x11120c418f89ef,0x7045284883106,0x1e705a0b4f3a2a,0x22c45601402a2b,0x704248b116a2d,0x22b0e079c38070,0x1910428b83822b,0x213220861b22c,0x19186a1c0c8991,0x19132283106991,0x23345a644c8834,0x1924248b21ba12,0x546c6481682d,0x7046e1c11b005,0x2384701c116870,0x22c1480851b236,0xa404229010c38,0xa414884a198a4,0x341482910fa20,0x700e08b0520a4,0x2d0ec8e516851,0x500a8e83b02d,0x23c4788ed0923a,0x23a42484916a12,0x841080cc10a3a,0x3304208419884,0x3347c8f819a3d,0x600c9012023f,0x3348290019806,0x9a1349081a034,0x1e73ce90cb4969,0x24448890d20243,0x1694882684d240,0x24448879d20240,0x550660cd20439,0x43a48a8fc16833,0x1570a2414833be,0x3ce02c2aa48]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_4 : List (List Nat) := [[w71,w158,w209,w234,w249,w294,w323,w364],[w158,w209,w234,w249,w294,w323,w364],[w71,w158,w209,w234,w251,w294,w364],[w158,w209,w234,w251,w294,w364],[w71,w158,w209,w234,w252,w294,w323,w364],[w71,w158,w183,w234,w294,w323,w364],[w53,w71,w158,w209,w234,w294,w364],[w71,w158,w209,w234,w293,w294,w323,w364],[w58,w71,w158,w209,w234,w294,w323,w364],[w71,w158,w209,w234,w294,w320,w364],[w183,w209,w221,w234,w294,w323,w364],[w94,w183,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_4 : LevelN true n71_T 7 n71_d7_4 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x3306691419833,0x10620aefe1da3f,0xb49414524157,0x24b4969292543c,0x2110893042021,0x1e73ce21010a4c,0x24e49a93524a3f,0x24a4940412780e,0x1549a9292523f,0x24b4969440ba50,0x23f4800cd1fa4b,0x24c00c0180323f,0x3406893120a3f,0x43d49879d1fa42,0x3321a0cd1fc3e,0x10d0664301990c,0xb21c43887247,0x338740cc0300b,0x2424a694c19c3b,0x3c021c4308610e,0x10587e41523a47,0x10e21c91c82851,0xb01602d2390e,0x25321c4382880b,0x4403ce79c0580b,0x10d21843886c41,0x2472184348710c,0x10c21a4312390d,0x24121a21120884,0x10d2184344210c,0x10c21a4308690c,0x10e21c02c8710e,0x601602c0300b,0x10e21c4388710e,0x60164388710e,0x24721c0180580b,0x24748e91d23a47,0x2d48290523a47,0x24148290416a41,0x24248490529a53,0x3306690929a53,0x1110669092da58,0x1574b241882bc1,0x44088710888a5c,0x2c0560ac1600b,0x2d4c25a4ab82b,0x2d0a29881f957,0x2e0a298c2882d,0x5120a1448282e,0x1e74c85a4b4905,0x2664c8995321e7,0x1572d2144aba66,0x514ca9952403f,0x16922244622265,0x1e74ca994b4969,0x2d4cb11533266,0x1e705b11e231e7,0x5d20a414f382d,0x1573ce0fc1f83f,0x4483ce02c05957,0x362000e01c036,0x93300e080100,0x2d05a79c0505d,0x2424d69ad211e7,0x3c20ba4508a05d,0x5d0ba660cc198,0x26c0ba174f385d,0x338920cca08cb,0x24203a93016a4c,0x10620af0d21034,0x44a01633c2883f,0x3305b13016c4b,0x330a20fc83105,0x14a1c002cf3957,0x3c44840821e82d,0xb207a0f41c8e5,0x1ac07a2c859039,0x26e8720283d809,0x44e89a9061f26e,0x2414831022844f,0x11106890888839,0x1150f64441a034,0x1ac358f143d915,0x1058a441628905,0x1ac22a44488915,0x7b88a1ec3d87b,0x3f8a60fc3d83f,0x1112221ec3d87b,0x1e73586b0ab957,0xb016446259e7,0x27d0569f4b527c,0x6f37a9322a1bd,0x27e4fc9f93f15a,0x6f8aa9fd3fa4c,0x6f05659016964,0x6f4f81bc37851,0x1640a25913f86f,0x2e2c859141281,0x2b4fe9fd26456,0x2b0560ad3f27e,0x2b05715c3802b,0x2b4fa0ad41281,0x2830560ac1702b,0x16e499160b7180,0x27d4fa9f414070,0x45950aa152627d,0x2830e01c028870,0x24c8b4a1438070,0x142a85]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_5 : List (List Nat) := [[w158,w183,w209,w234,w274,w294,w323,w364],[w158,w183,w209,w274,w294,w323,w364],[w158,w209,w234,w274,w294,w323,w364],[w158,w209,w274,w294,w323,w364],[w98,w158,w183,w209,w294,w323,w364],[w113,w158,w183,w209,w234,w294,w364],[w113,w158,w209,w234,w294,w364],[w114,w158,w183,w209,w234,w294,w323,w364],[w158,w183,w209,w234,w317,w323,w364],[w80,w158,w183,w209,w234,w323,w364],[w89,w158,w183,w209,w234,w294,w323,w364],[w158,w183,w209,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_5 : LevelN true n71_T 7 n71_d7_5 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x1640a2e4e2c454,0x2872d20ccb482b,0x2620a211a2da3e,0x23e2d29302302d,0x45d01b1701fa89,0x28c086a302182e,0x46086e5023043,0x4f5188f94628c,0x16950e1181304f,0x23e47c11823287,0x23e4988f91f23e,0x45f09e13d2645e,0x2608c11813046,0x4f08c1191f046,0x46147d18023046,0x4f09e0991f462,0x4308c1191f463,0x332d210cb4a8c,0x8406621010a8c,0x28c10808419821,0x28c47ca3013026,0x4608c1182784f,0xc52202948046,0x24009e1182323e,0x332d2118b4833,0x23e47c5a51f169,0x4f2d28f91f23e,0x1702ca4819969,0x64828f819a51,0x3347c0180323e,0x340660d121242,0x4f04c8f819834,0x460868fa3204f,0x4308ca3021a8c,0x28c086a3021a8c,0x23e518a3021a8c,0x28c47c8f91f23e,0x4f08613d46043,0x4608c1182328c,0x23e08c1182323e,0x4647c8f91f23e,0x4f08c11823046,0x462d211823046,0x23e47c8fa32a3e,0x4f09f19e3323e,0x23e47c8f819c68,0x4f4980991f23e,0x23e04c13c2784f,0x23e47c8f91f469,0x23e47c5a4b4969,0x1690aa5a4b4855,0x2960a0a5828287,0x550a0e542a850,0x5652ca1d4b296,0x550aa15413856,0x28750ea1d43a87,0x564991a943a4c,0x270aa15635856,0x560aa15543855,0x46c0ac15813a87,0xd01a590b2287,0x1692d203406806,0x5a8dd1b40680d,0x5d0b45c42d171,0x517d41742d396,0x1740baa74b8971,0x24c49917a2da4c,0x24c0ba17635174,0x510ba90934268,0x5d0baa742e85d,0x2684d093237a68,0x842e2210b885a,0xd00c0342e85a,0x2412ae5d006806,0xd0ba55cba241,0x24101a01806806,0x2424829a134241,0x1710b45c42e85a,0x5a7d65c42d05d,0x1712e2168b8c08,0x1710b45c4b885a,0x5d0ba174b885a,0x5d01a1762205d,0x5d0ba1742e85d,0x29d2e81753405d,0x1744d05d126174,0x29d4d09a126242,0x2e536a6815964,0x45501b1b41fa9c,0x29e8d717dcbc59,0x2e05c0b926242,0x668b419a2b066,0x46090e6023048,0x2d05a590b4969,0x670cea7d44964,0x16908c55d5002d,0x2a1496154ab957,0x4608c2084146f,0x4607e118b4846,0x4608ca241f82d,0x2892d20b551067,0x4702d2a2544969,0x2d05c0b54482d,0x164498a263882e,0x2a307e26926164,0x3f07e268ab83f,0x24c544a2416a4c,0x724981c81702e,0x3991341c43924c,0x2a42d25a44d071,0x2a605a1cc39aa5,0x1572ae5a526157,0x9a14628d262a4,0x7313426952169,0x1645491c952169,0x24c0671cc1982b,0xd4980b42883f,0x337342903ac74,0x2420689080e157,0x3d1640f63ac70,0x787361ec3c0b2,0x2a9553025f607b,0x1648ee5923b164,0x26e5520b8172a9,0x4698c918cd600f,0x7b3586b236439,0x47a8f31e120810,0x25248290636c7b,0x3405c0d12102e,0x7b88a1ec17034,0x7b07e1ed3707b,0x7b0f60fe3e03f,0x4728e20b81707b,0x2d8ea0b8b4969,0x25205b1f816c7d,0xd05c0b81702e,13]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_6 : List (List Nat) := [[w158,w209,w234,w243,w294,w323,w364],[w158,w209,w234,w294,w300,w364],[w158,w209,w234,w294,w301,w323],[w46,w80,w158,w209,w234,w323,w364],[w46,w89,w158,w209,w234,w294,w323,w364],[w46,w158,w209,w234,w294,w320,w364],[w158,w209,w234,w284,w294,w323,w364],[w103,w158,w209,w234,w294,w323,w364],[w106,w158,w209,w234,w294,w364],[w158,w208,w209,w234,w294,w317,w323,w364],[w80,w158,w208,w209,w234,w294,w323,w364],[w158,w208,w209,w234,w294,w320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_6 : LevelN true n71_T 7 n71_d7_6 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x212f25e44d09a,0x8404221010833,0x2d05aadc42033,0x2b9572add5c2b7,0x2400148f44d09a,0x9a5702681680c,0x1792f20b416a91,0x18576ae80aab8,0x2b800c9055c033,0x34484ae003006,0x2b905aae019834,0x2bc2fcae23fab9,0x17e5785f0bf17c,0x17c8145f9f697c,0x17e05a5f0be17e,0x17c2fc5f0be02d,0x2412fc21120884,0x17e2f85f84217c,0x2bc578af15e17c,0x2bc57803d5e2bc,0x601e03c0300f,0x2bd578af15e2bc,0x15757a0b55e82d,0x2bd48255d5ea41,0xf01e9095eabe,0x2d01caf00780f,0x2414820b55f2be,0x2bf4849055f2be,0xcf580afd600cf,0x2bf580afd602bf,0x2d57e0b5602c0,0x242580afd602c0,0x2c1582b01212bf,0xcf580b0560ac1,0xcf19e33c678cf,0xcf19e33c67ac1,0x2c1582b05608cf,0x2c205ab0867ac1,0x2425849096102d,0x2c1582b05612c1,0x18119e33c67ac1,0x2c1582b0467981,0x2425820b560ac1,0x24a582b0560ac1,0x7205a1c816ac3,0x1572aea9016872,0xa31460b416aa6,0x16a2d5200168a3,0x2c605a0fc1fc81,0x9a302606412c7,0x2c958e5e4bc89a,0x179134b1d652ca,0x48405ab1e41ac7,0x1c0ea2901982d,0x1802d49081a242,0x7690c03e4282d,0x3d1642c81ec87,0x26e8fe6b006a6e,0x26e4dc0383d9ac,0x2414dc9ba44c88,0x34068604c0a41,0x7b48460537034,0x2d35a702df707b,0x16a9165aa4516a,0x26e5a6604c0ad3,0x3f07e1ec3d87b,0x1799069b83d87b,0x26e05b21cc0979,0x1814dc0b64602d,0xf01e604c0981,0x2343088d16d2da,0x3310808419984,0x840420cc10884,0x2dc5b8b6e1bc27,0x2da5b4b716eadd,0x2db0189c8052de,0x2da5bab696d2da,0x1843080cc19adf,0x1845b6b6cc22db,0x2d498b74c2184,0x2415b60cc1982d,0x2db00c0196d806,0x184034b81702da,0x2db484b6d7081b,0x215b6b6e46add,0x24c1082104224c,0x1001cabc10821,0x1570660ccabae6,0x65d0ba173a4c,0x2415d093003006,0x2eb5d407c0f2e9,0x192325035f82eb,0x2ed5dabb1762e8,0x2eb5d0bad75aec,0x48e5d6bb575aeb,0x2ee5dcba17724c,0x2e85dabb4c92e8,0x18f5d0ba247aed,0x18f10862c4218b,0x602201808af0,0x24148255d78811,0x2d482904abaf1,0x145e090416a41,0x18f02204408811,0x2f031663cc5af0,0x40e31efc4c598f,0x18b31e62cc798b,0x18b31e62cc598f,0x2f05e0bc17818b,0x115e0bc1782f0,0x4905e2bc1782f0,0x2f15e4bc648af1,0x2f25e4bc9792f2,0x19130a6483f866,0x24291c0b4ab833,0x49002d2481682d,0x242022908c2184,0x3332261649834,0x24202290819c94,0x42912a1c921034,0x4959220612602d,0x1d54842c8ca1d5,0x7b32e2c8ca242,0x1970f6658cb996,0x19681e65df9196,0x19732c65ccb197,0x24232e908c2996,0x130681ecc2996,0x24248523521193,0x24248490921193,0x1102204647a42,0x7b00c04403006,0x7b0f61ec3d83f,0x110f61ec3d87b,0x2420f61ec1f87b,0x2e3926b8c1f87b,0x2e348461171c95,0x242484bd57a984,0x2f5]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_7 : List (List Nat) := [[w158,w196,w209,w234,w294,w323,w364],[w89,w158,w209,w294,w317,w323,w364],[w158,w209,w234,w294,w311,w364],[w158,w209,w234,w294,w314,w323],[w158,w209,w234,w294,w317,w320,w364],[w80,w159,w209,w234,w294,w323,w364],[w80,w154,w209,w234,w294,w323,w364],[w80,w158,w169,w209,w234,w294,w323,w364],[w158,w169,w209,w234,w294,w323,w364],[w80,w158,w209,w234,w245,w294,w364],[w158,w209,w234,w245,w294,w364],[w80,w158,w209,w234,w246,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_7 : LevelN true n71_T 7 n71_d7_7 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x2110814442021,0x4610621010851,0x1692d211841b9c,0x2905ee0b416af7,0x29105a21442af7,0x24047c8f823009,0x2f95f003406046,0x600ca4148010,0x242482a4028806,0x4608c9081a034,0x29005a11823169,0x2902d221423046,0x49610a21416a90,0x4608c0cc19a90,0x760ec0cc3b076,0x2fb5f42081a034,0x15792ebec19afb,0x300600f19ceafe,0x82104c0180301,0x3026021da38300,0x3012aebfd81302,0x3010ec20841076,0x3010682081a076,0x8b602c064c082,0x3c724022c9039e,0x304116c109008b,0x2d24048045920,0x8b2404801688b,0x8b10890442120,0x12011621090241,0x304094c109008b,0x4a05a1281684a,0x4a4820fc25241,0x4a60a1292103f,0x16608c100b304,0x30400c0580b006,0x16608c1182304,0x176080580b016,0x24105ac158282d,0x242482c1582a41,0x91120245cf890,0x90342244483c8,0x91122240489a1,0x911220b44802d,0x24212090848890,0x30660cc1983091,0x1a109a68448b06,0x4d05a1341684d,0x30609a90826a42,0x4d60cc1983306,0x1a1342685831a1,0x1a160c684d09a1,0x1a160cc1983306,0x1a1104208d09a1,0x30660cc1983306,0x30660c9098302d,0x1ac792e8183306,0xb207ac1d839ac,0x669321985903d,0x82104c1c3349a,0x26e8e249492b07,0x460f69b83dc96,0x1ac35820a49846,0x1574dc061371ac,0x1ac61055cab9ac,0x17930208d61ac,0x49b05a9b8169ac,0x821042093702d,0x26e48290537082,0x26e4dd2764e26e,0x341040d121082,0x31302c05841034,0x981300cd89895,0x3163c81998ac9e,0x33628c518a314,0x7294127d622c4,0x20f41e1c8f2072,0x24c1461c839318,0x1e43c8c54f2480,0x31412ac51622c4,0x3190a24a094033,0x313626c690907f,0x2c558a0cd89b13,0x954252884aca1,0x9563083d07895,0x951462544ab13,0x31942520526095,0x49e58ab1509212,0x23d1340cd8e051,0x1578561c84aca3,0x4a51472900c2a6,0x8404214410a4c,0x9a10814442021,0x22663a5e4bc89a,0x31e63a8f58ea26,0x2b801290019b1e,0xf01c93806291,0x600c8f51eb1f,0x2424828f428806,0x510680d01a051,0x24c2f226921242,0x23d2f22691e89a,0x4a663cc791323d,0x9d2584b04ea3d,0x20094628050033,0x603006100198,0x2c85900cccc198,0x198330f31d1a42,0x9a2584b039072,0x180312092609a,0x1833066100198,0x2c85912a253818,0x12c13a4b1d209d,0x9d3304b04ebcd,0x8425827496198,0x12c13a2109609d,0x9d2582749609d,0xa0330280cc12c,0xa04820fc50241,0xa04002812603f,0x18140b2050242,0x19800c0600c006,0x198330800cc198,0x198330660cc018,0x60300180c198,0x2c859090520818,0x2c859093121241,0x3216492864fa00,0x721460cd21325,0x32295226a16095,0x14606253957]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_8 : List (List Nat) := [[w80,w158,w209,w234,w294,w320,w364],[w158,w164,w209,w234,w294,w323,w364],[w158,w209,w224,w234,w294,w323,w364],[w158,w209,w227,w234,w294,w364],[w89,w158,w209,w234,w294,w320],[w158,w209,w234,w294,w295,w364],[w47,w158,w209,w234,w294,w323,w364],[w158,w209,w234,w294,w315,w323,w364],[w55,w158,w209,w234,w294,w364],[w158,w209,w234,w293,w294,w320],[w158,w184,w209,w234,w294,w323,w364],[w158,w184,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_8 : LevelN true n71_T 7 n71_d7_8 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x43907a2c85903d,0x164dd2983d87b,0x4ab9549040a9ac,0x24148329e56cac,0xa306890851839,0x3ce74a28c1a034,0x72652ca4d61ac,0x3290e52bc394ae,0x4838e4ca4518a3,0x1ac1472544d09a,0x1572ae6b0d626e,0x2d9600b4d61ac,0xa314694816cb1,0x21030060518a3,0x8404221010851,0x3a71562b042051,0x42e65ecbc558ac,0x332662cc598051,0x95be0cd98b32,0x2d49803139333,0x6660cc12602d,0x24166090803006,0xab02604855b34,0x5165e2ad9ab35,0x330156cc1980ab,0x32f1562ac55b32,0x242660cbd97b30,0x3306612c999330,0x24c108085e83a8,0x8404293010884,0x3390ec1d99c338,0x33a676ced9d33a,0x24c07e1441fa4c,0x33c678cf19cc85,0x3275f4be99d815,0x33967a0cc0bb38,0x24c00c01803339,0x1f03ccf920b39,0x3386701d99c33f,0x339670ce19cb38,0x33b672ced9d876,0x3a916ece59ccb3,0xb77a24d85b936,0x8426c2dc42136,0x2a716ea9c9b0b7,0x13616e4d85b936,0x13616e4d89b0b7,0x24107e2e920936,0x2a7174a9c1f8ba,0xba90c2ea3a0ba,0x1c174b345d2cd,0x6038a9c0e006,0x2d4820b520a41,0x1c03806553a41,0x49754ea9c0e01c,0x2a754ea9d53aa7,0x2cd038a9d53acd,0x13a17eb3566acd,0xbf1644e859242,0xc01809081ca42,0x1a0686b259242,0x24207290921039,0x60380700e4b3,0x1573580180e006,0x13c1824f1d50c1,0xc13584f060bd2,0xc12783049e1ac,0x2420ea4f06093c,0x1ac0ea4f1210c1,0xc48ea310d60c4,0xab188aa062487,0x1ac3582ac62242,0x1ac3586b0d6498,0x157358908d6157,0x242484aa00e1ac,0xc627ceac632a8,0x3f327c319e993e,0x13e18c4fa080c6,0x8427c3189f0c6,0x13e18c2109f0c6,0x19b27c4f86313e,0xc805a322240c8,0x3f1909086402d,0xc84d60fc64242,0x19b190321358c8,0x1573360b4cd82d,0x19b48455ccda42,0x26b33666d3599b,0x1d4d60180e81d,0x26b4d69ac0e806,0x2005a9ac16a6b,0x5110808410851,0x2e749808442084,0x2af2ae0cc19957,0x343686d080780e,0x34348401803006,0x1302433da2241,0xcf1a0b05608cf,0x517e833c683ad,0x34368ad19a3345,0x345302605a2b45,0x34319e930288cf,0x18119ed0c67b43,0x34719e33c678cf,0x346686d1da3b43,0x4b4302d0cc0981,0x1a17aaeb9a1b43,0x349694d29a49a1,0x211080cc42021,0x34969621010833,0x14569220841349,0x3f0660fc28945,0x1a128a514a2b4b,0x34b3420cd9e833,0x1a1342d2da59a1,0x32702cd30411a1,0x82104d29a5817,0x34b00c905a5833,0x306342d2c03006,0x34d0366840d306,0x34b6972d44134b,0x8428e210a38da,0xdb07e36d208da,0x2412aed452083f,0x1d4d655da8a41,0x26b03a0180e806,0x1d03a0740e820,0x1471b451dd78da,0xda7ec51c6d3d6,0xda28e368a3c12,0xda28e51c6d147,0x44a1b6d44a3947,0xdb6a436d260db,0x3511b69ac6da6b,0x26b6a2931a8b52,0x26b4d607535b51,0xdc290ec06e26b,0x3f7290371eb948,0x1491ba522098dc,0x2421ba2c9210b2,0x14829037059149,0x1481b8520a40dc,0x14848437121141,0xdf89637da7141,0x4b448435521252,0xdf4dc37d290d5,0xdf48433c6fa6f,0x1a596a908d28cf,0x34e4dcd3921252,0x34e484685a7252,0x1f0680d1379a1,0x600c0740e81d,0x1d05a9b80301d,0x2424a490816a6e,0x210a208416a6e,0x840a221010884,0xe61ceec8728e6,0x517f0f64728e7,0x2b01ce0b4168e7,0x34405a0b8170e7,0xd2ae0cc19957,0x2b0560041aa353,0x2b048401803006,0x29e02604973a41,0x2e1ca14472a99,0x2b0560394168e5,0x2b01caac1582b0,0x2991ca0b87282e,0x2e05c0b5582b0,0xe796c3995802e,0xe71cd2dc738e6,0xe61cf054733f9,0x2d1cc0b4738e7,0x2b0560ac0738e7,0xe605c39c732b0,0x51970a647382e,0xe505c0b817299,0x2b0560ac1582b0,0x2e05c39417242,0x2b005aa6416a99,0x2e532ac1582b0,0x2b0560ac017299,0x2e05c0b5582b0,0x2b05600b81702e,0x2b0560ac15802e]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7_9 : List (List Nat) := [[w158,w209,w234,w247,w294,w323,w364],[w209,w234,w294,w320,w337,w364],[w21,w209,w234,w294,w320,w364],[w27,w158,w209,w234,w294,w320,w364],[w158,w209,w234,w294,w320,w355,w364],[w158,w209,w234,w294,w320,w360,w364],[w39,w158,w209,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_9 : LevelN true n71_T 7 n71_d7_9 :=
  levelStep_fast (nl := 322) (nx := n71_x6) (hintWords 2048 5 [0x35734ed5ded3b3,0x33108084199a7,0x840420cc10884,0x3596b00b416b58,0x3334e28c51b58,0x35907e0cc1f851,0x1a705a0b5a6b5a,0x3596b269dac9a7,0x35c6b6054519a7,0x6482d6419818,0x3256b201803359,0x2d6b2cf40d81a,0x1c96b228c518a3,0x798ec1e628879,0x794829043cc8a,0x790f32e520879,0xb21642ca5d0b2,0x2740f29093a0b2,0x1c99327243ca74,0x4bb482724e4cae,0xb2482904e49c9,0x4bc1642c8590b2,0x2743929d13a1c9,0x4bd48290520a42,0xb24829065f241,0x2424e82c8590b2,0x3d4e89d13a274,0x700e01c1e808,0x3d00e01c03807,0x3d07a01c03808,0x3d97e0f41e83d,0x3d07a0f66003d,0x3d07a0f41e83d,0x700e0f41e83d,0x800e0f41e808,0x15236202004008,0x48b2a51dca9452,0x15248254920952,0x2784f054921278,0x4af363268d8952,0x1b14826c5209b1,0x2424f06c53c278,0x27848290520a41,0x2784f09e13c242,0x3d98202004008,0xb21653085903d,0x4c33580452083d,0x26e4dd1ecd6450,0x130240483dcc4,0x1302604803006,0x3b60f63b803013,0x363830fec3d8ee,0x3636c69065ca41,0x4530f6d8dc0380,0x7b0f69043dc7c,0x13484e003d87b,0x242700df5be87b,0x1370090920cc5,0x1ac358f71db813,0x3664832ed20b66,0x3d1640e45903d,0x3816cc2c81e839,0x4c61e43c9b3381,0x3814841ee2807b,0x2413586b0d61ac,0x1ac0346b12081c,0x4c848331d21381,0x3814849ba56a6e,0x1a03406cd601b,0x1b0340680d006,0x3dd7700180301a,0x38570ae160cbfd,0x24170b2f520956,0xb207a2c81e956,0x47d2ace19c3156,0x5b98a16d20a6e,0x2420f69b83dcc9,0x4c76512c137386,0x1ac4dc6b120b28,0x2414dc909c34ca,0x2d4dc0b537241,0x24270c9b937020,0x1e4dc07dc3386,0x1e00c0180f01e,0x3d00c07c0fb86,0x7b8f60f4590b2,0x4cd9986b26587b,0x1ac35933e56cce,0x1e03c9b80ea41,0x1f03c0180301f,0x3de7720180f81f,0x376718e320d3fe,0x3766ec9065f241,0x48c8fcdd9c6b8d,0x49b71a9087b0f6,0x24271ac3d87cb1,0x2524829b937241,0x1f71a07d2138d,31]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7 : List (List Nat) := (((n71_d7_0 ++ n71_d7_1) ++ (n71_d7_2 ++ (n71_d7_3 ++ n71_d7_4))) ++ ((n71_d7_5 ++ n71_d7_6) ++ (n71_d7_7 ++ (n71_d7_8 ++ n71_d7_9))))
theorem n71_l7 : LevelN true n71_T 7 n71_d7 := (LevelN_append (LevelN_append (LevelN_append n71_l7_0 n71_l7_1) (LevelN_append n71_l7_2 (LevelN_append n71_l7_3 n71_l7_4))) (LevelN_append (LevelN_append n71_l7_5 n71_l7_6) (LevelN_append n71_l7_7 (LevelN_append n71_l7_8 n71_l7_9))))
def n71_x7 := toC16 n71_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len7 : 115 = n71_d7.length := by decide +kernel
def n71_d8_0 : List (List Nat) := [[w144,w209,w234,w294,w323,w364],[w132,w209,w234,w294,w323,w364],[w209,w234,w266,w294,w323,w364],[w65,w209,w234,w294,w323,w364],[w209,w234,w294,w305,w323,w364],[w45,w209,w234,w294,w323,w364],[w71,w158,w209,w234,w294,w323,w364],[w158,w183,w209,w234,w294,w323,w364],[w46,w158,w209,w234,w294,w323,w364],[w158,w208,w209,w234,w294,w323,w364],[w158,w209,w234,w294,w317,w323,w364],[w80,w158,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l8_0 : LevelN true n71_T 8 n71_d8_0 :=
  levelStep_fast (nl := 115) (nx := n71_x7) (hintWords 1024 6 [0xe38210840108421,0xb4210842108421,0x2108421,0xd0210842100000,0xfc3f0fc2108421,0xfc3f0ff8f0fc3f,63,0x1783f0fc3f0fc3f,0x3910cb900c83f,0xc8000000000032,0x3920c85e,0x1785ee539300000,0x39600395,0x210840002108400,0x210842108421397,0x401210842102d,0x210842100100401,0xfc3f2108421034,0xfc3f0ff980fc3f,0x401004010fc3f,0xfc3f0fc3f0fc01,0x3f001e68fce64fc,0x470fc0040100401,0x40100401e6cfc,0xe791c4739de7001,0x40100401e7c01,0xe80840895708957,0x8ba12108421084,0x8020080208ba2,0x897608ba308802,0x55d5755c2100c21,0x8020095700957,0x2115755d5755c02,0x8840b48421084,0x210020080200884,0x8840d08421084,0xe97a40080200802,0xba700ba65d976,0x84210840200802,0x821087a808421,0x84210842d08421,0x840300c0300c03,0x84210843408421,0x3e3a93e1573e157,0xc0300c033e3aa,0x3e1c73e3ab3e003,0x55c0355d5755d57,0x55d5700c0300c03,0xc0300c0355d57,0xeb9c771fadeb003,0xc0300c03ebc03,0x1bc2d1bfb01bde4,0xec884ec4841bc2d,0x10842108421084,0x7a86fecc0401004,0xb5e40b42d7906f,0x2108421084213b4,0x7900401004013b5,0x8405087b6791ea,0x7a82d0100401004,0x1004010040b5ea,0x210342108421084,0x84210100401004,0x8421edc2108421,0x842108421087b8,0x14050140501404,0x84340842108421,0xee4708482108421,0x14700b4700b470,0x8b470ee80501405,0x142d8482d84870,0x84a2d8480501405,0xb40501405017bb,0x14050142d8b62d,0x414210843341805,0x418842103341484,0xfc3f025570fc21,0xcc2def7bc0cc0a,0x2c0b02fbfef82d,0x2c0602c060180b,0x446420cfc102fc0,0x41a42f083444434,0x41505419054143f,0x4195741506e603f,0x41bb04150641557,0x2c0b02c0b417b9,0x41911415064140b,0xfc3f55c3f41511,0xffc30fc3f0fc3f,0x2c0b02c3f0fc3f,0xfc0b0fc0b02c0b,0xfd110fc3f0fc3f,0x55c0b55d5755d57,0x55d5702c0b02c0b,0x2c0b02c0b55d57,0xf1911447c5f100b,0x2c0b02c0bf1c0b,0x213c8211640842b,0x21164087c90842b,0xad64e3c3f0ac2b,0xe85640ac3f5902b,0x591640ad64ea42b,0x35645902d0ac2d,0xad640340d0340d,0xfd640b82b0b964,0xf2fca55d6903c2d,0xf3969ef24cf37cc,0x34100fc3f55d57,0x34060180d0340d,0x933d0037cf03406,0xf44340b8340ba42,0xf0c3f0fc3f0fe42,0xb43f0fc3f0fc3f,0x340d0340d0fc3f,0xfc3f0fc3f0fc0d,0x5a7d20b5690fc2e,0x340d5a40df4e4c,0xf51690b9690340d,0xb40d0340d0340d,0xb42e0b82e0ba4c,0x340d0340df540d,0x2116a084210b580,0x8580210840b56a,0xb5575e40d0b43f,0xfd575e42d0b7d6,0x3c0f03c0f0383f,0xb40f0180f01806,0xb5810b42df5c0f,0xb42d0d1810d034,0x6016a0fd80f6242,0x603a25a9800fd6a,0xb56a5a9805abaa,0x3c0f5a96a0b580,0x5a9805a80f03c0f,0xfc3f5a98160181,0xfc3f0b43f0fc3f,0x3c0f03c3f0fc3f,0xfc3f0fc3f03c0f,0xb5790b42d5e43f,0x3c0f03d7903fd9,0x3fda5e5815e40f,0xb42d03c0f03c0f,0x3c2d6058160581,0x6440f03c0f03fdb,0x644849088461421,0x644846142190821,0x6443f615916143f,0x64585ead91e8d85,0x4585ee991ecd85,0x645850441104411,0x614346443461585,0x55d8404c340fd85,0x55d8490a42f7242,0xb6420b64290a42,0x441104411f7642,0x908110181101806,0xfc140fc3ff7811,0xfc3f0fc3f0fc3f,0x4411044110443f,0xd03f0fc3f0fc3f,0xf8184f7d840fc3f,0x44110441161011,0xd1846103461184,0x908110441104411,0x44110d0340d034,0x441104411f8434,0x1987f19b901fc11,0x55c7f55c661ff99,0xb42d198661fc66,0x847f198660b47f,0x847f2102d21066,0x5816210660842d,0x1987f1981605816,0x11957198821fc82,0xf482d1184655c46,0xf882d1182d0b446,0xfc460b42d0fc46,0x118160581605816,0x55d571188211bdf,0x55c2d55d5755d57,0x55c1655c160b418,0x55c160581605816,0x55fe355d5755d57,0x58160581655c17,0x208822082d0b416,0xf90160b4160b482,0x18060581601816,0xf96420b42d05816,0xd0340b4820d082,0x5816f98160b42d,0xf9c720849505816,0xfa0952107221084,0xfc9aef03308421,0xb557fabe90fc9a,0x60180555755c16,0x18180180606018,0x90833fb018fac18,0x90bed0d0a30d0a3,0xe687225472e4495,0x1c957255571c895,0x257b40b4721c895,0x6018060721c82d,0x28c722547206018,0x55c9a55c7228c95,0xf642d26bd39309a,0x6018060180609a,0x55c9a28c9af809a,0x55d5755c2d55d57,0x60180601855c18,0x601855d5755d57,0x28e4c0b41806018,0xfb8180b4a328ca3,0x601806018]) n71_cfg n71_l7 n71_len7 rfl (by decide +kernel)
def n71_d8_1 : List (List Nat) := [[w89,w158,w209,w234,w294,w323,w364],[w53,w158,w209,w234,w294,w364],[w158,w209,w234,w293,w294,w323,w364],[w58,w158,w209,w234,w294,w323,w364],[w158,w209,w234,w294,w320,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l8_1 : LevelN true n71_T 8 n71_d8_1 :=
  levelStep_fast (nl := 115) (nx := n71_x7) (hintWords 2048 5 [0x844841d4108a4,0x2421482103a884,0xab4840cc10821,0x3ef4840fc5583f,0x2420660681a157,0x24205a0cc16a42,0x1c0380700e3f0,0x1c00c07003006,0x1572aefc40e242,0xa40eae4852019,0x1570ea291cd875,0x751481d4ab8a4,0x1c0eaeec523b6,0x750380700e01c,0xa40681d43a8a4,0xab2ae1d43a834,0x3da156f5055957,0x1c0380700e0ab,0xab1560d05581c,0x1572ae2ac55834,0x1c2ae55cabbe3,0x1c0380700e157,0x15706855cab957,0x1c038070ab957,0x340689080e01c,0x340380701a034,0x1c0380700e3f2,0x1001084001c01c,0x3f0ba0b41c084,0x1573300b41f85d,0x62ae6601682d,0x26b05a0b403006,0x393070fcc16a6b,0x387384001c100,0x1007580e1d2100,0x382000e080038,0x5d3304001c100,0x2d0ba0b42ebc4,0x5d4d61752105d,0x19805a66016998,0x26b05a908cc26b,0x14172832c16a6b,0x141196e74a08cb,0xcb282eb465ba5,0x84484210a0821,0x141042908108cb,0x2d28250465884,0x1d282504168cb,0x14103a0740e81d,0xcb068504a08cb,0xcf342504a0834,0xcf48493067bc5,0x3f19efd12103f,0x1d19e0b467a4c,0xcf03a0740e81d,0xcf06833c67834,0x3f548455cd08cf,0x1a1484930ab9a1,0x1a103a930d082d,0x1a103a0740e81d,0x343426841a1a1,0x1d03a07c1a034,0x1d00c0180e81d,0x3f603a9080e806,0x1d03a08016834,0x3405a0740e81d,0x340680d01a034,0x3f70680740e82d,0x1d03a0740e81d,0x8405a528108e0,0x2d1c0210a5084,0xe505a0b410821,0x3f1ca0fc1f82d,0x1a77f2fe01682d,0x2d05afe816957,0x1e0680d0ab9a7,0x2005a08016820,0x600c08010006,0x1d05a0d010020,0x14a1c0529ca8e0,0xe074c5287039e,0x14a294380a53ae,0x14a2940b47002d,0x2004008010020,0xe00685287014a,0x3c61ca69ca5034,0xe505a394168e5,0x2004008010020,0xe50683941a0e5,0x2005a69c169a7,0x20040080101a7,0x2006869c1a1a7,0x2d04008010020,0x340680d016834,0x200680801a034,0x39607a08010020,0x3d73e2c81e8b2,0xb275e0f5d38b2,0x3d1640f45903d,0x3d108fec420b2,0xb207a210593fc,0xb20680f41a0b2,0x7b78e1ecd60b2,0x2410f6f6c3dbd5,0x3f0f6ff41f87b,0x340681edf0834,0x3ee358f98d607b,0x157358ff8ab9ac,0x1ac0680d0d6241,0x2d7fe905f9034,0x3f70680b520c00,0x60680d01a034,0x3006]) n71_cfg n71_l7 n71_len7 rfl (by decide +kernel)
def n71_d8 : List (List Nat) := (n71_d8_0 ++ n71_d8_1)
theorem n71_l8 : LevelN true n71_T 8 n71_d8 := (LevelN_append n71_l8_0 n71_l8_1)
def n71_x8 := toC16 n71_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len8 : 17 = n71_d8.length := by decide +kernel
def n71_d9_0 : List (List Nat) := [[w158,w209,w234,w294,w323,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l9_0 : LevelN true n71_T 9 n71_d9_0 :=
  levelStep_fast (nl := 17) (nx := n71_x8) (hintWords 1024 6 [0xe3c8408484e3821,0x213910879021021,0x213930879221021,0x210060180601806,0x210340843421021,0xff950ff940fd57,0x1806018060ff96,0xfc340ff970fc06,0x55c06e6557e6157,0xd1570180601806,0x180601806e6957,0xe74340d39ce6c06,0x180601806e7806]) n71_cfg n71_l8 n71_len8 rfl (by decide +kernel)
def n71_d9 : List (List Nat) := n71_d9_0
theorem n71_l9 : LevelN true n71_T 9 n71_d9 := n71_l9_0
def n71_x9 := toC16 n71_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len9 : 1 = n71_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 10 :=
  lowSearch n71_B n71_l9 (by decide +kernel)


def raw : Nat := 218706025698081784
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n71_T) (V := 12) (p0 := 4) (p1 := 14) (p2 := 15) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n71_B n71_L h hlt

end PEqualNP.Outside.V_meta_127317__k12

theorem PEqualNP.Outside.V_meta_127317__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (218706025698081784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (218706025698081784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127317__k12.upper, PEqualNP.Outside.V_meta_127317__k12.lower⟩
