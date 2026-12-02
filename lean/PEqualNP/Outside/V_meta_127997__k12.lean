import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127997__k12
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

def w0 : Nat := 0xaaa00000aaa

def w1 : Nat := 0x2a2a00002a2a

def w2 : Nat := 0x3f2a00003f2a

def w3 : Nat := 0xaaaa0000aaaa

def w4 : Nat := 0x2a0000002a0000

def w5 : Nat := 0x2a002a002a002a

def w6 : Nat := 0x3f0000003f0000

def w7 : Nat := 0x70007000700070

def w8 : Nat := 0x7f0000007f0000

def w9 : Nat := 0x80aaaa0080aaaa

def w10 : Nat := 0x88008800880088

def w11 : Nat := 0xa000a000a000a0

def w12 : Nat := 0xaa000000aa0000

def w13 : Nat := 0xaa00aa00aa00aa

def w14 : Nat := 0xc000c000c000c0

def w15 : Nat := 0xf000f000f000f0

def w16 : Nat := 0xff000000ff0000

def w17 : Nat := 0xff008000ff0080

def w18 : Nat := 0xff00c000ff00c0

def w19 : Nat := 0x202020202020202

def w20 : Nat := 0x808080808080808

def w21 : Nat := 0xa000a0a0a000a0a

def w22 : Nat := 0xa000aaa0a000aaa

def w23 : Nat := 0xa0a0a0a0a0a0a0a

def w24 : Nat := 0xa2a0a2a0a2a0a2a

def w25 : Nat := 0xaaa00000aaa0000

def w26 : Nat := 0xaaa0a0a0aaa0a0a

def w27 : Nat := 0xaaa0aaa0aaa0aaa

def w28 : Nat := 0xc0c0c0c0c0c0c0c

def w29 : Nat := 0xe0e0e0e0e0e0e0e

def w30 : Nat := 0xf000f000f000f00

def w31 : Nat := 0xfff00000fff0000

def w32 : Nat := 0x2020202020202020

def w33 : Nat := 0x203f2000203f2000

def w34 : Nat := 0x2222222222222222

def w35 : Nat := 0x2a002a002a002a00

def w36 : Nat := 0x2a002a2a2a002a2a

def w37 : Nat := 0x2a00aaaa2a00aaaa

def w38 : Nat := 0x2a2a00002a2a0000

def w39 : Nat := 0x2a2a20002a2a2000

def w40 : Nat := 0x2a2a2a002a2a2a00

def w41 : Nat := 0x2a2a2a2a2a2a2a2a

def w42 : Nat := 0x2a3f00002a3f0000

def w43 : Nat := 0x2a3f2a002a3f2a00

def w44 : Nat := 0x2a3f2a2a2a3f2a2a

def w45 : Nat := 0x2aaa2aaa2aaa2aaa

def w46 : Nat := 0x2aff00002aff0000

def w47 : Nat := 0x3020300030203000

def w48 : Nat := 0x3030303030303030

def w49 : Nat := 0x3070307030703070

def w50 : Nat := 0x3222300032223000

def w51 : Nat := 0x3232323232323232

def w52 : Nat := 0x3a2a3a2a3a2a3a2a

def w53 : Nat := 0x3c3c3c3c3c3c3c3c

def w54 : Nat := 0x3f003f003f003f00

def w55 : Nat := 0x3f00bfaa3f00bfaa

def w56 : Nat := 0x3f2a3f003f2a3f00

def w57 : Nat := 0x3f2a3f2a3f2a3f2a

def w58 : Nat := 0x3f3f00003f3f0000

def w59 : Nat := 0x3f3f2a003f3f2a00

def w60 : Nat := 0x3f3f2f003f3f2f00

def w61 : Nat := 0x3f3f30003f3f3000

def w62 : Nat := 0x3f3f3f003f3f3f00

def w63 : Nat := 0x3fff00003fff0000

def w64 : Nat := 0x4040404040404040

def w65 : Nat := 0x4040c0c04040c0c0

def w66 : Nat := 0x40ff404040ff4040

def w67 : Nat := 0x4444444444444444

def w68 : Nat := 0x4c4c4c4c4c4c4c4c

def w69 : Nat := 0x5000500050005000

def w70 : Nat := 0x5050505050505050

def w71 : Nat := 0x50507a7a50507a7a

def w72 : Nat := 0x5050f0f05050f0f0

def w73 : Nat := 0x5070505050705050

def w74 : Nat := 0x507f5050507f5050

def w75 : Nat := 0x50f0505050f05050

def w76 : Nat := 0x50f050f050f050f0

def w77 : Nat := 0x50ff000050ff0000

def w78 : Nat := 0x50ff500050ff5000

def w79 : Nat := 0x50ff505050ff5050

def w80 : Nat := 0x5500550055005500

def w81 : Nat := 0x55ff000055ff0000

def w82 : Nat := 0x55ff40c055ff40c0

def w83 : Nat := 0x55ff500055ff5000

def w84 : Nat := 0x55ff550055ff5500

def w85 : Nat := 0x5aaa5aaa5aaa5aaa

def w86 : Nat := 0x5f005f005f005f00

def w87 : Nat := 0x5fa05fa05fa05fa0

def w88 : Nat := 0x5fff00005fff0000

def w89 : Nat := 0x6666666666666666

def w90 : Nat := 0x7000700070007000

def w91 : Nat := 0x7030703070307030

def w92 : Nat := 0x7030707070307070

def w93 : Nat := 0x7070505070705050

def w94 : Nat := 0x7070707070707070

def w95 : Nat := 0x7077707070777070

def w96 : Nat := 0x70f070f070f070f0

def w97 : Nat := 0x70ff000070ff0000

def w98 : Nat := 0x7270727272707272

def w99 : Nat := 0x7300730073007300

def w100 : Nat := 0x7700770077007700

def w101 : Nat := 0x77ff000077ff0000

def w102 : Nat := 0x7a7a50507a7a5050

def w103 : Nat := 0x7a7a7a7a7a7a7a7a

def w104 : Nat := 0x7f007f007f007f00

def w105 : Nat := 0x7f2a7f007f2a7f00

def w106 : Nat := 0x7f3f55007f3f5500

def w107 : Nat := 0x7f3f7f007f3f7f00

def w108 : Nat := 0x7f7f00007f7f0000

def w109 : Nat := 0x7f7f70007f7f7000

def w110 : Nat := 0x7f7f7f007f7f7f00

def w111 : Nat := 0x8000aaaa8000aaaa

def w112 : Nat := 0x8080808080808080

def w113 : Nat := 0x808080aa808080aa

def w114 : Nat := 0x80808aaa80808aaa

def w115 : Nat := 0x8080aaaa8080aaaa

def w116 : Nat := 0x8088808080888080

def w117 : Nat := 0x8088808880888088

def w118 : Nat := 0x80aa808080aa8080

def w119 : Nat := 0x80aa80aa80aa80aa

def w120 : Nat := 0x80c0808080c08080

def w121 : Nat := 0x80c080c080c080c0

def w122 : Nat := 0x80cc808080cc8080

def w123 : Nat := 0x80cc80cc80cc80cc

def w124 : Nat := 0x80f080f080f080f0

def w125 : Nat := 0x80ff000080ff0000

def w126 : Nat := 0x80ff808080ff8080

def w127 : Nat := 0x8800880088008800

def w128 : Nat := 0x8800888888008888

def w129 : Nat := 0x8888888888888888

def w130 : Nat := 0x88888aaa88888aaa

def w131 : Nat := 0x88cc888888cc8888

def w132 : Nat := 0x88cc88cc88cc88cc

def w133 : Nat := 0x88f888f888f888f8

def w134 : Nat := 0x88ff000088ff0000

def w135 : Nat := 0x88ff888888ff8888

def w136 : Nat := 0x8a00aaaa8a00aaaa

def w137 : Nat := 0x8a8a8a8a8a8a8a8a

def w138 : Nat := 0x8c8c8c8c8c8c8c8c

def w139 : Nat := 0x8ccc8ccc8ccc8ccc

def w140 : Nat := 0x8cff00008cff0000

def w141 : Nat := 0x8f008f008f008f00

def w142 : Nat := 0x8f80afaa8f80afaa

def w143 : Nat := 0x8f888f888f888f88

def w144 : Nat := 0x8fff00008fff0000

def w145 : Nat := 0x9898989898989898

def w146 : Nat := 0xa000a000a000a000

def w147 : Nat := 0xa000a0a0a000a0a0

def w148 : Nat := 0xa000aaaaa000aaaa

def w149 : Nat := 0xa0a0a0a0a0a0a0a0

def w150 : Nat := 0xa0f0a0a0a0f0a0a0

def w151 : Nat := 0xa0f0a0f0a0f0a0f0

def w152 : Nat := 0xa0ff0000a0ff0000

def w153 : Nat := 0xa0ffa000a0ffa000

def w154 : Nat := 0xa0ffa0a0a0ffa0a0

def w155 : Nat := 0xa8a8a8a8a8a8a8a8

def w156 : Nat := 0xaa00aa00aa00aa00

def w157 : Nat := 0xaa00aa2aaa00aa2a

def w158 : Nat := 0xaa00aaaaaa00aaaa

def w159 : Nat := 0xaa0aaa0aaa0aaa0a

def w160 : Nat := 0xaa2aaa00aa2aaa00

def w161 : Nat := 0xaa2aaa2aaa2aaa2a

def w162 : Nat := 0xaa80aa80aa80aa80

def w163 : Nat := 0xaa80aaaaaa80aaaa

def w164 : Nat := 0xaaaa0000aaaa0000

def w165 : Nat := 0xaaaa8080aaaa8080

def w166 : Nat := 0xaaaaa000aaaaa000

def w167 : Nat := 0xaaaaaaaaaaaaaaaa

def w168 : Nat := 0xaaf0aaf0aaf0aaf0

def w169 : Nat := 0xaaff0000aaff0000

def w170 : Nat := 0xaaffaa00aaffaa00

def w171 : Nat := 0xaaffaaaaaaffaaaa

def w172 : Nat := 0xaeaeaeaeaeaeaeae

def w173 : Nat := 0xaf00af00af00af00

def w174 : Nat := 0xaf2faf00af2faf00

def w175 : Nat := 0xaf80af80af80af80

def w176 : Nat := 0xafaf0000afaf0000

def w177 : Nat := 0xb0b0b0b0b0b0b0b0

def w178 : Nat := 0xbaaabaaabaaabaaa

def w179 : Nat := 0xbf00bf00bf00bf00

def w180 : Nat := 0xbf3faa00bf3faa00

def w181 : Nat := 0xbfaa3f00bfaa3f00

def w182 : Nat := 0xbfbf0000bfbf0000

def w183 : Nat := 0xbfbfaaaabfbfaaaa

def w184 : Nat := 0xc000c000c000c000

def w185 : Nat := 0xc000c0c0c000c0c0

def w186 : Nat := 0xc080c080c080c080

def w187 : Nat := 0xc0c0c0c0c0c0c0c0

def w188 : Nat := 0xc0c0eaeac0c0eaea

def w189 : Nat := 0xc0ccc000c0ccc000

def w190 : Nat := 0xc0eac0c0c0eac0c0

def w191 : Nat := 0xc0eac0eac0eac0ea

def w192 : Nat := 0xc0ff0000c0ff0000

def w193 : Nat := 0xc0ffc000c0ffc000

def w194 : Nat := 0xc0ffc0c0c0ffc0c0

def w195 : Nat := 0xc888c000c888c000

def w196 : Nat := 0xc888c888c888c888

def w197 : Nat := 0xc8c8c8c8c8c8c8c8

def w198 : Nat := 0xcc80cc80cc80cc80

def w199 : Nat := 0xcc88cc88cc88cc88

def w200 : Nat := 0xcccccccccccccccc

def w201 : Nat := 0xd000d000d000d000

def w202 : Nat := 0xd0d0d0d0d0d0d0d0

def w203 : Nat := 0xd0d0f0f0d0d0f0f0

def w204 : Nat := 0xd0ff5050d0ff5050

def w205 : Nat := 0xd500d500d500d500

def w206 : Nat := 0xd52ad500d52ad500

def w207 : Nat := 0xd5c0d5c0d5c0d5c0

def w208 : Nat := 0xd5ff0000d5ff0000

def w209 : Nat := 0xd5ffc0c0d5ffc0c0

def w210 : Nat := 0xdf80df80df80df80

def w211 : Nat := 0xdfccdfccdfccdfcc

def w212 : Nat := 0xe0e0e0e0e0e0e0e0

def w213 : Nat := 0xea00ea00ea00ea00

def w214 : Nat := 0xea00eaeaea00eaea

def w215 : Nat := 0xeaaac000eaaac000

def w216 : Nat := 0xeac0eac0eac0eac0

def w217 : Nat := 0xeac0eaeaeac0eaea

def w218 : Nat := 0xeaea0000eaea0000

def w219 : Nat := 0xeaeac0c0eaeac0c0

def w220 : Nat := 0xeaeaeaeaeaeaeaea

def w221 : Nat := 0xeaffc0c0eaffc0c0

def w222 : Nat := 0xeeeeeeeeeeeeeeee

def w223 : Nat := 0xf000f000f000f000

def w224 : Nat := 0xf000f0f0f000f0f0

def w225 : Nat := 0xf000fa2af000fa2a

def w226 : Nat := 0xf000faaaf000faaa

def w227 : Nat := 0xf020f020f020f020

def w228 : Nat := 0xf050f050f050f050

def w229 : Nat := 0xf070f070f070f070

def w230 : Nat := 0xf080f080f080f080

def w231 : Nat := 0xf080faaaf080faaa

def w232 : Nat := 0xf0a0f0a0f0a0f0a0

def w233 : Nat := 0xf0c0f0c0f0c0f0c0

def w234 : Nat := 0xf0f0f0f0f0f0f0f0

def w235 : Nat := 0xf0f0fafaf0f0fafa

def w236 : Nat := 0xf0fff000f0fff000

def w237 : Nat := 0xf0fff0f0f0fff0f0

def w238 : Nat := 0xf500f500f500f500

def w239 : Nat := 0xf700f700f700f700

def w240 : Nat := 0xf800f800f800f800

def w241 : Nat := 0xf888f888f888f888

def w242 : Nat := 0xf8f8f8f8f8f8f8f8

def w243 : Nat := 0xfa00f000fa00f000

def w244 : Nat := 0xfa00fa00fa00fa00

def w245 : Nat := 0xfa00fa2afa00fa2a

def w246 : Nat := 0xfa00faaafa00faaa

def w247 : Nat := 0xfa2af000fa2af000

def w248 : Nat := 0xfa2afa2afa2afa2a

def w249 : Nat := 0xfa50fafafa50fafa

def w250 : Nat := 0xfaaaf000faaaf000

def w251 : Nat := 0xfaaafaaafaaafaaa

def w252 : Nat := 0xfaf0fafafaf0fafa

def w253 : Nat := 0xfafaf0f0fafaf0f0

def w254 : Nat := 0xfafafafafafafafa

def w255 : Nat := 0xfcfcfcfcfcfcfcfc

def w256 : Nat := 0xfefefefefefefefe

def w257 : Nat := 0xff000000ff000000

def w258 : Nat := 0xff00ff00ff00ff00

def w259 : Nat := 0xff00ff2aff00ff2a

def w260 : Nat := 0xff00ffaaff00ffaa

def w261 : Nat := 0xff2a0000ff2a0000

def w262 : Nat := 0xff2aff00ff2aff00

def w263 : Nat := 0xff2aff2aff2aff2a

def w264 : Nat := 0xff3f0000ff3f0000

def w265 : Nat := 0xff3ff000ff3ff000

def w266 : Nat := 0xff3fff00ff3fff00

def w267 : Nat := 0xff70ff70ff70ff70

def w268 : Nat := 0xff7fff00ff7fff00

def w269 : Nat := 0xff80ff80ff80ff80

def w270 : Nat := 0xff88ff88ff88ff88

def w271 : Nat := 0xff8cff8cff8cff8c

def w272 : Nat := 0xffa0ffa0ffa0ffa0

def w273 : Nat := 0xffaa0000ffaa0000

def w274 : Nat := 0xffaaff00ffaaff00

def w275 : Nat := 0xffaaffaaffaaffaa

def w276 : Nat := 0xffc0ffc0ffc0ffc0

def w277 : Nat := 0xffeac0c0ffeac0c0

def w278 : Nat := 0xffff0000ffff0000

def w279 : Nat := 0xffff3f00ffff3f00

def w280 : Nat := 0xffff5f00ffff5f00

def w281 : Nat := 0xffff8080ffff8080

def w282 : Nat := 0xffffaa00ffffaa00

def w283 : Nat := 0xffffaf00ffffaf00

def w284 : Nat := 0xffffc080ffffc080

def w285 : Nat := 0xffffc0c0ffffc0c0

def w286 : Nat := 0xffffd5c0ffffd5c0

def w287 : Nat := 0xfffff000fffff000

def w288 : Nat := 0xfffff050fffff050

def w289 : Nat := 0xfffff080fffff080

def w290 : Nat := 0xffffff00ffffff00

def w291 : Nat := 0xffffffff00000000

def n3_T : Nat := 0x9898989898989898
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,16,0x80]
def n3_QM : List Nat := [1,2,4,32,64]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w51,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1_0 : LevelN true n3_T 1 n3_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_d1 : List (List Nat) := n3_d1_0
theorem n3_l1 : LevelN true n3_T 1 n3_d1 := n3_l1_0
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 1 = n3_d1.length := by decide +kernel
def n3_d2_0 : List (List Nat) := [[w167,w200,w254],[w48,w167,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 1) (nx := n3_x1) (hintWords 2 64 [0]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w167,w200,w234]]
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

def n6_T : Nat := 0x7878787878787878
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[3,4,5,6],[0,1,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,16,32,64]
def n6_QM : List Nat := [1,2,4,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w129,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w129,w167,w234],[w129,w234],[w34,w167,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 64 [0]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 3 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w167,w200,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 3) (nx := n6_x2) (hintWords 8 21 [0x5458]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x8780878087808780
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n7_B n3_B n3_L (by decide +kernel)
def n7_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n7_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d4_0 : List (List Nat) := [[w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 1 = n7_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 :=
  lowSearch n7_B n7_l4 (by decide +kernel)

def n14_T : Nat := 0xe0eae0eae0eae0ea
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,3,5,6,7,13,14,15],[0,2,4,8,9,10,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,32,64,0x80,0x2000,0x4000,0x8000]
def n14_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x800,0x1000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w167,w200,w234,w258]]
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

def n15_T : Nat := 0x6a6a6a6a6a6a6a6a
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,32,64]
def n15_QM : List Nat := [1,4,16,0x80]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 4 4 16 0x1111 0xffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d1_0 : List (List Nat) := [[w167,w187]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1_0 : LevelN true n15_T 1 n15_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_d1 : List (List Nat) := n15_d1_0
theorem n15_l1 : LevelN true n15_T 1 n15_d1 := n15_l1_0
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2_0 : List (List Nat) := [[w167,w187,w200],[w167,w187],[w28,w167,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 64 [0]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 3 = n15_d2.length := by decide +kernel
def n15_d3_0 : List (List Nat) := [[w167,w200,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 3) (nx := n15_x2) (hintWords 8 21 [0x5458]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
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

def n16_T : Nat := 0x6868686868686868
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,32,64]
def n16_QM : List Nat := [1,2,4,16,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 31 3 5 32 0x421 0x7fff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d1_0 : List (List Nat) := [[w129,w212],[w29,w89],[w145,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1_0 : LevelN true n16_T 1 n16_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_d1 : List (List Nat) := n16_d1_0
theorem n16_l1 : LevelN true n16_T 1 n16_d1 := n16_l1_0
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 3 = n16_d1.length := by decide +kernel
def n16_d2_0 : List (List Nat) := [[w167,w200,w234],[w129,w222,w234],[w155,w200,w234],[w29,w167,w200],[w129,w220,w234],[w53,w167,w200],[w129,w167,w212],[w53,w167,w187],[w53,w167,w255],[w129,w212,w222],[w129,w212,w234],[w129,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 3) (nx := n16_x1) (hintWords 16 16 [0xa090]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2_1 : List (List Nat) := [[w29,w129,w222],[w19,w167,w187],[w129,w149,w187],[w23,w167,w197],[w23,w172,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_1 : LevelN true n16_T 2 n16_d2_1 :=
  levelStep_fast (nl := 3) (nx := n16_x1) (hintWords 16 16 [0x53039b910]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2 : List (List Nat) := (n16_d2_0 ++ n16_d2_1)
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := (LevelN_append n16_l2_0 n16_l2_1)
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 17 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w129,w167,w200,w234],[w167,w200,w222,w234],[w23,w167,w200,w234],[w23,w149,w200,w234],[w112,w167,w200,w234],[w167,w200,w220,w234],[w20,w167,w200,w234],[w41,w167,w200,w234],[w129,w167,w222,w234],[w129,w222,w234],[w129,w149,w200,w234],[w23,w167,w187,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 17) (nx := n16_x2) (hintWords 128 9 [0x242a109000718081,0xc16284cc961ad46,0x68e4d64151]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3_1 : List (List Nat) := [[w23,w167,w200,w254],[w155,w200,w234,w255],[w155,w167,w200,w234],[w155,w200,w234],[w167,w200,w234,w256],[w29,w167,w200,w222],[w29,w167,w200,w234],[w29,w167,w200],[w19,w167,w200,w234],[w167,w172,w200,w234],[w137,w167,w200,w234],[w23,w70,w167,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_1 : LevelN true n16_T 3 n16_d3_1 :=
  levelStep_fast (nl := 17) (nx := n16_x2) (hintWords 128 9 [0x397ac723c6c3c012,0xc8c0ca36c8c5f4a,0x270640682]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3_2 : List (List Nat) := [[w23,w28,w167,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_2 : LevelN true n16_T 3 n16_d3_2 :=
  levelStep_fast (nl := 17) (nx := n16_x2) (hintWords 64 10 [0x10c83]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := (n16_d3_0 ++ (n16_d3_1 ++ n16_d3_2))
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := (LevelN_append n16_l3_0 (LevelN_append n16_l3_1 n16_l3_2))
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 25 = n16_d3.length := by decide +kernel
def n16_d4_0 : List (List Nat) := [[w129,w167,w200,w234],[w167,w200,w222,w234],[w23,w167,w200,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 25) (nx := n16_x3) (hintWords 256 8 [0x6b0669044d4e1b1c,0x3c6f0a4e1c093a08,0x574d5725093a0888,0x121110737271251b,0x6114470619037813,0x180b7b170c031a0c]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 3 = n16_d4.length := by decide +kernel
def n16_d5_0 : List (List Nat) := [[w167,w200,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 :=
  levelStep_fast (nl := 3) (nx := n16_x4) (hintWords 32 12 [0x8a1497088359420]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)

def n17_T : Nat := 0x686a686a686a686a
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xff00,6,[0,1,2],false) :=
  mkSlice (w := 8) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0xff00,6,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,3,5,6,11,13,14],[0,2,4,7,8,9,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,32,64,0x800,0x2000,0x4000]
def n17_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x1000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d6_0 : List (List Nat) := [[w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l6_0 : LevelN true n17_T 6 n17_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa900000087654321,0xcb]) n17_cfg (LevelN_nil true n17_T 5) rfl rfl (by decide +kernel)
def n17_d6 : List (List Nat) := n17_d6_0
theorem n17_l6 : LevelN true n17_T 6 n17_d6 := n17_l6_0
def n17_x6 := toC16 n17_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len6 : 1 = n17_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 7 :=
  lowSearch n17_B n17_l6 (by decide +kernel)

def n18_T : Nat := 0x7a7a7a7a7a7a7a7a
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1,0,1]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,16,32,64]
def n18_QM : List Nat := [1,4,0x80]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 7 5 3 8 0x1249 0x7fff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d1_0 : List (List Nat) := [[w137,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1_0 : LevelN true n18_T 1 n18_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_d1 : List (List Nat) := n18_d1_0
theorem n18_l1 : LevelN true n18_T 1 n18_d1 := n18_l1_0
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 1 = n18_d1.length := by decide +kernel
def n18_d2_0 : List (List Nat) := [[w129,w167,w234],[w34,w167,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 1) (nx := n18_x1) (hintWords 2 64 [1]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 2 = n18_d2.length := by decide +kernel
def n18_d3_0 : List (List Nat) := [[w167,w200,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 2) (nx := n18_x2) (hintWords 4 32 [0xe4]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)

def n19_T : Nat := 0x787a787a787a787a
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n19_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n19_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n19_B n6_B n6_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[1,2,3],true),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,1,2)]),(1,[(3,1,2),(2,0,3)]),(1,[(3,1,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,3,4,5,6,11,12,13,14],[0,2,7,8,9,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n19_QM : List Nat := [1,4,0x80,0x100,0x200,0x400,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d3_0 : List (List Nat) := [[w137,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
def n19_d4_0 : List (List Nat) := [[w167,w187,w200,w234,w258],[w167,w200,w234,w255,w258],[w28,w167,w200,w234,w258],[w48,w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 1) (nx := n19_x3) (hintWords 8 21 [0xa8e08a2d1]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 4 = n19_d4.length := by decide +kernel
def n19_d5_0 : List (List Nat) := [[w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 :=
  levelStep_fast (nl := 4) (nx := n19_x4) (hintWords 16 16 [0,0x2221222221229876]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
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

def n21_T : Nat := 0x7aaa7aaa7aaa7aaa
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n15_B n15_L (by decide +kernel)
def n21_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,3,5,7,9,11,12,13,14],[0,2,4,6,8,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000,0x2000,0x4000]
def n21_QM : List Nat := [1,4,16,64,0x100,0x400,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n22_T : Nat := 0x7a807a807a807a80
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xcccc,6,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n16_B n16_L (by decide +kernel)
def n22_Z : List SliceD := [(0xcccc,6,[0,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[7,9,11,12,13,14],[0,1,2,3,4,5,6,8,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [0x80,0x200,0x800,0x1000,0x2000,0x4000]
def n22_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x400,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d6_0 : List (List Nat) := [[w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l6_0 : LevelN true n22_T 6 n22_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87654321000000,0xcba900000000]) n22_cfg (LevelN_nil true n22_T 5) rfl rfl (by decide +kernel)
def n22_d6 : List (List Nat) := n22_d6_0
theorem n22_l6 : LevelN true n22_T 6 n22_d6 := n22_l6_0
def n22_x6 := toC16 n22_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len6 : 1 = n22_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 7 :=
  lowSearch n22_B n22_l6 (by decide +kernel)

def n23_T : Nat := 0x7a807aaa7a807aaa
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,8,12),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaaaaaa,5,[1,2,3,4],true) :=
  mkSlice (w := 1) n23_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n23_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n23_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n23_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s4 : SliceProp true n23_R n23_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n23_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s5 : SliceProp true n23_R n23_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n23_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s6 : SliceProp true n23_R n23_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n23_B n22_B n22_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,7,[0,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00,4,[0,1,2],false),(0xffff,5,[0,1,2,3],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
  · exact n23_s4
  · exact n23_s5
  · exact n23_s6
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(1,2,3)]),(2,[(3,2,3)]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(3,[(0,0,1)]),(1,[]),(4,[(0,0,1)]),(2,[(3,1,2),(2,0,4)]),(6,[(0,0,1)]),(5,[(0,0,1)]),(6,[(0,0,1),(0,2,4)]),(2,[(2,0,1),(0,3,4)]),(2,[(3,1,3),(2,0,4)]),(2,[(0,0,1),(2,3,4)]),(3,[(0,0,1),(2,3,4)]),(2,[(0,0,1),(1,0,1)]),(2,[(0,0,1),(3,0,1)]),(3,[(0,0,1),(1,0,2)]),(2,[(3,0,1),(2,0,1)]),(3,[(2,0,3),(0,0,1)]),(0,[(0,0,1)]),(2,[(1,1,3),(0,0,4)]),(2,[(0,0,3),(2,0,1)]),(3,[(0,0,1),(0,0,3)]),(2,[(0,1,2),(2,0,1)]),(2,[(1,0,2),(0,1,4)]),(5,[(0,0,1),(0,2,3)]),(2,[(3,2,3),(2,0,1)]),(3,[(3,2,3),(0,0,1)]),(2,[(2,0,1),(3,0,1)]),(6,[(0,1,2),(2,0,4)]),(3,[(2,0,1),(0,0,1)]),(3,[(0,0,1),(2,0,1)]),(2,[(0,0,1),(2,0,1)]),(0,[(0,0,1),(1,3,4)]),(2,[(0,0,1),(3,1,2)]),(2,[(0,0,1),(1,3,4)]),(0,[(0,0,1),(2,3,4)]),(3,[(2,0,2),(0,0,1)]),(2,[(0,0,3),(3,0,1)]),(2,[(0,0,1),(2,0,3)]),(4,[(3,1,2),(2,0,3)]),(3,[(0,0,1),(3,2,3)]),(0,[(0,0,1),(1,2,3)]),(0,[(0,0,1),(3,2,3)]),(3,[(0,0,1),(1,2,3)]),(0,[(3,2,3),(0,0,1)]),(3,[(3,2,3),(2,0,1)]),(2,[(0,0,1),(1,2,3)]),(2,[(3,2,3),(3,0,1)]),(2,[(0,1,2),(1,0,4)]),(2,[(3,1,2),(1,0,4)]),(6,[(0,0,1),(2,2,4)]),(2,[(1,1,2),(3,0,4)]),(2,[(3,0,1),(0,0,1)]),(0,[(3,0,1)]),(2,[(0,0,3),(0,0,1)]),(2,[(3,0,1),(2,0,3)]),(2,[(3,2,3),(2,0,4)]),(2,[(3,0,1),(1,2,3)]),(2,[(3,2,3),(0,0,1)]),(6,[(0,0,1),(0,3,4)]),(2,[(2,0,2),(0,3,4)]),(2,[(0,0,2),(2,3,4)]),(2,[(1,2,3),(0,0,4)]),(2,[(0,0,3),(2,0,2)]),(6,[(0,0,1),(2,3,4)]),(2,[(2,0,2),(3,3,4)]),(2,[(3,2,3),(2,0,2)]),(6,[(0,0,1),(1,3,4)]),(3,[(1,0,2),(0,0,1)]),(6,[(0,0,1),(3,3,4)]),(2,[(3,0,2),(1,3,4)]),(2,[(3,0,2),(2,0,3)]),(2,[(3,0,2),(2,3,4)]),(6,[(0,0,1),(1,0,3)]),(0,[]),(2,[(0,1,2),(2,0,4)]),(6,[(0,0,1),(0,0,2)]),(2,[(0,1,2),(0,0,1)]),(6,[(0,0,1),(0,0,3)]),(2,[(0,0,2),(1,3,4)]),(2,[(1,0,1),(0,2,4)]),(6,[(0,0,1),(3,0,3)]),(6,[(0,0,1),(2,0,3)]),(2,[(0,0,3),(1,2,4)]),(6,[(2,0,3),(0,0,1)]),(3,[(0,0,3),(0,0,1)]),(0,[(1,2,3)]),(6,[(0,0,1),(0,2,3)]),(2,[(0,1,2),(1,3,4)]),(2,[(0,1,2),(3,2,3)]),(2,[(0,1,2),(2,3,4)]),(0,[(3,2,3)]),(6,[(0,0,1),(3,2,3)]),(5,[(0,2,3),(0,0,1)]),(2,[(3,2,3),(0,1,2)]),(2,[(3,2,3),(2,1,2)]),(6,[(0,0,1),(2,2,3)]),(6,[(2,2,3),(0,0,1)]),(2,[(2,1,2),(3,2,3)]),(2,[(3,2,3),(1,0,4)]),(2,[(3,2,3),(0,0,4)]),(2,[(3,2,3),(3,0,4)]),(2,[(2,0,3),(1,2,4)]),(3,[]),(3,[(2,0,1)]),(6,[(0,0,2),(0,1,4)]),(3,[(0,0,1),(2,0,2)]),(2,[(0,0,1),(2,2,4)]),(2,[(0,0,1),(1,2,4)]),(3,[(0,0,1),(2,0,3)]),(3,[(0,0,3),(2,0,1)]),(2,[(0,0,1),(3,2,4)]),(3,[(2,0,2)]),(6,[(0,0,2)]),(5,[(2,0,1),(2,2,4)]),(2,[(0,0,1),(0,2,4)]),(2,[(0,0,2),(2,1,4)]),(6,[(0,0,2),(0,3,4)]),(6,[]),(5,[]),(6,[(0,2,3),(2,0,4)]),(3,[(0,0,2)]),(6,[(0,0,2),(2,3,4)]),(4,[]),(3,[(2,0,3)]),(2,[(0,0,2),(3,1,4)]),(2,[(3,0,2),(2,1,4)]),(2,[(3,0,1),(0,2,4)]),(4,[(2,0,1),(2,2,3)]),(6,[(1,0,3)]),(6,[(3,2,3),(2,0,4)]),(3,[(3,0,2)]),(2,[(1,1,2),(0,0,4)]),(6,[(0,0,2),(0,0,3)]),(3,[(3,2,3),(2,0,4)]),(2,[(1,1,2),(2,0,4)]),(2,[(0,0,3),(0,1,4)]),(2,[(0,0,3),(3,1,4)]),(3,[(0,0,3)]),(2,[(0,0,1),(0,0,3)]),(6,[(1,0,3),(0,2,4)]),(6,[(0,2,3),(0,0,2)]),(2,[(0,0,1),(0,1,2)]),(3,[(2,0,3),(1,2,4)]),(3,[(1,0,2)]),(3,[(2,0,2),(3,3,4)]),(6,[(0,0,2),(0,2,3)]),(6,[(0,0,2),(3,2,3)]),(5,[(0,2,3)]),(3,[(3,2,3)]),(3,[(1,2,3)]),(6,[(0,2,3),(2,0,2)]),(6,[(1,2,3),(0,0,4)]),(6,[(0,0,3),(3,0,2)]),(6,[(3,0,2),(2,1,4)]),(2,[(3,0,2),(3,1,4)]),(2,[(3,0,1),(2,2,4)]),(6,[(3,0,2),(2,3,4)]),(2,[(3,1,3),(3,1,2)]),(6,[(3,0,2),(0,3,4)]),(6,[(3,0,2)]),(2,[(3,0,1),(2,3,4)]),(6,[(0,1,2),(3,0,2)]),(2,[(3,0,1),(1,0,1)]),(6,[(3,0,2),(0,1,2)]),(2,[(2,0,2),(2,1,4)]),(2,[(3,0,1),(3,2,4)]),(2,[(1,1,2),(2,3,4)]),(2,[(2,1,2),(2,3,4)]),(2,[(3,1,2),(2,3,4)]),(2,[(3,1,3),(3,0,1)]),(2,[(3,0,1),(1,1,3)]),(2,[(3,1,3),(1,2,4)]),(2,[(1,2,3),(3,1,4)]),(3,[(3,1,3)]),(2,[(3,1,3),(1,0,1)]),(2,[(3,2,3),(1,1,4)]),(3,[(2,0,2),(0,3,4)]),(2,[(3,2,3),(1,0,1)]),(6,[(0,0,3),(0,0,2)]),(6,[(0,0,3)]),(6,[(2,0,2),(0,3,4)]),(2,[(0,0,2),(1,1,4)]),(2,[(0,0,2),(2,1,2)]),(6,[(0,0,3),(2,2,4)]),(6,[(0,0,3),(2,2,3)]),(2,[(2,1,2),(2,0,4)]),(2,[(0,0,2),(1,2,3)]),(2,[(0,0,2),(3,2,3)]),(3,[(0,0,2),(2,3,4)]),(5,[(0,1,2)]),(4,[(0,1,2)]),(5,[(0,2,3),(0,1,2)]),(6,[(0,2,3),(2,0,3)]),(6,[(0,2,3),(0,0,3)]),(2,[(0,0,3),(0,2,4)]),(2,[(0,0,3),(3,2,4)]),(2,[(0,0,3),(0,0,2)]),(2,[(0,0,3),(3,0,2)]),(2,[(0,0,2),(2,0,3)]),(6,[(1,0,3),(2,0,3)]),(2,[(0,0,2),(0,0,3)]),(6,[(1,0,2),(0,3,4)]),(6,[(0,1,2)]),(5,[(0,1,2),(0,2,3)]),(6,[(0,1,2),(0,0,3)]),(6,[(0,0,3),(0,1,2)]),(3,[(3,1,3),(2,0,4)]),(6,[(0,1,2),(0,2,3)]),(3,[(1,2,3),(3,1,4)]),(2,[(0,1,2),(2,0,2)]),(3,[(0,0,2),(1,3,4)]),(3,[(1,1,3)]),(6,[(0,1,2),(3,0,3)]),(6,[(0,2,3)]),(6,[(0,0,3),(0,2,3)]),(2,[(0,0,2),(0,1,2)]),(2,[(2,1,2),(2,0,2)]),(6,[(2,2,3),(0,0,3)]),(2,[(2,1,2),(0,0,2)]),(6,[(3,0,3)]),(6,[(3,0,3),(2,0,3)]),(2,[(3,2,3),(0,0,2)]),(2,[(3,2,3),(3,0,2)]),(6,[(0,1,2),(1,0,3)]),(3,[(1,0,2),(0,1,4)]),(2,[(1,0,2),(3,1,4)]),(3,[(1,0,2),(3,1,4)]),(6,[(1,0,3),(0,1,2)]),(3,[(1,0,2),(0,3,4)]),(2,[(1,0,2),(0,3,4)]),(6,[(1,0,3),(0,1,4)]),(4,[(3,1,2)]),(6,[(2,0,3),(2,2,4)]),(2,[(3,0,1),(1,2,4)]),(6,[(2,0,3)]),(3,[(0,0,3),(1,2,4)]),(6,[(2,0,3),(2,2,3)]),(2,[(2,0,2),(1,1,4)]),(6,[(0,1,2),(2,0,3)]),(6,[(2,0,3),(0,1,2)]),(2,[(0,1,2),(0,0,2)]),(2,[(2,0,2),(0,1,2)]),(6,[(2,0,3),(0,2,3)]),(2,[(2,0,2),(2,1,2)]),(3,[(3,0,2),(2,1,4)]),(6,[(3,0,3),(2,1,4)]),(2,[(3,0,2),(1,2,3)]),(2,[(2,1,2),(1,0,4)]),(6,[(3,0,3),(2,2,4)]),(3,[(3,0,2),(2,3,4)]),(2,[(1,1,3),(3,2,4)]),(3,[(3,0,2),(1,1,4)]),(2,[(3,0,2),(1,1,4)]),(6,[(3,0,3),(0,1,2)]),(2,[(2,0,1),(2,2,4)]),(6,[(2,0,2),(2,3,4)]),(2,[(3,2,3),(1,0,2)]),(2,[(0,0,3),(1,1,4)]),(2,[(0,0,3),(1,0,1)]),(2,[(0,0,3),(2,1,4)]),(2,[(2,0,1),(3,3,4)]),(3,[(0,0,3),(1,1,4)]),(3,[(2,0,1),(0,3,4)]),(2,[(2,0,1),(2,0,3)]),(3,[(2,0,1),(0,0,3)]),(2,[(0,0,3),(2,1,2)]),(2,[(0,0,3),(3,1,2)]),(2,[(0,1,2),(2,0,3)]),(2,[(0,0,3),(0,1,2)]),(6,[(0,1,2),(0,0,4)]),(6,[(0,1,2),(3,0,4)]),(2,[(3,1,3),(2,0,1)]),(3,[(3,1,3),(0,0,1)]),(3,[(1,0,1)]),(6,[(0,1,2),(1,0,4)]),(2,[(2,0,3),(1,1,4)]),(2,[(1,0,1),(0,3,4)]),(3,[(1,0,1),(0,3,4)]),(2,[(1,1,2),(0,1,2)]),(2,[(3,1,3),(0,1,2)]),(2,[(2,0,1),(3,1,2)]),(2,[(2,0,1),(0,1,2)]),(2,[(2,0,1),(1,1,3)]),(2,[(3,1,3),(0,0,1)]),(3,[(3,1,3),(2,0,1)]),(3,[(2,0,1),(3,1,3)]),(2,[(2,0,1),(1,2,4)]),(3,[(2,0,1),(3,2,3)]),(3,[(2,0,1),(1,2,3)]),(6,[(2,0,1),(2,2,4)]),(2,[(2,0,1),(1,2,3)]),(3,[(3,0,1),(2,3,4)]),(3,[(3,0,1)]),(3,[(0,1,2)]),(6,[(0,1,2),(0,3,4)]),(3,[(0,1,2),(2,3,4)]),(6,[(0,1,2),(3,3,4)]),(3,[(3,1,3),(0,1,2)]),(2,[(3,1,3),(2,1,2)]),(6,[(0,1,2),(2,3,4)]),(3,[(1,1,2)]),(6,[(0,1,2),(1,3,4)]),(2,[(0,1,2),(3,1,2)]),(3,[(1,1,2),(2,3,4)]),(3,[(2,1,2)]),(5,[(0,2,3),(0,1,4)]),(5,[(0,2,3),(3,1,4)]),(3,[(3,2,3),(1,1,4)]),(3,[(3,1,3),(1,2,4)]),(5,[(3,1,2)]),(5,[(0,2,3),(3,1,2)]),(3,[(2,1,2),(2,3,4)]),(3,[(3,1,2),(2,0,4)]),(2,[(3,1,2),(1,3,4)]),(3,[(3,1,2),(2,3,4)]),(3,[(3,1,2)]),(2,[(3,1,2),(3,1,3)]),(3,[(3,1,2),(3,1,3)]),(2,[(0,1,2),(1,1,2)]),(2,[(3,1,2),(0,1,2)]),(2,[(3,2,3),(3,1,2)]),(3,[(3,1,3),(1,0,4)]),(2,[(1,1,2),(1,3,4)]),(6,[(0,2,3),(0,1,2)]),(2,[(0,1,2),(1,1,3)]),(2,[(0,1,2),(3,1,3)]),(2,[(0,1,2),(1,2,3)]),(6,[(0,1,2),(3,2,3)]),(3,[(1,1,2),(1,3,4)]),(2,[(3,2,3),(0,1,4)]),(6,[(0,2,3),(1,0,4)]),(6,[(3,2,3)]),(6,[(3,2,3),(2,2,3)]),(6,[(0,2,3),(1,2,3)]),(6,[(2,2,3),(2,0,4)]),(6,[(2,2,3)]),(5,[(2,2,3)]),(6,[(2,2,3),(2,0,3)]),(2,[(3,2,3),(2,1,4)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[1,3,5,7,9,11,12,13,14,23,25,27,28,29,30],[0,2,4,6,8,10,15,16,17,19,20,21,22,24,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n23_QM : List Nat := [1,4,16,64,0x100,0x400,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x4000000,0x80000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 357 357 65535 15 16 65536 0x100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d1_0 : List (List Nat) := [[w112,w245],[w113,w244],[w118,w248]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l1_0 : LevelN true n23_T 1 n23_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 0) rfl rfl (by decide +kernel)
def n23_d1 : List (List Nat) := n23_d1_0
theorem n23_l1 : LevelN true n23_T 1 n23_d1 := n23_l1_0
def n23_x1 := toC16 n23_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len1 : 3 = n23_d1.length := by decide +kernel
def n23_d2_0 : List (List Nat) := [[w112,w158,w240],[w112,w254,w259],[w16,w112,w248],[w36,w112,w223],[w112,w163,w223],[w37,w112,w223],[w112,w158,w223],[w112,w156,w226],[w112,w157,w223],[w17,w112,w251],[w112,w223,w246],[w22,w112,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 3) (nx := n23_x1) (hintWords 512 7 [0x7165b2d96cb65]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2_1 : List (List Nat) := [[w110,w251,w258],[w103,w187,w259],[w35,w115,w223],[w156,w187,w231],[w113,w156,w223],[w59,w167,w244],[w114,w156,w223],[w56,w178,w258],[w113,w254,w258],[w56,w167,w244],[w18,w112,w251],[w163,w205,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_1 : LevelN true n23_T 2 n23_d2_1 :=
  levelStep_fast (nl := 3) (nx := n23_x1) (hintWords 512 7 [0x12365b359acd66]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2_2 : List (List Nat) := [[w41,w163,w223],[w41,w142,w258],[w167,w194,w248],[w167,w187,w245],[w41,w118,w223],[w167,w206,w234],[w35,w167,w247],[w41,w115,w243],[w36,w167,w248],[w41,w167,w245],[w115,w184,w244],[w36,w163,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_2 : LevelN true n23_T 2 n23_d2_2 :=
  levelStep_fast (nl := 3) (nx := n23_x1) (hintWords 512 7 [0x246ce91b3d96ce91,0x12365]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2_3 : List (List Nat) := [[w163,w187,w244],[w58,w119,w244],[w54,w115,w244],[w33,w167,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_3 : LevelN true n23_T 2 n23_d2_3 :=
  levelStep_fast (nl := 3) (nx := n23_x1) (hintWords 512 7 [0xe2cd66]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2 : List (List Nat) := ((n23_d2_0 ++ n23_d2_1) ++ (n23_d2_2 ++ n23_d2_3))
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := (LevelN_append (LevelN_append n23_l2_0 n23_l2_1) (LevelN_append n23_l2_2 n23_l2_3))
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 40 = n23_d2.length := by decide +kernel
def n23_d3_0 : List (List Nat) := [[w94,w110,w167,w258],[w94,w112,w158,w258],[w112,w129,w158,w223],[w16,w41,w129,w223],[w36,w129,w234,w258],[w112,w158,w242,w258],[w41,w115,w234,w258],[w41,w112,w234,w259],[w112,w248,w258,w278],[w16,w41,w112,w223],[w36,w112,w234,w258],[w8,w112,w167,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x5a2cf68b3d9aca29,0x169]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_1 : List (List Nat) := [[w112,w163,w234,w258],[w37,w112,w234,w258],[w112,w125,w167,w223],[w104,w167,w234,w268],[w104,w108,w167,w223],[w112,w158,w234,w258],[w81,w112,w167,w223],[w3,w112,w156,w223],[w12,w112,w167,w223],[w105,w167,w234,w258],[w112,w167,w250,w258],[w17,w112,w167,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_1 : LevelN true n23_T 3 n23_d3_1 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x5b2d76bb5daad569,0xb75b6d622]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_2 : List (List Nat) := [[w112,w251,w258,w287],[w31,w112,w251,w258],[w16,w112,w223,w251],[w16,w27,w112,w223],[w112,w167,w226,w258],[w112,w167,w223,w260],[w109,w167,w223,w258],[w110,w167,w223,w258],[w112,w158,w223,w258],[w112,w158,w223,w278],[w112,w126,w167,w223],[w16,w112,w171,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_2 : LevelN true n23_T 3 n23_d3_2 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x5a07771b5db2e16f,0x16b]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_3 : List (List Nat) := [[w16,w112,w158,w223],[w112,w158,w167,w223],[w112,w158,w223],[w16,w112,w167,w236],[w112,w158,w237,w258],[w112,w158,w224,w258],[w94,w158,w234,w258],[w112,w158,w252,w258],[w75,w112,w158,w258],[w112,w158,w223,w234],[w15,w112,w158,w234],[w30,w112,w158,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_3 : LevelN true n23_T 3 n23_d3_3 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0xeed76bb85bed169,0x2d76b]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_4 : List (List Nat) := [[w141,w167,w230,w278],[w94,w136,w234,w258],[w94,w149,w158,w258],[w94,w158,w223,w234],[w15,w94,w158,w234],[w3,w129,w156,w230],[w129,w149,w158,w223],[w129,w158,w223,w234],[w129,w156,w226,w234],[w129,w223,w234,w246],[w27,w129,w234,w260],[w22,w129,w223,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_4 : LevelN true n23_T 3 n23_d3_4 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x2e16fb65aed76b]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_5 : List (List Nat) := [[w22,w129,w234,w258],[w23,w129,w158,w223],[w20,w129,w158,w223],[w129,w158,w223,w252],[w75,w129,w158,w223],[w116,w158,w234,w258],[w95,w158,w234,w258],[w129,w158,w234,w238],[w129,w158,w234,w240],[w129,w158,w234,w239],[w98,w158,w234,w258],[w143,w158,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_5 : LevelN true n23_T 3 n23_d3_5 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0xb29bad76b]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_6 : List (List Nat) := [[w117,w158,w234,w258],[w112,w152,w167,w223],[w167,w210,w223,w278],[w112,w149,w158,w223],[w149,w156,w200,w226],[w34,w149,w158,w223],[w112,w158,w200,w223],[w32,w149,w158,w223],[w68,w158,w200,w223],[w149,w158,w202,w258],[w138,w158,w223,w234],[w15,w138,w158,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_6 : LevelN true n23_T 3 n23_d3_6 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x5aed76b52daed87e]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_7 : List (List Nat) := [[w60,w167,w173,w258],[w62,w167,w173,w258],[w1,w103,w187,w258],[w41,w102,w187,w258],[w41,w71,w187,w258],[w41,w70,w187,w259],[w41,w175,w258,w278],[w36,w70,w187,w258],[w45,w58,w70,w258],[w74,w167,w187,w258],[w70,w163,w187,w258],[w167,w187,w204,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_7 : LevelN true n23_T 3 n23_d3_7 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x20ee572]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_8 : List (List Nat) := [[w37,w70,w187,w258],[w167,w174,w187,w258],[w158,w187,w249,w258],[w70,w187,w217,w258],[w59,w76,w167,w258],[w76,w167,w187,w260],[w62,w76,w167,w258],[w167,w187,w209,w223],[w41,w81,w167,w223],[w81,w167,w202,w223],[w156,w167,w187,w250],[w35,w115,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_8 : LevelN true n23_T 3 n23_d3_8 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x2e6be]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_9 : List (List Nat) := [[w35,w58,w167,w223],[w115,w156,w187,w223],[w84,w167,w187,w223],[w62,w156,w167,w223],[w59,w156,w167,w223],[w31,w156,w187,w251],[w156,w167,w187,w226],[w82,w167,w187,w223],[w83,w167,w187,w223],[w61,w156,w167,w223],[w167,w187,w190,w223],[w12,w41,w167,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_9 : LevelN true n23_T 3 n23_d3_9 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x38aeae0b9dd1bb73,0xbbdb2ed75]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_10 : List (List Nat) := [[w12,w167,w202,w223],[w13,w167,w187,w226],[w16,w121,w167,w223],[w107,w167,w234,w258],[w18,w167,w207,w234],[w115,w207,w234,w258],[w16,w167,w207,w223],[w43,w167,w234,w258],[w48,w56,w167,w258],[w47,w56,w167,w258],[w56,w167,w254,w258],[w56,w70,w167,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_10 : LevelN true n23_T 3 n23_d3_10 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x91bd5e6f10c]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_11 : List (List Nat) := [[w41,w167,w250,w258],[w167,w202,w250,w258],[w130,w234,w250,w258],[w104,w167,w234,w266],[w58,w104,w167,w223],[w6,w112,w167,w223],[w112,w167,w192,w223],[w18,w112,w167,w223],[w126,w167,w187,w223],[w112,w158,w187,w223],[w112,w167,w194,w223],[w94,w158,w187,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_11 : LevelN true n23_T 3 n23_d3_11 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x5a2d0ddbddb6d569]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_12 : List (List Nat) := [[w167,w187,w214,w223],[w6,w167,w205,w234],[w115,w205,w234,w258],[w41,w162,w223,w278],[w6,w41,w167,w223],[w41,w163,w234,w258],[w41,w119,w223,w278],[w41,w167,w192,w223],[w41,w115,w202,w258],[w41,w115,w235,w258],[w41,w93,w115,w258],[w41,w115,w223,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_12 : LevelN true n23_T 3 n23_d3_12 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x5f6f88348df5237c,0x2e634]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_13 : List (List Nat) := [[w30,w41,w115,w258],[w16,w167,w187,w248],[w41,w165,w223,w258],[w18,w41,w167,w223],[w36,w167,w187,w223],[w41,w167,w194,w223],[w41,w118,w234,w258],[w41,w167,w208,w223],[w35,w167,w234,w262],[w35,w38,w167,w223],[w36,w167,w234,w263],[w16,w41,w167,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_13 : LevelN true n23_T 3 n23_d3_13 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x5fed180b3e02ff7e,0x30583b9e0b0381]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_14 : List (List Nat) := [[w4,w167,w205,w234],[w4,w41,w167,w223],[w16,w167,w202,w205],[w16,w41,w167,w201],[w41,w115,w253,w258],[w41,w115,w203,w258],[w41,w167,w247,w258],[w16,w41,w167,w248],[w41,w167,w225,w258],[w41,w167,w223,w259],[w41,w167,w226,w258],[w41,w167,w223,w260]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_14 : LevelN true n23_T 3 n23_d3_14 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x6112291bea47057c,0xb3e1b0b83]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_15 : List (List Nat) := [[w39,w167,w223,w258],[w40,w167,w223,w258],[w36,w41,w167,w223],[w41,w158,w167,w223],[w16,w41,w167,w236],[w36,w167,w202,w258],[w66,w167,w187,w223],[w64,w158,w187,w223],[w158,w177,w187,w258],[w45,w115,w234,w258],[w115,w184,w254,w258],[w3,w162,w187,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_15 : LevelN true n23_T 3 n23_d3_15 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x4cd236bc2da30d81,0x3770f6b]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_16 : List (List Nat) := [[w163,w167,w187,w223],[w163,w187,w223],[w163,w187,w254,w258],[w36,w163,w234,w258],[w163,w187,w252,w258],[w73,w163,w187,w258],[w48,w163,w187,w258],[w163,w187,w223,w234],[w58,w119,w254,w258],[w58,w119,w167,w223],[w37,w167,w187,w223],[w54,w115,w254,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_16 : LevelN true n23_T 3 n23_d3_16 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x6268943c45a6fb69,0x5e69083c4e22f883,0xc5de6d58a]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_17 : List (List Nat) := [[w54,w115,w167,w223],[w54,w62,w167,w223],[w54,w167,w223,w265],[w167,w187,w193,w223],[w55,w167,w187,w223],[w54,w167,w188,w223],[w54,w61,w167,w223],[w167,w187,w231,w258],[w16,w146,w187,w251],[w153,w167,w187,w223],[w166,w187,w251,w258],[w148,w187,w251,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_17 : LevelN true n23_T 3 n23_d3_17 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0xc65d28773]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_18 : List (List Nat) := [[w158,w187,w223,w251],[w16,w52,w167,w223],[w27,w158,w187,w223],[w78,w167,w187,w223],[w16,w120,w167,w223],[w16,w44,w167,w223],[w167,w187,w217,w223],[w118,w167,w187,w223],[w167,w194,w223,w233],[w158,w196,w223,w234],[w148,w167,w202,w258],[w129,w158,w187,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_18 : LevelN true n23_T 3 n23_d3_18 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0x16b68605bad0]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3_19 : List (List Nat) := [[w28,w129,w158,w223],[w158,w167,w202,w223],[w158,w177,w200,w223],[w67,w158,w187,w223],[w167,w200,w217,w223],[w15,w158,w167,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_19 : LevelN true n23_T 3 n23_d3_19 :=
  levelStep_fast (nl := 40) (nx := n23_x2) (hintWords 512 7 [0xa5b5daed76b]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3 : List (List Nat) := ((((n23_d3_0 ++ n23_d3_1) ++ (n23_d3_2 ++ (n23_d3_3 ++ n23_d3_4))) ++ ((n23_d3_5 ++ n23_d3_6) ++ (n23_d3_7 ++ (n23_d3_8 ++ n23_d3_9)))) ++ (((n23_d3_10 ++ n23_d3_11) ++ (n23_d3_12 ++ (n23_d3_13 ++ n23_d3_14))) ++ ((n23_d3_15 ++ n23_d3_16) ++ (n23_d3_17 ++ (n23_d3_18 ++ n23_d3_19)))))
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n23_l3_0 n23_l3_1) (LevelN_append n23_l3_2 (LevelN_append n23_l3_3 n23_l3_4))) (LevelN_append (LevelN_append n23_l3_5 n23_l3_6) (LevelN_append n23_l3_7 (LevelN_append n23_l3_8 n23_l3_9)))) (LevelN_append (LevelN_append (LevelN_append n23_l3_10 n23_l3_11) (LevelN_append n23_l3_12 (LevelN_append n23_l3_13 n23_l3_14))) (LevelN_append (LevelN_append n23_l3_15 n23_l3_16) (LevelN_append n23_l3_17 (LevelN_append n23_l3_18 n23_l3_19)))))
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 234 = n23_d3.length := by decide +kernel
def n23_d4_0 : List (List Nat) := [[w90,w112,w167,w258,w278],[w112,w141,w167,w258,w278],[w94,w112,w164,w167,w258],[w3,w94,w112,w167,w258],[w94,w112,w167,w258,w290],[w16,w94,w112,w167,w258],[w112,w167,w230,w258,w278],[w112,w134,w167,w234,w258],[w112,w167,w241,w258,w278],[w16,w112,w129,w167,w223],[w126,w129,w167,w234,w258],[w112,w129,w158,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0xa44020b35944420,0x59ad5690c5a6d167,0x167]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_1 : List (List Nat) := [[w38,w112,w167,w234,w258],[w41,w108,w167,w234,w258],[w41,w112,w164,w234,w258],[w3,w41,w112,w234,w258],[w38,w41,w112,w234,w258],[w1,w41,w112,w234,w258],[w41,w112,w223,w258,w278],[w41,w112,w234,w258,w290],[w16,w41,w112,w234,w258],[w112,w167,w223,w269,w278],[w8,w112,w167,w234,w258],[w112,w125,w167,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_1 : LevelN true n23_T 4 n23_d4_1 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x5ac5a22b58b6d61c,0x5c2dd6fb75b4636c,0xb9dcae171]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_2 : List (List Nat) := [[w104,w108,w167,w234,w258],[w104,w112,w167,w223,w278],[w112,w167,w234,w258,w268],[w108,w112,w167,w223,w258],[w76,w112,w167,w258,w278],[w81,w112,w167,w234,w258],[w3,w112,w156,w234,w258],[w112,w156,w167,w223,w278],[w112,w167,w228,w258,w278],[w12,w112,w167,w234,w258],[w13,w112,w167,w223,w278],[w72,w112,w164,w167,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_2 : LevelN true n23_T 4 n23_d4_2 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x66e975b9dd6e819,0x8aed77bb0d2eb70,0x5e6f376bc5dc2778,35]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_3 : List (List Nat) := [[w112,w167,w234,w258,w274],[w112,w164,w167,w223,w258],[w112,w167,w223,w258,w281],[w112,w223,w251,w258,w278],[w27,w112,w223,w258,w278],[w3,w112,w167,w223,w258],[w112,w167,w223,w258,w287],[w31,w112,w167,w223,w258],[w112,w167,w223,w257,w278],[w112,w167,w223,w258,w290],[w16,w112,w167,w223,w258],[w16,w112,w167,w223,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_3 : LevelN true n23_T 4 n23_d4_3 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x5f6f83111de6f77a,0x8f0581c0082ff7e,0xe6fc391cdf70778,0xf479851c8e47584,0x186]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_4 : List (List Nat) := [[w16,w112,w167,w223],[w112,w126,w167,w234,w258],[w16,w112,w171,w234,w258],[w16,w112,w158,w234,w258],[w112,w158,w167,w234,w258],[w112,w158,w234,w258],[w16,w112,w167,w224,w258],[w141,w167,w234,w270,w278],[w94,w101,w167,w234,w258],[w94,w167,w230,w258,w278],[w94,w124,w167,w258,w278],[w94,w134,w167,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_4 : LevelN true n23_T 4 n23_d4_4 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x62f1589c45e6e187,0x5bf017f1f5b8798c,0xef138ec6e22ed87,0x6431f66b7dc7143b,0x63b2993c5e172591,0x6572a2b]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_5 : List (List Nat) := [[w94,w129,w158,w234,w258],[w94,w144,w167,w234,w258],[w7,w141,w167,w234,w278],[w94,w97,w167,w234,w258],[w94,w149,w167,w258,w290],[w16,w94,w149,w167,w258],[w81,w94,w167,w234,w258],[w3,w94,w156,w234,w258],[w12,w94,w167,w234,w258],[w94,w167,w234,w258,w274],[w16,w94,w171,w234,w258],[w16,w94,w158,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_5 : LevelN true n23_T 4 n23_d4_5 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x63f1f8fcbe5b2b66,0x18f]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_6 : List (List Nat) := [[w94,w158,w167,w234,w258],[w94,w158,w234,w258],[w127,w129,w158,w234,w258],[w3,w129,w156,w234,w270],[w129,w156,w167,w230,w278],[w90,w167,w230,w258,w278],[w129,w230,w251,w258,w278],[w24,w129,w230,w258,w278],[w3,w129,w167,w230,w258],[w129,w167,w230,w258,w289],[w3,w100,w129,w156,w234],[w100,w129,w158,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_6 : LevelN true n23_T 4 n23_d4_6 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x14b3398bb59b2e49,0xa0ab951466b3415,0x2b9a]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_7 : List (List Nat) := [[w16,w129,w149,w167,w223],[w129,w149,w158,w234,w258],[w81,w129,w167,w223,w234],[w3,w129,w156,w223,w234],[w3,w15,w129,w156,w234],[w12,w129,w167,w223,w234],[w129,w167,w234,w250,w258],[w27,w129,w164,w234,w258],[w129,w234,w251,w258,w287],[w31,w129,w234,w251,w258],[w16,w129,w223,w234,w251],[w3,w27,w129,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_7 : LevelN true n23_T 4 n23_d4_7 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x5df399bcbdd8579b,0x5e73815115e33b9c,0x33f7fcf5fafb7b]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_8 : List (List Nat) := [[w27,w129,w234,w258,w287],[w27,w31,w129,w234,w258],[w16,w27,w129,w223,w234],[w25,w27,w129,w234,w258],[w0,w27,w129,w234,w258],[w27,w129,w234,w258,w290],[w16,w27,w129,w234,w258],[w129,w148,w167,w234,w258],[w129,w158,w223,w234,w258],[w16,w129,w171,w223,w234],[w16,w129,w158,w223,w234],[w129,w158,w167,w223,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_8 : LevelN true n23_T 4 n23_d4_8 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x684d985d0e7f01a0,0x6245229c46702a15,0x68b378a]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_9 : List (List Nat) := [[w129,w158,w223,w234],[w3,w129,w159,w234,w258],[w15,w129,w158,w167,w234],[w15,w129,w158,w234],[w129,w135,w158,w234,w258],[w129,w158,w234,w237,w258],[w129,w158,w224,w234,w258],[w23,w129,w158,w234,w258],[w129,w158,w234,w242,w258],[w20,w129,w158,w234,w258],[w129,w147,w158,w234,w258],[w129,w158,w234,w252,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_9 : LevelN true n23_T 4 n23_d4_9 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x6833d98d1e2f2567,0x6702a150a8574ba4,0x17f39a7d36373393,0x6a02b7624857398e,0x56ec15d4e3ed5a2,0x1b349ab0c64347aa,21]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_10 : List (List Nat) := [[w21,w129,w158,w234,w258],[w75,w129,w158,w234,w258],[w30,w129,w158,w234,w258],[w41,w94,w149,w258,w278],[w41,w149,w234,w258,w281],[w41,w108,w149,w234,w258],[w94,w149,w167,w258,w281],[w94,w108,w149,w167,w258],[w88,w112,w167,w234,w258],[w112,w152,w167,w234,w258],[w86,w112,w167,w223,w278],[w16,w112,w149,w167,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_10 : LevelN true n23_T 4 n23_d4_10 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x6b34b91d417f4c49,0x6bb5fae3f65339ad,0x7db0]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_11 : List (List Nat) := [[w112,w149,w158,w234,w258],[w32,w88,w167,w234,w258],[w87,w167,w200,w234,w278],[w32,w167,w223,w272,w278],[w32,w152,w167,w234,w258],[w149,w152,w167,w200,w223],[w123,w167,w234,w258,w280],[w123,w152,w167,w234,w258],[w123,w164,w167,w234,w258],[w3,w123,w167,w234,w258],[w123,w167,w234,w258,w290],[w16,w123,w167,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_11 : LevelN true n23_T 4 n23_d4_11 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x6b907af41ec07797,0x8d]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_12 : List (List Nat) := [[w152,w167,w211,w234,w258],[w81,w149,w167,w200,w223],[w3,w149,w156,w200,w223],[w12,w149,w167,w200,w223],[w149,w167,w200,w250,w258],[w149,w200,w251,w258,w287],[w31,w149,w200,w251,w258],[w16,w149,w200,w223,w251],[w16,w27,w149,w200,w223],[w149,w158,w200,w223,w258],[w16,w149,w171,w200,w223],[w16,w149,w158,w200,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_12 : LevelN true n23_T 4 n23_d4_12 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x236f1b14bddd2e91,0x5fd417ebedeef297,0x25d408c3661700a2,0xc4a994b88]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_13 : List (List Nat) := [[w149,w158,w167,w200,w223],[w149,w158,w200,w223],[w16,w112,w167,w200,w223],[w16,w32,w149,w167,w223],[w16,w68,w167,w200,w223],[w16,w34,w149,w167,w223],[w16,w122,w167,w234,w258],[w149,w158,w200,w224,w258],[w34,w149,w158,w234,w258],[w112,w158,w200,w234,w258],[w32,w149,w158,w234,w258],[w68,w158,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_13 : LevelN true n23_T 4 n23_d4_13 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x6cf60a54becb378a,0x289408c466d7698b,0xaf6a2b15ed366a5,0x6cb6d764be3857b2,0x6d6edb4db5db6688]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_14 : List (List Nat) := [[w75,w149,w158,w200,w258],[w138,w167,w230,w258,w278],[w138,w140,w167,w234,w258],[w16,w138,w158,w234,w258],[w138,w158,w234,w258],[w77,w167,w173,w187,w258],[w167,w173,w187,w258,w283],[w167,w173,w187,w258,w285],[w58,w167,w173,w187,w258],[w167,w173,w187,w258,w290],[w16,w167,w173,w187,w258],[w41,w103,w187,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_14 : LevelN true n23_T 4 n23_d4_14 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x2bf73b8dbe3eed91,0xdd8eb743b]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_15 : List (List Nat) := [[w38,w41,w70,w187,w258],[w1,w41,w70,w187,w258],[w41,w70,w258,w276,w278],[w14,w41,w70,w258,w278],[w41,w70,w187,w258,w285],[w41,w58,w70,w187,w258],[w41,w70,w187,w258,w290],[w16,w41,w70,w187,w258],[w45,w70,w187,w258,w278],[w63,w70,w167,w187,w258],[w58,w70,w167,w184,w258],[w167,w175,w187,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_15 : LevelN true n23_T 4 n23_d4_15 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x6ff77be1a6f463bc,0x37fc1489af83c0]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_16 : List (List Nat) := [[w6,w70,w167,w187,w258],[w70,w161,w187,w258,w278],[w70,w167,w187,w258,w264],[w70,w167,w187,w192,w258],[w54,w58,w70,w167,w258],[w70,w167,w187,w258,w266],[w16,w79,w167,w187,w258],[w79,w167,w187,w258],[w16,w70,w158,w187,w258],[w70,w158,w187,w258],[w70,w167,w187,w194,w258],[w79,w167,w187,w200,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_16 : LevelN true n23_T 4 n23_d4_16 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x71788ba5cae387c2,0x2e182b5e32f55eb5,0x7207a3de3b087a3d,0xe030583c0]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_17 : List (List Nat) := [[w158,w200,w234,w249,w258],[w138,w158,w200,w234,w258],[w70,w158,w187,w200,w258],[w76,w81,w167,w187,w258],[w76,w81,w167,w200,w223],[w76,w167,w187,w258,w282],[w76,w164,w167,w187,w258],[w41,w76,w167,w258,w278],[w3,w76,w167,w187,w258],[w76,w167,w187,w258,w285],[w58,w76,w167,w187,w258],[w76,w167,w187,w258,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_17 : LevelN true n23_T 4 n23_d4_17 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x1cb0972b93c7]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_18 : List (List Nat) := [[w16,w76,w167,w187,w258],[w16,w76,w167,w200,w223],[w81,w156,w167,w187,w223],[w167,w187,w209,w234,w258],[w41,w81,w167,w234,w258],[w81,w167,w187,w223],[w34,w81,w167,w223,w234],[w81,w167,w187,w200,w223],[w156,w167,w187,w234,w274],[w48,w156,w167,w234,w274],[w156,w164,w167,w187,w223],[w156,w167,w200,w234,w250]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_18 : LevelN true n23_T 4 n23_d4_18 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x7312ec2e693b98ce,0x2979dcdbba994ed1,0x1cf11f3d36c2]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_19 : List (List Nat) := [[w167,w187,w216,w223,w278],[w35,w58,w167,w234,w258],[w35,w167,w187,w223,w278],[w41,w156,w167,w223,w278],[w167,w180,w187,w234,w258],[w115,w156,w187,w234,w258],[w58,w156,w167,w187,w223],[w156,w167,w187,w223,w290],[w16,w156,w167,w187,w223],[w156,w167,w187,w223,w282],[w156,w187,w223,w251,w278],[w27,w156,w187,w223,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_19 : LevelN true n23_T 4 n23_d4_19 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x374c3d1e8049b8dd,0x7419edc11f34f3d1,0x29d7fd1e9377a4e0,0x7559ce41ea9ba9d3,0x1d6]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_20 : List (List Nat) := [[w3,w156,w167,w187,w223],[w156,w167,w187,w223,w285],[w156,w167,w187,w223,w287],[w31,w156,w167,w187,w223],[w31,w156,w200,w234,w251],[w57,w167,w234,w258,w285],[w2,w57,w167,w234,w258],[w167,w187,w232,w258,w285],[w167,w187,w234,w258,w277],[w167,w186,w232,w258,w284],[w41,w167,w228,w258,w278],[w3,w167,w187,w228,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_20 : LevelN true n23_T 4 n23_d4_20 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x29fb0e5bc237ae97,0x343add65329bb5d9,0x68309a0d0]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_21 : List (List Nat) := [[w167,w187,w228,w258,w285],[w167,w187,w228,w258,w288],[w167,w187,w190,w234,w258],[w12,w41,w167,w234,w258],[w12,w167,w187,w223],[w12,w34,w167,w223,w234],[w12,w167,w187,w200,w223],[w167,w187,w191,w223,w278],[w13,w41,w167,w223,w278],[w3,w13,w167,w187,w223],[w13,w167,w187,w223,w285],[w13,w167,w187,w223,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_21 : LevelN true n23_T 4 n23_d4_21 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x25dbbdc26f6da0f9,0x777b9797eb75a3db,0x7798423ee375a0a5,0x3e584d0]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_22 : List (List Nat) := [[w121,w167,w223,w258,w278],[w121,w167,w234,w258,w290],[w16,w121,w167,w234,w258],[w91,w167,w234,w258,w290],[w16,w91,w167,w234,w258],[w27,w132,w234,w258,w278],[w16,w132,w167,w223,w234],[w16,w151,w167,w200,w223],[w167,w187,w221,w234,w258],[w167,w207,w234,w258,w285],[w58,w167,w207,w234,w258],[w167,w207,w234,w258,w286]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_22 : LevelN true n23_T 4 n23_d4_22 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x47bfdfeff83be23,0x1e11884bc5e1]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_23 : List (List Nat) := [[w42,w167,w207,w234,w258],[w167,w207,w223,w258,w278],[w167,w207,w234,w258,w290],[w16,w167,w207,w234,w258],[w106,w167,w187,w234,w258],[w80,w115,w187,w234,w258],[w16,w80,w167,w187,w223],[w72,w167,w187,w219,w258],[w41,w72,w164,w167,w258],[w41,w167,w234,w258,w274],[w56,w167,w187,w234,w258],[w56,w167,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_23 : LevelN true n23_T 4 n23_d4_23 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x78c09e401f8c69e2,0x19227dff1f4dc1e2,0x79da1e60c8b7ca2d,0x341a1e8]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_24 : List (List Nat) := [[w112,w167,w219,w234,w258],[w41,w167,w219,w234,w258],[w167,w187,w219,w223,w258],[w41,w164,w167,w223,w258],[w167,w187,w215,w234,w258],[w167,w181,w187,w234,w258],[w54,w164,w167,w187,w223],[w167,w187,w223,w250,w258],[w167,w187,w250,w258],[w34,w167,w234,w250,w258],[w167,w187,w200,w250,w258],[w167,w195,w234,w250,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_24 : LevelN true n23_T 4 n23_d4_24 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x773d2d0898c45b13,0x7a6f6c27cb41bad0,0x3f5f21a89b41a1cf,0x343d4dd]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_25 : List (List Nat) := [[w50,w167,w234,w250,w258],[w58,w104,w167,w234,w258],[w104,w167,w187,w223,w278],[w112,w167,w223,w276,w278],[w6,w112,w167,w234,w258],[w112,w167,w192,w234,w258],[w54,w112,w167,w223,w278],[w112,w167,w234,w258,w266],[w58,w112,w167,w223,w258],[w112,w167,w223,w258,w285],[w16,w112,w167,w187,w223],[w126,w167,w187,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_25 : LevelN true n23_T 4 n23_d4_25 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x7b5bbedf6781a1eb,0x343dfefb97bae3ee,0x7c06234f6fbbc1ec,0x7c6ddeef9fc9bbf1]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_26 : List (List Nat) := [[w112,w158,w187,w234,w258],[w112,w167,w194,w234,w258],[w115,w187,w220,w234,w258],[w167,w187,w213,w223,w278],[w16,w167,w187,w220,w223],[w167,w187,w214,w234,w258],[w167,w205,w234,w276,w278],[w58,w167,w205,w234,w258],[w16,w167,w187,w205,w234],[w41,w115,w187,w234,w258],[w41,w63,w167,w234,w258],[w41,w162,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_26 : LevelN true n23_T 4 n23_d4_26 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 512 7 [0x5afe76ff95bfe8cf,0xec7df56eb74c2e0,0x7da53f6fbfda51f5,0xfc1adc06f]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_27 : List (List Nat) := [[w41,w167,w223,w276,w278],[w6,w41,w167,w234,w258],[w41,w167,w234,w258,w264],[w41,w119,w234,w258,w278],[w41,w167,w192,w234,w258],[w41,w54,w167,w223,w278],[w41,w58,w183,w234,w258],[w41,w58,w115,w234,w258],[w41,w115,w167,w234,w258],[w41,w115,w234,w258],[w41,w167,w234,w258,w266],[w41,w58,w167,w223,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_27 : LevelN true n23_T 4 n23_d4_27 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x7d8b87e9f97e128,0x341fc2e9fb2e5f9,0xd03406d6b7f1fb,0x7fdfe7ddd07f434,0x745290b4bd80600,0x7e600]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_28 : List (List Nat) := [[w167,w187,w248,w258,w278],[w41,w167,w223,w258,w285],[w16,w41,w167,w187,w223],[w36,w167,w187,w234,w258],[w41,w167,w194,w234,w258],[w41,w167,w208,w234,w258],[w35,w38,w167,w234,w258],[w35,w41,w167,w223,w278],[w16,w41,w167,w234,w263],[w41,w167,w234,w258,w261],[w4,w41,w167,w234,w258],[w5,w167,w205,w234,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_28 : LevelN true n23_T 4 n23_d4_28 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x3760480e021856d,0x5b86f809f981a05,0x340c1815c05bcdc,0x682d8208381a07,0x820797ee0a825d0,0x20e0c2442d82e0a,0x2460d83a0d20dfa]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_29 : List (List Nat) := [[w5,w41,w167,w223,w278],[w38,w167,w205,w234,w258],[w41,w46,w167,w234,w258],[w16,w41,w167,w205,w234],[w38,w41,w115,w234,w258],[w41,w167,w234,w258,w262],[w38,w41,w167,w223,w258],[w41,w167,w248,w258,w278],[w1,w41,w167,w223,w258],[w3,w41,w167,w223,w258],[w41,w167,w223,w258,w287],[w31,w41,w167,w223,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_29 : LevelN true n23_T 4 n23_d4_29 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x2460d7dc91839f8,0x84a118420f83483,0x84e000b60924483,0x850795b60a2460e,0x8661885e1685603,0x4c531]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_30 : List (List Nat) := [[w41,w167,w223,w257,w278],[w41,w167,w223,w258,w290],[w16,w41,w167,w223,w258],[w16,w41,w167,w223,w278],[w16,w41,w167,w223],[w36,w41,w167,w234,w258],[w41,w158,w167,w234,w258],[w16,w41,w167,w224,w258],[w167,w179,w187,w223,w278],[w16,w64,w167,w187,w223],[w66,w167,w187,w234,w258],[w64,w158,w187,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_30 : LevelN true n23_T 4 n23_d4_30 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x839324c53186931,0x5b9328761c7721b,0x5bc2d81e108502b,0x870495da1b82e1e,0x880dd87cdd08c3e,0x2208857687c2b]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_31 : List (List Nat) := [[w45,w58,w167,w234,w258],[w111,w167,w187,w234,w258],[w115,w167,w184,w234,w258],[w3,w162,w187,w234,w258],[w162,w167,w187,w223,w278],[w3,w167,w187,w223,w276],[w167,w187,w223,w276,w285],[w167,w187,w223,w276,w287],[w6,w167,w187,w223],[w163,w167,w187,w234,w258],[w163,w187,w234,w258],[w9,w167,w187,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_31 : LevelN true n23_T 4 n23_d4_31 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x88e22341c188891,0x342247e0dd890cf,0x374dd504f950624,0x3754534626894dd,0x5c54450df97b946,0x8a171895c389dfa,0x340d051e2b8aa29,0xd0342263422c]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_32 : List (List Nat) := [[w58,w119,w167,w234,w258],[w119,w167,w187,w223,w278],[w54,w167,w187,w192,w223],[w37,w167,w187,w234,w258],[w167,w187,w192,w223],[w54,w167,w187,w234,w266],[w54,w58,w167,w187,w223],[w54,w115,w167,w234,w258],[w54,w58,w167,w223],[w54,w167,w187,w223,w290],[w16,w54,w167,w187,w223],[w54,w167,w187,w223,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_32 : LevelN true n23_T 4 n23_d4_32 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x8b9fb3762e8b419,0x7f1ef8bdc55c8d0,0x1bca7505458bcdd,0x8ca318c1d006541,0x8ce313422e744d0,0x8c94c342328d0d0]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_33 : List (List Nat) := [[w3,w54,w167,w187,w223],[w54,w167,w187,w223,w285],[w54,w167,w187,w223,w287],[w31,w54,w167,w187,w223],[w93,w115,w167,w187,w258],[w115,w167,w187,w223,w258],[w160,w167,w187,w234,w258],[w167,w187,w223,w258,w265],[w146,w187,w251,w258,w278],[w16,w146,w167,w187,w223],[w167,w187,w251,w258,w287],[w31,w167,w187,w251,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_33 : LevelN true n23_T 4 n23_d4_33 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x8de3453d458da35,0x8e1ff06ce0340e1,0xb63174834800d0,0x8e63a8e54155e33,0x3863c3f4a78ed7d,0xa67597e]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_34 : List (List Nat) := [[w16,w167,w187,w223,w251],[w16,w27,w167,w187,w223],[w69,w167,w187,w258,w287],[w31,w69,w167,w187,w258],[w16,w69,w167,w187,w223],[w148,w167,w187,w223,w258],[w158,w167,w187,w223,w258],[w167,w187,w194,w223,w258],[w16,w167,w171,w187,w223],[w16,w158,w167,w187,w223],[w158,w167,w187,w223],[w16,w167,w187,w194,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_34 : LevelN true n23_T 4 n23_d4_34 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x342395fca030a3d,0x1a5808fca230a3e,0x384e177c6f9006b,0x3403d614e12823c,0x384c1340d0304d0,0x624dd90a4162097,0x288a081643308dd,0x8f6208718b7c98a,0x3763f]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_35 : List (List Nat) := [[w167,w187,w194,w223],[w16,w167,w185,w187,w223],[w16,w167,w187,w223,w236],[w16,w120,w167,w234,w258],[w16,w44,w167,w234,w258],[w158,w167,w187,w224,w258],[w16,w75,w167,w187,w258],[w167,w187,w217,w234,w258],[w75,w158,w167,w187,w258],[w167,w187,w194,w224,w258],[w118,w167,w187,w234,w258],[w85,w200,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_35 : LevelN true n23_T 4 n23_d4_35 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x3454181644819f3,0x375453855a34245,0x29a420124151155,0x90dc833c9725d8e,0x91207514c164497]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_36 : List (List Nat) := [[w16,w146,w200,w234,w251],[w153,w167,w200,w223,w234],[w167,w196,w234,w258,w287],[w31,w167,w196,w234,w258],[w16,w167,w196,w223,w234],[w148,w200,w234,w251,w258],[w158,w200,w223,w234,w251],[w27,w139,w234,w258,w278],[w27,w148,w200,w234,w258],[w27,w158,w200,w223,w234],[w27,w158,w200,w234,w258],[w139,w167,w234,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_36 : LevelN true n23_T 4 n23_d4_36 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x8f63c342468ea39,0x8fc8c23246]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_37 : List (List Nat) := [[w31,w139,w167,w234,w258],[w16,w139,w167,w223,w234],[w78,w167,w200,w223,w234],[w34,w148,w167,w234,w258],[w16,w131,w167,w223,w234],[w16,w150,w167,w200,w223],[w16,w75,w167,w200,w223],[w75,w158,w167,w200,w223],[w129,w158,w200,w223,w234],[w34,w158,w167,w223,w234],[w67,w158,w200,w223,w234],[w158,w167,w187,w200,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_37 : LevelN true n23_T 4 n23_d4_37 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x2964190647901df,0x9299c926486cda5,0x6ce4d9324b671b2,0x93248]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4_38 : List (List Nat) := [[w16,w167,w189,w223,w234],[w15,w129,w158,w200,w234],[w15,w34,w158,w167,w234],[w15,w67,w158,w200,w234],[w16,w92,w167,w234,w258],[w26,w158,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_38 : LevelN true n23_T 4 n23_d4_38 :=
  levelStep_fast (nl := 234) (nx := n23_x3) (hintWords 1024 6 [0x564e05555]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4 : List (List Nat) := (((((n23_d4_0 ++ n23_d4_1) ++ (n23_d4_2 ++ n23_d4_3)) ++ ((n23_d4_4 ++ n23_d4_5) ++ (n23_d4_6 ++ (n23_d4_7 ++ n23_d4_8)))) ++ (((n23_d4_9 ++ n23_d4_10) ++ (n23_d4_11 ++ (n23_d4_12 ++ n23_d4_13))) ++ ((n23_d4_14 ++ n23_d4_15) ++ (n23_d4_16 ++ (n23_d4_17 ++ n23_d4_18))))) ++ ((((n23_d4_19 ++ n23_d4_20) ++ (n23_d4_21 ++ (n23_d4_22 ++ n23_d4_23))) ++ ((n23_d4_24 ++ n23_d4_25) ++ (n23_d4_26 ++ (n23_d4_27 ++ n23_d4_28)))) ++ (((n23_d4_29 ++ n23_d4_30) ++ (n23_d4_31 ++ (n23_d4_32 ++ n23_d4_33))) ++ ((n23_d4_34 ++ n23_d4_35) ++ (n23_d4_36 ++ (n23_d4_37 ++ n23_d4_38))))))
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n23_l4_0 n23_l4_1) (LevelN_append n23_l4_2 n23_l4_3)) (LevelN_append (LevelN_append n23_l4_4 n23_l4_5) (LevelN_append n23_l4_6 (LevelN_append n23_l4_7 n23_l4_8)))) (LevelN_append (LevelN_append (LevelN_append n23_l4_9 n23_l4_10) (LevelN_append n23_l4_11 (LevelN_append n23_l4_12 n23_l4_13))) (LevelN_append (LevelN_append n23_l4_14 n23_l4_15) (LevelN_append n23_l4_16 (LevelN_append n23_l4_17 n23_l4_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n23_l4_19 n23_l4_20) (LevelN_append n23_l4_21 (LevelN_append n23_l4_22 n23_l4_23))) (LevelN_append (LevelN_append n23_l4_24 n23_l4_25) (LevelN_append n23_l4_26 (LevelN_append n23_l4_27 n23_l4_28)))) (LevelN_append (LevelN_append (LevelN_append n23_l4_29 n23_l4_30) (LevelN_append n23_l4_31 (LevelN_append n23_l4_32 n23_l4_33))) (LevelN_append (LevelN_append n23_l4_34 n23_l4_35) (LevelN_append n23_l4_36 (LevelN_append n23_l4_37 n23_l4_38))))))
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 462 = n23_d4.length := by decide +kernel
def n23_d5_0 : List (List Nat) := [[w104,w129,w167,w234,w258,w278],[w108,w129,w167,w234,w258],[w94,w112,w167,w258,w278],[w112,w167,w234,w258,w270,w278],[w100,w112,w167,w234,w258,w278],[w112,w129,w164,w167,w234,w258],[w112,w129,w167,w223,w258,w278],[w16,w112,w129,w167,w234,w258],[w41,w112,w167,w234,w258,w278],[w41,w112,w234,w258,w278],[w112,w167,w234,w258,w269,w278],[w104,w112,w167,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x6c34190c8602e16,0x503a1c0e0703015,0x7c3c05040742a15,0x59c281410852cd65,0x4eca13b5daad368,0x984a1a12056d819,0x596da150a8a04f67,0xac55700c5bedc23,0xb033710287add6a,0x1ee973118bae42d,0xb02976ba8c05e05,0x52f378175dc2814,0xcacb7b0c8cad77a,0xbf5f6f819]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_1 : List (List Nat) := [[w108,w112,w167,w234,w258],[w112,w156,w167,w234,w258,w278],[w13,w112,w167,w234,w258,w278],[w112,w164,w167,w234,w258],[w112,w167,w223,w258,w278],[w16,w112,w167,w234,w258],[w90,w129,w167,w234,w258,w278],[w129,w141,w167,w234,w258,w278],[w94,w127,w167,w234,w258,w278],[w94,w167,w234,w258,w270,w278],[w10,w94,w167,w234,w258,w278],[w94,w100,w167,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_1 : LevelN true n23_T 5 n23_d5_1 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x52f77f0cdc46619,0xd03b7d0a0742972,0x60f0419c084c3b80,0x61c6a19c36142784,0x646d6712dcee219,0x8c4d86c4e204c37,0x5eacb6b13ddc4d8a,0x634478c11e03177e,0xc8278ec561f0823,0x6572993c9647218f,0x66b3398cbe1af796,0x5a855791f8673639,0xaf2b93158f45640,0x10aca180b800822b,0x6733a430c05f3966,0x34043cf9133c42]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_2 : List (List Nat) := [[w94,w129,w149,w167,w258,w278],[w94,w129,w164,w167,w234,w258],[w16,w94,w129,w167,w234,w258],[w90,w94,w167,w234,w258,w278],[w94,w167,w234,w258,w267,w278],[w7,w94,w167,w234,w258,w278],[w94,w141,w167,w234,w258,w278],[w94,w149,w167,w258,w278],[w94,w156,w167,w234,w258,w278],[w13,w94,w167,w234,w258,w278],[w94,w164,w167,w234,w258],[w16,w94,w167,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_2 : LevelN true n23_T 5 n23_d5_2 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x20416ad0d9c8a00,0x59b479eb2e88879f,0x7c261f0469087a3,0x10f4da5231184213,0x46a0b21ea751a7,0x6a754482191ece01,0x6bb5bacd5ea44c46,0x698976a020109443,0xac562b]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_3 : List (List Nat) := [[w96,w129,w167,w234,w258,w278],[w101,w129,w167,w234,w258],[w127,w129,w164,w167,w234,w258],[w16,w127,w129,w167,w234,w258],[w129,w156,w167,w234,w270,w278],[w129,w167,w230,w234,w258,w278],[w129,w167,w230,w258,w278],[w129,w167,w229,w234,w258,w278],[w124,w129,w167,w234,w258,w278],[w100,w129,w134,w167,w234,w258],[w129,w134,w167,w234,w258],[w100,w129,w156,w167,w234,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_3 : LevelN true n23_T 5 n23_d5_3 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x1380803249342808,0x144a04d27e74284e,0x5ac0bb1d8054a7af,0xa050180b81c839e,0x6c769b30a857656b,0x542a15db6d42a15,0x164b057cf8142808,0x8301800e82d859,0x1b7000100602]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_4 : List (List Nat) := [[w13,w100,w129,w167,w234,w278],[w100,w129,w164,w167,w234,w258],[w16,w100,w129,w167,w234,w258],[w129,w146,w167,w234,w258,w278],[w86,w129,w167,w234,w258,w278],[w129,w149,w167,w223,w258,w278],[w16,w129,w149,w167,w234,w258],[w76,w129,w167,w234,w258,w278],[w81,w129,w156,w167,w234,w258],[w81,w129,w167,w234,w258],[w129,w156,w167,w223,w234,w278],[w15,w129,w156,w167,w234,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_4 : LevelN true n23_T 5 n23_d5_4 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x602e5cdc130025a,0x16c505e0c05c2c0a,0x60773a60212f75b9,0x124925f2f934be60,0x6ef4f82271380803,0x6f42bbcdd9870815]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_5 : List (List Nat) := [[w16,w129,w156,w167,w234,w258],[w129,w167,w228,w234,w258,w278],[w12,w129,w167,w234,w258],[w13,w129,w167,w223,w234,w278],[w72,w129,w164,w167,w234,w258],[w129,w167,w234,w258,w274],[w129,w164,w167,w223,w234,w258],[w129,w167,w234,w241,w258,w278],[w129,w223,w234,w251,w258,w278],[w27,w129,w167,w234,w258,w278],[w27,w129,w223,w234,w258,w278],[w27,w129,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_5 : LevelN true n23_T 5 n23_d5_5 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x6030172e614be62,0x6189a4d320609249,0xd4b787df0577da9,0x54b5aac4990c988,0x1342a152913cce67,0x700b7be0c6ff1418,0x704b98c14000836d,0x10789c00b86387c2,0x7200000e3f1b8b8d,0x1cbe50d46bc9]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_6 : List (List Nat) := [[w31,w129,w167,w223,w234,w258],[w31,w129,w167,w234,w258],[w16,w129,w167,w223,w234,w258],[w16,w129,w167,w223,w234],[w129,w133,w167,w234,w258,w278],[w129,w159,w167,w234,w258,w278],[w15,w16,w129,w167,w234],[w16,w129,w135,w167,w234,w258],[w16,w128,w129,w167,w234,w258],[w16,w129,w171,w234,w258],[w16,w129,w158,w167,w234,w258],[w16,w129,w158,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_6 : LevelN true n23_T 5 n23_d5_6 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x73031c6e1640d469,0x734562b359ac0803,0x6f82a2be59b3266d,0xa4786de8f439fce,0xaf2a2bb71bcde39,0x1c02a2bdcf1f862b,0x542a6f0a85c2fd2,0x1cce6151cf53a615,0x1d492043a754562b,0x1b0ec6231124d849,0x1b0d8180af3b5797,0x60d87424863aa18,0x10085f2ff5c31d6,0xaf3f5998]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_7 : List (List Nat) := [[w129,w158,w167,w234,w258],[w129,w158,w234,w258],[w16,w129,w167,w224,w234,w258],[w41,w112,w149,w234,w258,w278],[w94,w112,w149,w167,w258,w278],[w108,w112,w149,w167,w234,w258],[w112,w146,w167,w234,w258,w278],[w112,w167,w234,w258,w272,w278],[w11,w112,w167,w234,w258,w278],[w86,w112,w167,w234,w258,w278],[w112,w149,w164,w167,w234,w258],[w112,w149,w167,w223,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_7 : LevelN true n23_T 5 n23_d5_7 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x1dc9a18d6e649249,0x1b0be6cec1b37452,0x609249e9f40d815,0x6bb43daece6ae049,0x777b9dbdc0542baf,0x7479a6c2f97cbfde,0x1bf37d7eff502a15,0x8fc5e1f00142a17,0x78839e4f1f803e05,0x1f3ca19c09ec69e4,0x6464233ee146423,0x1e446463f807cfe6,0x1e811f9c4623]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_8 : List (List Nat) := [[w16,w112,w149,w167,w234,w258],[w76,w149,w167,w200,w258,w278],[w88,w149,w167,w200,w234,w258],[w146,w167,w200,w234,w272,w278],[w86,w146,w167,w200,w234,w278],[w27,w146,w200,w234,w258,w278],[w76,w146,w167,w200,w258,w278],[w88,w146,w167,w200,w234,w258],[w146,w164,w167,w200,w234,w258],[w16,w146,w167,w200,w234,w258],[w149,w167,w198,w234,w258,w278],[w149,w167,w200,w223,w272,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_8 : LevelN true n23_T 5 n23_d5_8 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x3d03dd30f809e9,0xf5fabcb81,0x7b0000545a250e87]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_9 : List (List Nat) := [[w149,w167,w200,w228,w258,w278],[w11,w86,w167,w200,w234,w278],[w123,w149,w167,w234,w258,w278],[w149,w152,w167,w200,w234,w258],[w86,w149,w167,w200,w223,w278],[w86,w123,w167,w234,w258,w278],[w123,w167,w234,w258,w278],[w86,w152,w167,w200,w234,w258],[w86,w156,w167,w200,w234,w278],[w13,w86,w167,w200,w234,w278],[w86,w164,w167,w200,w234,w258],[w16,w86,w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_9 : LevelN true n23_T 5 n23_d5_9 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 512 7 [0x7988c0002fac0185,0x7bc01e7f77b91bed,0x7cbe29047a382df0,0x24801f0faa1fe9f3,0x3e804437c40293]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_10 : List (List Nat) := [[w81,w149,w167,w200,w234,w258],[w149,w156,w167,w200,w223,w278],[w12,w149,w167,w200,w234,w258],[w13,w149,w167,w200,w223,w278],[w72,w149,w164,w167,w200,w258],[w149,w167,w200,w234,w258,w274],[w149,w164,w167,w200,w223,w258],[w149,w200,w223,w251,w258,w278],[w27,w149,w200,w223,w258,w278],[w31,w149,w167,w200,w223,w258],[w16,w149,w167,w200,w223,w258],[w16,w149,w167,w200,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_10 : LevelN true n23_T 5 n23_d5_10 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x16d847d84e60896,0x13586259f77d878,0x45b16d877e1f8,0x7e49d6286462588,0x7f1fb7e98c16df8,0x2319028dfd634a1,0x2309d64ca47f9fb,0x7fdf8294a51b08c,0x298a72920280600,0x81604656037a0a8,0x7f5fc819b92308c]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_11 : List (List Nat) := [[w16,w154,w167,w200,w234,w258],[w16,w147,w167,w200,w234,w258],[w16,w149,w171,w200,w234,w258],[w16,w149,w158,w200,w234,w258],[w149,w158,w167,w200,w234,w258],[w149,w158,w200,w234,w258],[w16,w149,w167,w200,w224,w258],[w138,w167,w234,w258,w271,w278],[w99,w138,w167,w234,w258,w278],[w16,w138,w167,w234,w258],[w77,w167,w173,w200,w234,w258],[w167,w173,w187,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_11 : LevelN true n23_T 5 n23_d5_11 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x221ff65c9601207,0x66600660a982097,0x8046c25e096e849,0x82d9a829e922097,0x25c8c230aa1b20c,0x809fe25c9725e0d,0x28c9d66e0825c97,0x1b06c83cab0220e,0x104a2ae111b210,0x21c2b0ac4012c04,0x8c2308cac10a12,0x8c100382308c23,0x85a158521284c90,0x217]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_12 : List (List Nat) := [[w16,w167,w173,w200,w234,w258],[w41,w70,w187,w258,w278],[w70,w167,w184,w187,w258,w278],[w70,w167,w187,w258,w276,w278],[w14,w70,w167,w187,w258,w278],[w54,w70,w167,w187,w258,w278],[w58,w70,w167,w187,w258],[w16,w70,w167,w187,w258],[w16,w79,w167,w200,w234,w258],[w79,w167,w200,w234,w258],[w16,w70,w158,w200,w234,w258],[w70,w158,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_12 : LevelN true n23_T 5 n23_d5_12 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x2d02304e1885cb0,0x8c2308c2c86a19,0x8821f87a1d8721b,0x2d62108c0d2dcb6,0x86e240200e88e22,0x8982324085894b5,0x40008700f89cb5,0x2ec348a4108a0b5,0x8962a2f0b50d034,0x4812048bb300bf,0xd0340d2150d034,0x8b03b8ae2988e1e,0xee2d0ec3b0ec3b,0x2984a2d6258be2e,0xf40401004100c3,0x8803d0f43d85c3d,0x1b08721c491362b,0x8b0978c0971b06c,0x8408825c9725c97,0x1b06c1b23130a2d,0x1b08c3106c84632,0x25c9725e2e25e33,0x97]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_13 : List (List Nat) := [[w27,w156,w200,w234,w258,w278],[w81,w146,w167,w200,w234,w258],[w76,w81,w167,w200,w234,w258],[w76,w156,w167,w187,w258,w278],[w76,w156,w167,w200,w223,w278],[w76,w164,w167,w200,w234,w258],[w76,w167,w187,w258,w278],[w76,w167,w200,w223,w258,w278],[w16,w76,w167,w200,w234,w258],[w81,w156,w167,w187,w234,w258],[w81,w156,w167,w200,w223,w234],[w81,w167,w187,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_13 : LevelN true n23_T 5 n23_d5_13 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x31e358d0ca31800,0x1a378d6348d823,0x604ad2400000008,0x8f23b8ea398de38,0x8fa3d1c23e0023d,0x338ce8fe3433860,0x33e401244d8fe35,0xf4ce9058201003,0x33a42340ce1384e,0xce]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_14 : List (List Nat) := [[w81,w167,w200,w223,w234],[w156,w167,w200,w234,w274],[w156,w164,w167,w187,w234,w258],[w156,w164,w167,w200,w223,w234],[w167,w187,w216,w234,w258,w278],[w35,w167,w187,w234,w258,w278],[w41,w156,w167,w234,w258,w278],[w58,w156,w167,w187,w234,w258],[w156,w167,w187,w223,w258,w278],[w156,w167,w187,w223,w278],[w16,w156,w167,w187,w234,w258],[w16,w156,w167,w200,w223,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_14 : LevelN true n23_T 5 n23_d5_14 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x338a5298a734cd2,0x33a44339f690dbb,0x230ca230ce33a42,0x9146719c8c1b0d9,0x13c8c2308c23246,0x34a479163726c4d,0xc791c5b920db,0x3700031e4933cdc,0x8e0790264b928cf,0x33e4d930239042d,0x93e3b2fe4a0524e,0x34023340e124061,0x92e4938cd094650,0x374231e0611e08a,0x93184908dd8fe52,0x9564708e5494c23,0x298e69625793e56,0x1b23e298db9463d,0x251]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_15 : List (List Nat) := [[w156,w200,w223,w234,w251,w278],[w27,w156,w200,w223,w234,w278],[w31,w156,w167,w200,w223,w234],[w156,w167,w168,w200,w234,w278],[w156,w167,w170,w200,w234,w258],[w167,w186,w234,w258,w278],[w57,w167,w187,w234,w258,w278],[w57,w167,w234,w258,w278],[w167,w187,w232,w258,w278],[w167,w187,w234,w258,w273],[w49,w167,w199,w234,w258,w278],[w49,w167,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_15 : LevelN true n23_T 5 n23_d5_15 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x964a629a5496653,0x3c807014043ba58,0x50b70502308c23,0xd0340f234014,0x3425a3ccdc33cf3,0xf3000f301407,0x8c2308cf496cd0,0x8c23340d03d0d0,0x8c2308c2324041,0x3425c0a00000028,0x8c23340d00400d,0x3dcf70080108cf6,0x134643d8d033e5d,0x118280500000014,0xf93e446]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_16 : List (List Nat) := [[w167,w186,w232,w234,w258,w278],[w167,w186,w232,w258,w278],[w167,w187,w228,w258,w278],[w12,w167,w187,w234,w258],[w12,w167,w200,w223,w234],[w167,w187,w191,w234,w258,w278],[w13,w41,w167,w234,w258,w278],[w13,w167,w187,w223,w278],[w121,w167,w234,w258,w278],[w91,w132,w167,w234,w258,w278],[w91,w167,w234,w258,w278],[w132,w167,w223,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_16 : LevelN true n23_T 5 n23_d5_16 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x8c2308c2311800,0xa02808c2308c23,0x340d03c8d03425e,0x980d00200697d85,0x400d3426100000,0x124cf340d034262,0x190cf33cc233e63,0x1344d0f4c299186,0x294c230a65340c2,0x6f8c2294fd294d3,0x994c299cc27e266,0x3fcd03f88c308c2,0x97c799a0dc33c00,0x9a42308c0b0b664,0x284d034268408d0,0x61cdd34265374d0,0x9ae6a3402308e69,0x5007014d09b0d0,0x8c234181405090,0x526f9b9069b423,0x4184623c1400000,0x16e6d9c67011846,0x9cc1541e72]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_17 : List (List Nat) := [[w16,w132,w167,w234,w258],[w121,w151,w167,w234,w258,w278],[w151,w167,w200,w223,w258,w278],[w16,w151,w167,w200,w234,w258],[w167,w169,w187,w234,w258],[w167,w187,w207,w234,w258,w278],[w167,w207,w234,w258,w278],[w58,w80,w167,w187,w234,w258],[w80,w167,w187,w223,w258,w278],[w16,w80,w167,w187,w234,w258],[w27,w80,w200,w234,w258,w278],[w16,w80,w167,w200,w223,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_17 : LevelN true n23_T 5 n23_d5_17 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x1004421071b06c,0x11800056739c66f,0x9be7416c009b423,0x8c02006741c004,0x42ccf9d42342c23,0x340591640400ccf,0x370ac002779d90b,0x8c2343407014cf,0x10d0000043823,0x9f27b4367a9e678,0xd0149de7e33e7d,0x408ac2426d9e8bf,0x9f0de9fc23340e1,0x34e729fca60f66f,0x9fe74299119cc6f]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_18 : List (List Nat) := [[w72,w164,w167,w187,w258],[w167,w187,w234,w258,w274],[w164,w167,w187,w219,w234,w258],[w167,w187,w219,w234,w258],[w38,w167,w187,w234,w258],[w65,w164,w167,w187,w234,w258],[w112,w164,w167,w187,w234,w258],[w41,w164,w167,w187,w234,w258],[w41,w164,w167,w234,w258],[w164,w167,w184,w187,w234,w258],[w54,w164,w167,w187,w234,w258],[w164,w167,w187,w223,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_18 : LevelN true n23_T 5 n23_d5_18 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x4010d91444c9b,0x33e802d4b5340d0,0xa0989a058833cd0,0x1484f342450e8fd,0x34283340d019064,0x134fd340fd34284,0x513a011333ccf,0xc51745824a1a85,0x44d1344d1333c1a,0x6ccf45e87340d0,0x33cd00691844ccf,0x681a0d11806971,0x26513460d0340d0,0x5cd71a143606824,0x6a86005144581a,0x11d734581a08d73,0xb401004251fc01,0x46a64a0a8146919,0xa251aa211a08d1a,0x4cfa291b340cf,0xa1d1d3868b3411c,0x340d0a368c340d0,0x62a65340dd340dd,0x4d091c2308e88,0x11c26e8b34001]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_19 : List (List Nat) := [[w167,w200,w223,w234,w250,w258],[w167,w200,w234,w250,w258],[w27,w164,w167,w200,w234,w258],[w104,w167,w187,w234,w258,w278],[w108,w167,w187,w234,w258],[w112,w167,w234,w258,w276,w278],[w54,w112,w167,w234,w258,w278],[w58,w112,w167,w234,w258],[w112,w167,w187,w223,w258,w278],[w16,w112,w167,w187,w234,w258],[w58,w167,w187,w220,w234,w258],[w167,w187,w213,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_19 : LevelN true n23_T 5 n23_d5_19 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x7e68e6fcd22268c,0xa3c8c9208721cfd,0xa46903f4fda34fd,0x134a5190fd3f48c,0x409023dc021c89,0x6c1aa4e9233cdc,0x33cd00641204419,0x701c0d01d5c81c,0x1694074d034014,0xa58190ca9506432,0x657105120a5cd0,0x2ec1448414a5698,0x48a990d122a4814,0x340e1a4cd024028,0xa6a97a500508d77,0xa7a9d33e9ca6e99,0x6a9fa6d7910295,0x31c12301210d125,0xa80cf3700f]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_20 : List (List Nat) := [[w167,w187,w218,w234,w258],[w167,w187,w220,w223,w258,w278],[w16,w167,w187,w220,w234,w258],[w167,w187,w205,w234,w258,w278],[w38,w41,w167,w187,w234,w258],[w41,w167,w184,w234,w258,w278],[w41,w167,w234,w258,w276,w278],[w14,w41,w167,w234,w258,w278],[w41,w54,w167,w234,w258,w278],[w41,w58,w167,w187,w234,w258],[w41,w58,w167,w234,w258],[w41,w167,w187,w223,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_20 : LevelN true n23_T 5 n23_d5_20 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x8d260080108c23,0x33d274992606913,0x182749cd033cd0,0xa84e1340d0a8000,0x10c30a83da88cf,0x2b00da92a343aa1,0xa1aa645aa533cdc,0x3400d8657506918,0x86d0ea8c0ea9c2d,0xaa82d4a807aa6a8,0x3ce1c03eab0b52b,0xab42d4aaac34010,0xa98123011606aae,0x458dc06a1e0512c,0x4852e0492d050dc,0xabc1aa924a04812,0x4beaaaceb2ac6b0,0xad52fad12f0d12f,0x5dce1340d092c0d,0xadeb4adaaeaa407]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_21 : List (List Nat) := [[w16,w41,w167,w187,w234,w258],[w35,w41,w167,w234,w258,w278],[w41,w167,w234,w258,w263,w278],[w5,w41,w167,w234,w258,w278],[w41,w167,w205,w234,w258,w278],[w38,w41,w167,w234,w258],[w41,w167,w223,w258,w278],[w16,w41,w167,w234,w258],[w167,w179,w187,w234,w258,w278],[w167,w182,w187,w234,w258],[w64,w167,w187,w223,w258,w278],[w16,w64,w167,w187,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_21 : LevelN true n23_T 5 n23_d5_21 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x10c3aaab9ae0cf,0xab2b788179a94d0,0xaec8eae82d01c79,0xafabd1e52b4c2bc,0xb6bf01c79aa02d,0xb0ac0442c1b0098,0xb6c4b0c2d1e52b,0x6918acab1b1516,0x4601a5c575afec6,0x462c2aec1a0681a,0x5dd18b1d180d118,0xb1ec1af027b205e,0xa22699302308ec9,0xb36ccb2d2a1e6ca,0xb4abfb46d0b3ece,0x4d02db5131b4e64,0x102a0f80412d79,0xf43e0fac4af404,0xf83eb46cf0f83e,0x6d533cdc04084,0x44b24d42308c02,0x340b22c8cf34012,0xb54d0210b617935,0x33ed7b5823340e1,0xb584b12ed8]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_22 : List (List Nat) := [[w45,w167,w187,w234,w258,w278],[w63,w167,w187,w234,w258],[w58,w167,w184,w234,w258],[w16,w167,w184,w187,w234,w258],[w162,w167,w187,w234,w258,w278],[w167,w187,w223,w276,w278],[w6,w167,w187,w234,w258],[w161,w167,w187,w234,w258,w278],[w167,w187,w234,w258,w264],[w119,w167,w187,w234,w258,w278],[w54,w167,w187,w192,w234,w258],[w167,w187,w192,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_22 : LevelN true n23_T 5 n23_d5_22 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x50dc33cb601807,0x4811b68cfb6621,0x88939a9c1401003,0xb6cd04e46b1ac6b,0xb6414340d00513a,0x2bc144f01488d3b,0x1bc703413d4ed29,0xaa0cf3700831c05,0x342ddaa694b76dc,0x341404a128b78d0,0x342e034142342df,0x33ee1374d0340dd,0x304cfb8ee233ccf,0xaaa952f4cf2e141,0x340d02e0b889541,0x1d41506e134141,0x89814370cf21406,0xb90cf89d49aac14,0x4811340142e4b9,0x3fc052e0bd524d0,0xb954aab0dc33c08,0xb9cd02e8ba52ee6,0x8a14cba0cfab696,0x33d4c2e8ba2e0c1,0x532e93414c01003,0xba]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_23 : List (List Nat) := [[w54,w58,w167,w187,w234,w258],[w54,w58,w167,w234,w258],[w54,w167,w187,w223,w258,w278],[w54,w167,w187,w223,w278],[w16,w54,w167,w187,w234,w258],[w58,w167,w183,w187,w234,w258],[w58,w115,w167,w187,w234,w258],[w115,w167,w187,w234,w258],[w167,w187,w234,w258,w266],[w58,w167,w187,w223,w258],[w146,w167,w187,w223,w258,w278],[w167,w187,w223,w251,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_23 : LevelN true n23_T 5 n23_d5_23 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x53aea2bc122e0be,0x370be3713dbac14,0x2bc122bee5928d0,0x342ec3412905012,0x53e2953cd0340d0,0x40005394fbb4d0,0x340d034010340e1,0x540d0b9a4bbbeee,0x376e7bc0dd5440d,0x546f1a2eaea5ee9,0xbb4d0baef2340d0,0x5480434138bd2f3,0x3712d54eaf06eef,0x2ecdc3712d064cf,0x49419068cf382b0,0x340d0bd51f45819,0x382b2a9ab1a7c19,0x9fa4e0d0e0380e0,0x382f6bb2db06c1b,0x342f78a946ace98,0x342ea340d02f4bd,0x340be4e8be550d0,0x340cf2e13a34146,0x37529be156556f6,0xad299b84d0374d0,0x49293424f0d034,0x342eb341294a412,0x38494240af2feed,0x8ef9632fabe4d0,0x1e2fcbec2734253,0xbf4e1340e3]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_24 : List (List Nat) := [[w27,w167,w187,w223,w258,w278],[w69,w167,w187,w223,w258,w278],[w31,w167,w187,w223,w258],[w16,w167,w187,w223,w258],[w16,w167,w187,w223],[w16,w167,w171,w187,w234,w258],[w16,w158,w167,w187,w234,w258],[w158,w167,w187,w234,w258],[w16,w167,w187,w194,w234,w258],[w167,w187,w194,w234,w258],[w16,w167,w185,w187,w234,w258],[w16,w167,w187,w224,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_24 : LevelN true n23_T 5 n23_d5_24 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x634e1340e31e041,0x3848a9b40dbfa54,0x34301c02ff08cd0,0x298693855755b02,0xb31901a86a38558,0x1ac6b34258c02fc,0xc0cd0298a6bd0d0,0x3855929d5934304,0x9443d0f6cf64d58,0x1bc040127f340d0,0x3755229aef340d0,0x34707c18ddc1665,0xc2f0ab84d1c2708,0xadea16569b29d59,0xc06febf6fab5ad1,0x65c491bcd01bc6f,0xc143d29b0dc303d,0x6630f29b0e25ccf,0xae310134cfc1a2d,0xa759914877c4497,0xf49725ed8b4d9a,0x12449340d08b897,0x33c9725f07c0c97,0xa7b08010c1c48c1,0x2e22f516b8c4eb9,0x304d0340c1304cf,0xc27045150c550c1,0xc295b33cc151545,0x298c133f12c38cf,0xf43db519b384e1,0x3846f1bce101004,0x152]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_25 : List (List Nat) := [[w146,w200,w234,w251,w258,w278],[w31,w146,w167,w200,w234,w258],[w16,w146,w167,w200,w223,w234],[w167,w196,w223,w234,w258,w278],[w31,w167,w200,w234,w251,w258],[w16,w167,w200,w223,w234,w251],[w27,w69,w200,w234,w258,w278],[w27,w31,w167,w200,w234,w258],[w16,w27,w167,w200,w223,w234],[w25,w27,w167,w200,w234,w258],[w16,w27,w167,w200,w234,w258],[w139,w167,w223,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_25 : LevelN true n23_T 5 n23_d5_25 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x8fb162c315be714,0xc6718c5cd0beb15,0x965fb708e72271a,0xc6ca62306bc62fc,0xbf5fcc55c3280d2,0xc73142a08c1bf19,0x288d271b1d21c89,0xbf9fd71ca82331e,0xc7cc6135c8c7487,0xc831c16e6d72d11,0xc8b21]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_26 : List (List Nat) := [[w31,w69,w167,w200,w234,w258],[w16,w69,w167,w200,w223,w234],[w148,w167,w200,w223,w234,w258],[w148,w167,w200,w234,w258],[w158,w167,w200,w223,w234,w258],[w16,w167,w171,w200,w223,w234],[w16,w158,w167,w200,w223,w234],[w158,w167,w200,w223,w234],[w16,w167,w200,w223,w234,w236],[w15,w158,w167,w200,w234],[w16,w131,w167,w234,w258],[w16,w150,w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_26 : LevelN true n23_T 5 n23_d5_26 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x1bf23c03211ac86,0x39c8739f019d322,0x1dc8922302c771a,0x36c9725f2473052,0x7fb1f1b1cd39cc6,0x34c8c25f032308c,0x29b261bf257fdce,0xc9ca625ca529705,0x280d229706801cf,0x747297432825ca2,0x25e01c7b1bcaf2a,0xc1c97cb09725e02,0x29ca53288c25c97,0x57ce75786fcb70b,0x58d623a08c2308c,0x25f30cbdd4cb9d3,0x41c6c1b09725c97,0xc9731c300401107,0xc9804c3015]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5_27 : List (List Nat) := [[w158,w167,w200,w224,w234,w258],[w16,w75,w167,w200,w234,w258],[w147,w158,w167,w200,w234,w258],[w75,w158,w167,w200,w234,w258],[w16,w26,w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_27 : LevelN true n23_T 5 n23_d5_27 :=
  levelStep_fast (nl := 462) (nx := n23_x4) (hintWords 1024 6 [0x3a30e8233275cdb,0x76f32c9f0f2b88c,0xca311835de2a888,0x44492cc84d]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5 : List (List Nat) := ((((n23_d5_0 ++ (n23_d5_1 ++ n23_d5_2)) ++ ((n23_d5_3 ++ n23_d5_4) ++ (n23_d5_5 ++ n23_d5_6))) ++ ((n23_d5_7 ++ (n23_d5_8 ++ n23_d5_9)) ++ ((n23_d5_10 ++ n23_d5_11) ++ (n23_d5_12 ++ n23_d5_13)))) ++ (((n23_d5_14 ++ (n23_d5_15 ++ n23_d5_16)) ++ ((n23_d5_17 ++ n23_d5_18) ++ (n23_d5_19 ++ n23_d5_20))) ++ ((n23_d5_21 ++ (n23_d5_22 ++ n23_d5_23)) ++ ((n23_d5_24 ++ n23_d5_25) ++ (n23_d5_26 ++ n23_d5_27)))))
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n23_l5_0 (LevelN_append n23_l5_1 n23_l5_2)) (LevelN_append (LevelN_append n23_l5_3 n23_l5_4) (LevelN_append n23_l5_5 n23_l5_6))) (LevelN_append (LevelN_append n23_l5_7 (LevelN_append n23_l5_8 n23_l5_9)) (LevelN_append (LevelN_append n23_l5_10 n23_l5_11) (LevelN_append n23_l5_12 n23_l5_13)))) (LevelN_append (LevelN_append (LevelN_append n23_l5_14 (LevelN_append n23_l5_15 n23_l5_16)) (LevelN_append (LevelN_append n23_l5_17 n23_l5_18) (LevelN_append n23_l5_19 n23_l5_20))) (LevelN_append (LevelN_append n23_l5_21 (LevelN_append n23_l5_22 n23_l5_23)) (LevelN_append (LevelN_append n23_l5_24 n23_l5_25) (LevelN_append n23_l5_26 n23_l5_27)))))
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 329 = n23_d5.length := by decide +kernel
def n23_d6_0 : List (List Nat) := [[w112,w129,w167,w234,w258,w278],[w112,w167,w234,w258,w278],[w94,w129,w167,w234,w258,w278],[w94,w167,w234,w258,w278],[w127,w129,w167,w234,w258,w278],[w129,w167,w234,w258,w270,w278],[w10,w129,w167,w234,w258,w278],[w100,w129,w167,w234,w258,w278],[w129,w149,w167,w234,w258,w278],[w129,w156,w167,w234,w258,w278],[w13,w129,w167,w234,w258,w278],[w129,w164,w167,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_0 : LevelN true n23_T 6 n23_d6_0 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 512 7 [0x202807038500e13,0x5c3219b28502a14,0x140b660c8502e17,0x59c26140984c2613,0x643219b4852d014,0x4ed619b508c2619,0x59c2607b75b6d819,0x6433700a5bc2808,0x4c2605b88643219,0x8ee623b908c2613,0x4c32190c866e819,0x6432130984c2775,0x6432190c8643219,0x1006000182776,0x10ef0150addc0a14,0x4c28080410c2e17,0x5eef5790984c2767,0x4efa432190c877c,0x4c0008bf90c877e,0x6000b67098001008,0x10c864321e0f0581,0x61410130984f0813,0x10c87872191b0c46,0x10c26130984c8643,0x10c86432190c8643,0x2c1614058531043,0x1301814c484c2614,0x62898140b85c2e4c,0x502a14bc8501209,0x630984cc59309814,0x502a14bd5a0140a,0x280015c68541815,0x63c2b8e2a0541800,0x5016130a84c2a13,0x50a8170b9502a54,0x4c2614048242809,0x1582e172b0282990,0x502814bd850160b,0x282a152b1582a15,0x4c2777000301400,0x5c2e51288242991,0x5a4180cc99472417,0x144a2150a054297c,0x172e5128e5b2b94,0xa00038000a05,0x610277d098140a05,0x542b980416c0e13,0x4c265d0b85cbb99,0x174279a2e96cb613,0x24120005800139b,0x6601615ca6370b72,0x17cbe0c2de702613,0x16f3c5fce85c2e17,0x17cbe5f2d96c2a5b,0x17a12fe833e5f,0x4c2615048541200,0x5f46630a828b7a2,0x5cc160b3185c2e63,0x16c2a351ae542b86,0x1942ba43296cb65b,0x402010b8040215,0x61efc66335d2d401,0x82e17cb0542b8b,0x6982a18d28984c18,0x16c4c262d8574618,0x544da72d96cb65b,38]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6_1 : List (List Nat) := [[w129,w167,w223,w234,w258,w278],[w15,w129,w167,w234,w258,w278],[w16,w129,w167,w234,w258],[w112,w149,w167,w234,w258,w278],[w146,w149,w167,w200,w234,w258,w278],[w146,w167,w200,w234,w258,w278],[w149,w167,w200,w234,w258,w272,w278],[w11,w149,w167,w200,w234,w258,w278],[w86,w149,w167,w200,w234,w258,w278],[w86,w167,w200,w234,w258,w278],[w149,w156,w167,w200,w234,w258,w278],[w13,w149,w167,w200,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_1 : LevelN true n23_T 6 n23_d6_1 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 512 7 [0x5aeee14d40501a0d,0x6a4b7980984eea13,0x4f345bd66af545b,0x4c1e153469f499f,0x6b42e170b9a0d010,0x1a026150984f5c68,0x536068d79a0d068,0x6c8b65b0a8502bb1,0x5c2e710704c1a15,0x5740130983c1e71,0x1c8261309854e415,0x636818d99c82a72,0x6dcd9b63668c31b5,0x6ec72390c6eb73b8,0x5b008040200c2e17,0x571988bf8ac5776,0x684d82b15e6f2e15,0x5457b0d79b02a6c,0x1e778000281457b3,0x4f7c7ac204f7a79,0x70781bf1184c4613,0x4c267a0c864f5c2,0x1e827c43d70c4613,0x6ff8e82e320501c5,0x1085ce57279084,0x218f9c942f2d0800,0x2210dcc43a1d0e86,0x219088a437350998,0x73cf88ce41f781ce,0x74514841916fa005,0x74c0a7de923101c1,0x724f9c2ea208645b,0x1f02c0c0523babd2,0x75cf9d600000007c,0x22d09c9478401c90,0x22117d843a1d0e8b,0x25117dbed764f999,0x25509dc45a51287c,0x1e3b28c04dc91c80,0x5901de4b77505c6,0x5cd05dfe89e10898,0x1e040f69180b]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6_2 : List (List Nat) := [[w149,w164,w167,w200,w234,w258],[w149,w167,w200,w223,w258,w278],[w16,w149,w167,w200,w234,w258],[w138,w167,w234,w258,w278],[w167,w173,w200,w234,w258,w278],[w167,w176,w200,w234,w258],[w70,w167,w187,w258,w278],[w16,w70,w167,w200,w234,w258],[w146,w156,w167,w200,w234,w258,w278],[w76,w156,w167,w200,w234,w258,w278],[w76,w167,w200,w234,w258,w278],[w81,w156,w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_2 : LevelN true n23_T 6 n23_d6_2 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 1024 6 [0x949b2688721c99,0x4470057411dc3,0x231cd0d85b11c01,0x7849b0dc8276c8c,0x26c9b2705b77de2,0x26de32709b16c9b,0x17975179c409c78,0x16c8c0a08c16c5e,0x2789e7548c231d0,0x7945b7905b27d9a,0x1e0a378de07785b,0x79ca328de628c32,0x7a8887a4887a0a3,0x299ee7b5ec7addf,0x7142a2983f209ef,0x100412c045d84b,0x2308c738401b04b,0x298a62984b66ddc,0x7a1e72984b2986c,0x4c0800008298a6,0x20080141300008,0x7c4147c01402008,0x4c132acab2acab,0x16c5b16c5b02013,0x2acab2acab16cab,0x2acab04c1304c13,0x2acab2acab2acab,0x2b00b108097c8ab,0x16c5b2285b2b45b,0x2b400000ad2b85b,0x2405b2141003884,0x7cc8721c872b8ae,0x2b5f4228ad220ae,0x2c5f52b88a228ad,0x2c89b008b12c401,0x26cb22c8b22c85b,0x16c5b16cb226c9b,0x26cb22c8b22c85b,0x23088220b12c4b1,0x2c89b2c88822088,0x2c8b22c8b22c8b2,0x1e09b26c9b26cb2,0x80200801878,0x8c2308c0002000,0x2cdf408c2308c23,0x8c232ccb32ccb3,0x7d82308c2308c23,0x2d42308c2308c08,0x7dcb52d4b52d423,0x2d4b52d5fa7e5f8,0x2d4b52d5fb2d4b5,0x1b1fd1b1fc2d4b5,0x1b06c2206c221fe,0x128b18006c7fc6c,0x10041004030ca6,0x12c6c7c8401b004,0x1006c7d46c2306c,0x29840298a62986c,0x238a629840101fc,0x72c8a230c576601,0x72cc816cc780886,0x20205812033248a,0x214cb02006,0x3c0e2408472c85,0x670c921c87324ad,0x214c98188a71885,0x22a082148581c8a,0x23060180c5824c9,0x1388c230cd330c5,0x338ce8084e1384e,0x1b04e6746c1b203,0x82c4e8286c2308c,0x8c]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6_3 : List (List Nat) := [[w81,w167,w200,w234,w258],[w156,w164,w167,w200,w234,w258],[w156,w167,w187,w234,w258,w278],[w156,w167,w200,w223,w234,w258,w278],[w156,w167,w200,w223,w234,w278],[w15,w156,w167,w200,w234,w278],[w16,w156,w167,w200,w234,w258],[w167,w187,w234,w258,w275,w278],[w167,w199,w234,w258,w278],[w167,w200,w232,w234,w258,w278],[w167,w200,w232,w258,w278],[w167,w200,w234,w258,w273]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_3 : LevelN true n23_T 6 n23_d6_3 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 1024 6 [0x124c5314c513488,0x338881384e1384e,0x314033146c220ce,0x1384e6784e31404,0x1b0ce339dd1384e,0x8304e1b08c1b04e,0x1384e1384e1384e,0x230ce8348c1384e,0x13c87314d43388c,0x1408c134d523087,0x26dcd35801004d6,0x360c535c5b8189b,0x16c8c2320e2308c,0x83c5b2305b16cda,0x500b3408c840da,0x1e08a2281484a11,0x8e0722a041e078,0x370dc370de3780c,0x22a135ca0c37a0a,0x83c23340d008c23,0x22a1437c09024df,0x85cdf2288a85a15,0x820782408e18484,0x8548c8045b230e7,0x860e82308a230c5,0x1e0611e08a38c8c,0x34e051e0782285b,0x3a59f834d382cd3,0x229de16e1a8645b,0x3a616228e93a210,0x3a21b3a0c8230e9,0x2305b16e1c250e8,0x3ac781e0ea230e9,0x3b1a0230eb230eb,0x874ed3b08a3ac8c,0x230cc314c5230ed,0x738ef010043bc53,0x684f01b209298a6,0x85c6c2308c1b0ef,0x2842308c8c860ef,0x302308cd008c23,0x500a028f108c23,0x8e1f08c2387823,0x284a1340d03d620,0x284782847888423,0x8cd03c42302c78,0x370dc3c4dc888f1,0xa02800028f1,0x16c5b3c8f216c5b,0x3e05b3e05b16c0a,0x3ca1e050f83e0f8,0x500a02a2488cf2,0x230f83e0f83e00a,0x3e0f83e0f2230f2,0x3e0f83e0f83e0f8,0x1c410142816c8c,0x16c5b284a116c90,0x87a250a09d16c5b,0xa0000a0000a000,0xa0280a028884a1,0x2007d034b716c28,0x2309d21c8727410,0x2749d274a1230a1,0xa05b0a08c2749d,0x2845b16c280a028,0x16c5b0a05b16c5b,0x2749d2745b2745b,0xa0280a2260a09d,0xa0280a0280a028,0x2308c230280a028,0x2749d2749d274a1,0x3dc8c2749d2749d,0x16cf73dcf73dc5b,0x16cf716c5b3d8f6,0x892248012485b,0x3dcf73de223dc5b,0x3dcf73dcf73dcf7,0x230f6230f73dcf7,0x248f6220f6220f6,0x4d2209219092]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6_4 : List (List Nat) := [[w167,w200,w228,w234,w258,w278],[w12,w167,w200,w234,w258],[w13,w167,w187,w234,w258,w278],[w13,w167,w200,w223,w234,w278],[w132,w167,w234,w258,w278],[w151,w167,w200,w234,w258,w278],[w167,w169,w200,w234,w258],[w80,w167,w187,w234,w258,w278],[w80,w167,w200,w223,w234,w258,w278],[w16,w80,w167,w200,w234,w258],[w72,w164,w167,w200,w234,w258],[w167,w200,w234,w258,w274]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_4 : LevelN true n23_T 6 n23_d6_4 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 1024 6 [0x205c018842d9a2,0xb63e88c205d1,0x2da27204b6000b6,0x2dcfb03480230b6,0x21c8721cfa3e810,0x3e88c204883e88c,0x124882208c3e8fa,0x308881344d1344d,0x1346422088220c2,0x77c4d1344d135a3,0x1346c2306c308c2,0x1344d136281346c,0x2304d1344d1344d,0x340c22308c30a29,0x204143422a05009,0x204d01e0781e081,0x8a1003400a08e27,0x5cd00370dc400dc,0x8c23340232062b,0x4040b02d01340d0,0x204818b0d0204d0,0x2848c4088c34101,0x3488c1e0811e08c,0x16d03690d234a29,0x40d04230817805b,0x4148c40d038b081,0xc4110423104,0x8b4140000c16c0c,0x30148be2e41906,0x41d0741d070300c,0x16c5b16d064185b,0x41d0716d070305b,0x4181541a3041d07,0x41d0741d0741d07,0x424058c50741d07,0x22d23e3201cb7,0x2405b23c000008f,0x21d0a1f00f03884,0x16c9423c5b42887,0x23c944285b16c5b,0x4ed8d10a25233,0x16c5916c023b4ed,0x42c5b1645916459,0x1645b16c5b16d0b,0x42c881645916459,0x3b4033b4882210b,0x164598d4593b404,0x164591645916459,0x282342c8c42c8c,0x8c238de3608c23,0x1e023250238b414,0x2423250781e094,0x8cdc370dc398e6,0x8c9408c238d4e6,0x43c233402308c23,0x252398e10f0300c,0x440908c00d8e90f,0x39d028cc78210ac,0x230ed8e63b16c8c,0x1b06c3146c3163c,0x3c0f04486c420ed,0x8c4f01b00401004,0x3bc6c8d0a62986c,0x2306c1b06c3c06c,0x2323c3c0f03c23a,0x21c364508744c9b,0x264884540100515,0x2c4b12308c2308c,0x2208c26c9b26c88,0x26d1526de1455a5,0x191a6191154563d,0x3f4fd7886419064,0x2308c24a0e23067,0x148922484f24867,0x190641923e19067,0x190641906419064,0x23064190641908c,0x3f48c230fd230fd,0x2204d2208c3f48c]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6_5 : List (List Nat) := [[w164,w167,w187,w234,w258],[w164,w167,w200,w223,w234,w258],[w112,w167,w187,w234,w258,w278],[w167,w187,w220,w234,w258,w278],[w41,w167,w187,w234,w258,w278],[w41,w167,w234,w258,w278],[w64,w167,w187,w234,w258,w278],[w167,w184,w187,w234,w258,w278],[w167,w187,w234,w258,w276,w278],[w14,w167,w187,w234,w258,w278],[w54,w167,w187,w234,w258,w278],[w58,w167,w187,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_5 : LevelN true n23_T 6 n23_d6_5 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 1024 6 [0x9023f33c02370dc,0x26c9b26e42904cf,0x8f8d033e3d26c9b,0x8d7490cd08a0cf,0x26c9b26c2391644,0x3402383c2326c9b,0x342460040100423,0x26c9b9209b91cd0,0x23088474e726c9b,0x230882308892a49,0x230a5230a526ca5,0x92c5b7351e69e29,0x4788c8409b78c5b,0x9209b4780147801,0x4709b46c8c4791e,0x1c1426c8c26c9b,0x50080201402023,0x3711f47e4c050d0,0x8e4d47c14370dc,0x4c235b8145b414,0x50050151f90c23,0x651f47e4f0524e,0x9465047c1406419,0x8c1408e5247c13,0x8c0648c2302023,0x8c074902308d23,0x2534900601807,0x601c0601806,0x8c233402395000,0x370dc490dc95524,0x52574912395924,0x18790000608c05,0x848000000701c06,0x9042d96658340d0,0x5b42d370dc0b4dc,0x1e41408c235b814,0xb6447d87908c79,0x9765c96e5a01c07,0x9782d0b42d0b42d,0x9842d1e66097c2d,0x1e40001c055b96d,0x1c0701c79,0x9982d9966498e62,0x1e4790b42d0b42d,0x1e4231e4071e479,0x9142d08e2b08e13,0x99c790b42d0b42d,0xb42d1e4791e479,0xb42d0b42d0b42d,0x1423018239a02d,0x340230140508c05,0x370dc481209a423,0x8c239a92008cdc,0x480230213605023,0x4da6b0512002008,0x8e6d08c149b120,0x4e2467dd3796814,0x500f03c1403c14,0x370dc371384e010,0x500d0366e4e014,0x51384e014050d0,0x9c1384dc0d9bd38,0x8e717e13e96e4e,0x380e4fcd008cd0,0x340103401434014,0x4fa723413e3413f,0xe0000e0013e,0x4fc1403c104f810,0x370dc3713f4fcd0,0x8c23052734fcd0,0x340d0500d05274,0x370dc4e93a03814,0x970149d53a050dc,0x3c0f4e8d07e542,0x513a3401405014,0x8e123413a508d0,0x10038d09d823,0x100401003800,0x370dc4f53d03414,0x9764f9e13d9dcdc,0x40104f6477e94d,0x4f53d3401434014,0x9f27b5367a4f679,0x904cf9f53d0414d,0x370dca027f33e7e,0x33c12048dc04811,0x50d09cccfa04d0,0x2fc1497e5e94e50,0x851fb2fcbf2fcbf,0x481204a38340d0,0x9ea79050d09bc14,0x2fcbf2fcbfa08bf]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6_6 : List (List Nat) := [[w167,w187,w223,w258,w278],[w16,w167,w187,w234,w258],[w146,w167,w200,w223,w234,w258,w278],[w167,w200,w223,w234,w251,w258,w278],[w27,w167,w200,w223,w234,w258,w278],[w27,w167,w200,w234,w258,w278],[w69,w167,w200,w223,w234,w258,w278],[w31,w167,w200,w223,w234,w258],[w31,w167,w200,w234,w258],[w16,w167,w200,w223,w234,w258],[w16,w167,w200,w223,w234],[w159,w167,w200,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_6 : LevelN true n23_T 6 n23_d6_6 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 1024 6 [0x9ae67982565d651,0x8e86a1423a1283,0x8e62c340d085a15,0x384e1384e1920e1,0xd340000340d,0x9f27b342723400d,0xa09555555555555,0x384e1384101e078,0x384e138687384e1,0xa24e1a20e1384e1,0xa328b33e8a8a0cf,0xa3e7333e8ea34cf,0xa40a6298a6298a6,0x95d7694803370dc,0x298a629a6c9a261,0x340d085dfc298a6,0x34270010040123a,0xa2688298a69f4d0,0x240a6298a6298a6,0x72a91230e725208,0xa45a9a4e9221a83,0x3694a12197905b,0x1e027232955705c,0x23041a58e7230e3,0x6ace7230e31e027,0x22685869e5a5dca,0x5c211caa6698,0x2d8070188017000,0x2269a4400b0288e,0x2248721c8921c88,0x2045c171ac171aa,0x2048992e3b80481,0x2129c0369b2245c,0xa5c5b230e722a33,0xa7c8ca7a9d2c286,0x298e7294691a4e7,0x1adad1a86a39d58,0x299e6a7698a5692,0x1ac6b1ac6b2321b,0x2306b1ae872986b,0x230a6298a6298a6,0x2208822088220a6,0x2986b1ac6b1aea0,0xce7298e739ce7,0x1adae1ace7010e7,0x298a62986b1ac6b,0x1ac8c2308c230a6,0x1ac6b1ac6b1aca6,0x298a61ac6b1ac6b,0x574a7576a1230a6,0x1bdaf560e7298a5,0x299e71b29b1b1ce,0x106f8f08c23218,0x1be882986f0106f,0x2306f1bc6f1bc6f,0x298a62995229870,0x8a4a52988c230a6,0x1a86aa92a3296a2,0x298a7576a51a86a,0x1bce7298a6298a5,0xa4c6f1bc6f1bdb0,0x299e829a9ea6696,0x1bc6f1bca6298a6,0x1be892986f1bc6f,0x230a61bc6f1bc6f,0x32c8023070,0x248501c06210cb,0x21c875800c26130,0x2308a228cb6c960,0x230cb229602308c,0x8c5808a]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6_7 : List (List Nat) := [[w15,w16,w167,w200,w234],[w16,w167,w171,w200,w234,w258],[w16,w158,w167,w200,w234,w258],[w158,w167,w200,w234,w258],[w16,w167,w200,w224,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_7 : LevelN true n23_T 6 n23_d6_7 :=
  levelStep_fast (nl := 329) (nx := n23_x5) (hintWords 1024 6 [0x298875848758561,0x1c0702308c2308c,0x5886f230a61c070,0x1cea6231622308c,0x298a6584731cc73,0x1cdb31cc8c298a6,0x298a6298731cc73,0x1cc731cca61cca6,0x1246c1b06c22073,0x1b0763b4ed1246c,0x7ac741d1b61d06c,0xa9c741b08c1b06c,0xaa074010041d004,0x21c873bc6c298a6,0x1d08ca8874a28f0,0x2206c220882206c,0x22049124491246c,0x220c5316a925c97,0x7a8490100412475,0x21c873beaa298a6,0x124496e0496dcf0,0x1268b2308c7fdec,0x1244d22088232a3,0x25c97aac4912449,0x148c51dcc5316ac,0x125ba125b91246c,0x7b9ed1244912449,0x1b0c58006c25c97,0xa30491b08c2308c,0x124491244912449,0x23097a92a112449,0x298c1aa48825ea6,0x39ce7298a629888,0x1b2ad1b1ea591bb,0x116401164299ef,0x221645929029964,0x39c871bc6f39d5b,0x298a639d5221c87,0x2308c]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6 : List (List Nat) := (((n23_d6_0 ++ n23_d6_1) ++ (n23_d6_2 ++ n23_d6_3)) ++ ((n23_d6_4 ++ n23_d6_5) ++ (n23_d6_6 ++ n23_d6_7)))
theorem n23_l6 : LevelN true n23_T 6 n23_d6 := (LevelN_append (LevelN_append (LevelN_append n23_l6_0 n23_l6_1) (LevelN_append n23_l6_2 n23_l6_3)) (LevelN_append (LevelN_append n23_l6_4 n23_l6_5) (LevelN_append n23_l6_6 n23_l6_7)))
def n23_x6 := toC16 n23_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len6 : 89 = n23_d6.length := by decide +kernel
def n23_d7_0 : List (List Nat) := [[w129,w167,w234,w258,w278],[w149,w167,w200,w234,w258,w278],[w70,w167,w200,w234,w258,w278],[w156,w167,w200,w234,w258,w278],[w167,w200,w234,w258,w275,w278],[w13,w167,w200,w234,w258,w278],[w80,w167,w200,w234,w258,w278],[w164,w167,w200,w234,w258],[w167,w187,w234,w258,w278],[w167,w200,w223,w234,w258,w278],[w15,w167,w200,w234,w258,w278],[w16,w167,w200,w234,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l7_0 : LevelN true n23_T 7 n23_d7_0 :=
  levelStep_fast (nl := 89) (nx := n23_x6) (hintWords 512 7 [0x4c2766b28000000,0x5ed96bb55a6d167,0x16c2613b685c2e17,0x5ee0172ddbcb76e,0x4ee413b885c2e17,0x5c2e170b85c2e17,0x140e783c5cc2e17,0x140a0002d980b74,0x20b678028140000,0x5e51978465deed75,0x21d048741209057a,0x140a05b68150482,0x1e0f0783c1e0f005,0x5f5045bbe16ef65b,0x14f005412090482,0x140a05028140a05,0x1e2fc78028140a05,0x2090482411e0f078,0x1e2fe82412090482,0x1008040200c78,0x600105b040001000,0x230b65b2d814b678,0x2c562b1c096cb65b,0x16d628758a1d0eb1,0x2010082d82304b1,0x1e0f0783c16cf008,0x16d625b2d96cb678,0x1e0100858ac562b1,0x201008040201183,0x201008040201008,0x2c562b13c1e0f078,0x61162b158ac562b1,0x12090482d188c,0x22aed85048240009,0x16cb787c31e11478,0x21d0ec562b158a0c,0x2712c5c43150ec5,0x22af60904824136e,0x231188c2d96cb68a,0x3158ac5c5314b65b,0x24120904e2c12c5,0x241209048241209,0x22b1c8c456371809,0x3158ac562b158ac5,0x28145b0563d8ac5,0x16cb6a15096c140a,0x16cb65b2d96d185b,0x24924922da48b60c,0x28140a056401492,0x16c140a05028140a,0x140a050001591,0x230140a05028000a,0x64cb7922da8518a1,0x16cf0a12d96cf0a1,0x2cb692492492478,0x231249249249245b,0x2490e92ca248b692,0x23118924921d0e92,0x16000582c1609,0x204f08146230160b,0x3f0145b2de551878,0x3f1f8877e659f88c,0x2ede0b7e3f10e87,0x16d0281be02c160b,0x230b65b2d96d188c,0x2df8fc7e3f118fc,0x2c160b0582c1797,0x230160b0582c160b,0x3f1f881462310398,0x3f1f8fc7e3f1f8fc,0x30180c0516cb68c,0x16c180006000000c,0x250f0942d96f320c,0x3b4125b2de68b678,0x21dda8743bb5daed,0x30b60ccdbb4b6ed,0x16d28942d830180c,0x230b65b2d96cb65b,0x31daed76bb4b6ed,0x30180c06030199c,0x674180c06030180c,0x3b5daed76a511894,0x21f3ced76bb5daed,0x2200201008040487,0x223408c4467d369b,0x40201b80051996,0x16f145b4da6efa01,0x40201d0804b68c,0x26f4401008040201,0x69b4ba4b368d368c,0x60cf0783c1e0f1a7,0x37342dcce65f218b,0x6a0000000371b8dc,0x371b8dc6e6af55a9,0x1e0f078d69e358dc,0x371b8dc6e371b878,0x36e20dd7371b8dc,0x16f6176d78341a0d,0x1e2fc782decf65b1,0x231198dc61e0f078,0x39dcee7d139f3b98,0x341a00068341ae7,0x375a7806834000d,0x341a0d068341a0d,0x230f00d068341a0d,0x39dcee7081e0f00f,0x6d1ce8773a1d0ee7,0x230f0783c1e36ae7,0x39dcee773b9cf078,0x39dcee773b9dcee7,0x16d188c466ddcfb6,0x3c1e0fdc230b68c,0x230f00f078001e00,0x586c361071e0f00d,0x5c81f61b0a1ec287,0x1e0f0780783c1e0f,0x231188c466391878,0x3ec361b0d851961,0x3c1e0f0783c1e78,0x1e01e0f0783c1e0f,0x584f0783c1e0f08c,0x586c361b0d86c361,0x65911b9b0a32c361,0x100804de6ed11ba,0x21d0fbd532991004,0x100804025cc0803,0x231198fc22994d7f,0x100804026b8099e,0x29b6fb6020100804,0x29b728c]) n23_cfg n23_l6 n23_len6 rfl (by decide +kernel)
def n23_d7 : List (List Nat) := n23_d7_0
theorem n23_l7 : LevelN true n23_T 7 n23_d7 := n23_l7_0
def n23_x7 := toC16 n23_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len7 : 12 = n23_d7.length := by decide +kernel
def n23_d8_0 : List (List Nat) := [[w167,w200,w234,w258,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l8_0 : LevelN true n23_T 8 n23_d8_0 :=
  levelStep_fast (nl := 12) (nx := n23_x7) (hintWords 512 7 [0x598000000002ca00,0x5aed569b459cf078,0x10e8743a1ed887,0x16d,0x5b80000000000000,0x21d0e87439e2de78,0x2e08743a1d0e87]) n23_cfg n23_l7 n23_len7 rfl (by decide +kernel)
def n23_d8 : List (List Nat) := n23_d8_0
theorem n23_l8 : LevelN true n23_T 8 n23_d8 := n23_l8_0
def n23_x8 := toC16 n23_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len8 : 1 = n23_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 9 :=
  lowSearch n23_B n23_l8 (by decide +kernel)

def n63_T : Nat := 0x3fcce0003feeeeee
def n63_R : List Nat := [0,1,2,3,4,5]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,26,30),(3,16,24),(4,8,24),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x5555555555555555,9,[1,2,3,4,5],false) :=
  mkSlice (w := 0) n63_B n23_B n23_L (by decide +kernel)
def n63_Z : List SliceD := [(0x5555555555555555,9,[1,2,3,4,5],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n63_s0
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(1,3,4)]),(0,[(3,3,4)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(2,3,4)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,2,5,6,9,10,14,24,26,28,45,46,47,54,55,60],[0,8,12,16,20,30,31,33,38,39,41,42,43,44,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,4,32,64,0x200,0x400,0x4000,0x1000000,0x4000000,0x10000000,0x200000000000,0x400000000000,0x800000000000,0x40000000000000,0x80000000000000,0x1000000000000000]
def n63_QM : List Nat := [1,0x100,0x1000,0x10000,0x100000,0x40000000,0x80000000,0x200000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x4000000000000000,0x8000000000000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d9_0 : List (List Nat) := [[w167,w200,w234,w258,w278,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l9_0 : LevelN true n63_T 9 n63_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0,0,0x1c6140000000000,0x4503ce34c2ca248,0x5c20965410544d2,0x8607de75c6da658,0x1280c39e69648e2,4]) n63_cfg (LevelN_nil true n63_T 8) rfl rfl (by decide +kernel)
def n63_d9 : List (List Nat) := n63_d9_0
theorem n63_l9 : LevelN true n63_T 9 n63_d9 := n63_l9_0
def n63_x9 := toC16 n63_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len9 : 1 = n63_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 10 :=
  lowSearch n63_B n63_l9 (by decide +kernel)


def raw : Nat := 4597295611315678958
def wit : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n63_T) (V := 12) (p0 := 1) (p1 := 33) (p2 := 45) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n63_B n63_L h hlt

end PEqualNP.Outside.V_meta_127997__k12

theorem PEqualNP.Outside.V_meta_127997__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4597295611315678958 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4597295611315678958 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127997__k12.upper, PEqualNP.Outside.V_meta_127997__k12.lower⟩
