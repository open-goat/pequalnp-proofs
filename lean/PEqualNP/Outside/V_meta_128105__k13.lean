import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128105__k13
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

def A : Nat := 0xcccccccc
def B : Nat := 0x22aa0000aaaa
def C : Nat := 0x30300000f0f0
def D : Nat := 0xaaaa0000aaaa
def E : Nat := 0xcccc00000000
def F : Nat := 0xf0000000f000
def G : Nat := 0xf000f000f000
def H : Nat := 0xf0f00000f0f0
def I : Nat := 0xf0f0f0f0f0f0
def J : Nat := 0xfccc0000f000
def K : Nat := 0xff000000ff00
def L : Nat := 0xff00ff00ff00
def M : Nat := 0xa000a000a000a
def N : Nat := 0x22002200aa00aa
def O : Nat := 0x30003000f000f0
def P : Nat := 0x88008800000000
def Q : Nat := 0xa000a000a000a0
def R : Nat := 0xaa00aa00aa00aa
def S : Nat := 0xaaaaaa00aaaaaa
def T : Nat := 0xc000c000000000
def U : Nat := 0xc000c000c000c0
def V : Nat := 0xcc00cc00000000
def X : Nat := 0xcc00cc00cc00cc
def Y : Nat := 0xcc00cccccccccc
def Z : Nat := 0xcccccc00000000
def AA : Nat := 0xf000f000f000f0
def AB : Nat := 0xf000f0f0f0f0f0
def AC : Nat := 0xf0f0f000f0f0f0
def AD : Nat := 0xfa00f000fa00f0
def AE : Nat := 0xfc00fc00f000f0
def AF : Nat := 0xfc00fc00fc00fc
def AG : Nat := 0xff000000ff0000
def AH : Nat := 0x202020202020202
def AI : Nat := 0x30003000f000f00
def AJ : Nat := 0x4cc0ccc00000000
def AK : Nat := 0x808080808080808
def AL : Nat := 0xa0a0a0a0a0a0a0a
def AM : Nat := 0xa0aaaaa0a0aaaaa
def AN : Nat := 0xaaa0aaa0aaa0aaa
def AO : Nat := 0xc0c0c0c00000000
def AP : Nat := 0xc0c0c0c0c0c0c0c
def AQ : Nat := 0xc0ccccc00000000
def AR : Nat := 0xccc0ccc00000000
def AS : Nat := 0xccc0ccc0ccc0ccc
def AT : Nat := 0xe0a0c000a0a0000
def AU : Nat := 0xe0e0e0e0e0e0e0e
def AV : Nat := 0xeee0ccc0aaa0000
def AW : Nat := 0xf000f000f000f00
def AX : Nat := 0xf00ff000f00ff00
def AY : Nat := 0xf0c0f0c0f000f00
def AZ : Nat := 0xf0c0f0c0f0c0f0c
def BA : Nat := 0xf0f00000f0f0000
def BB : Nat := 0xfcc0fcc0f000f00
def BC : Nat := 0xff00ff00ff00ff0
def BD : Nat := 0xfff00000fff0000
def BE : Nat := 0x100030005000f000
def BF : Nat := 0x101030305050f0f0
def BG : Nat := 0x105030f05050f0f0
def BH : Nat := 0x10f030f050f0f0f0
def BI : Nat := 0x110033005500ff00
def BJ : Nat := 0x11aa330055aaff00
def BK : Nat := 0x11aa33aa55aaffaa
def BL : Nat := 0x130013005f005f00
def BM : Nat := 0x15003f005500ff00
def BN : Nat := 0x1f003f005f00ff00
def BO : Nat := 0x20202020a0a0a0a0
def BP : Nat := 0x20aa20aaa0aaa0aa
def BQ : Nat := 0x22002200aa00aa00
def BR : Nat := 0x2222222222222222
def BS : Nat := 0x22222222aaaaaaaa
def BT : Nat := 0x2222aaaaaaaaaaaa
def BU : Nat := 0x22aa0000aaaa0000
def BV : Nat := 0x22aa00aaaaaa00aa
def BW : Nat := 0x22aa2222aaaaaaaa
def BX : Nat := 0x22aa22aaaaaaaaaa
def BY : Nat := 0x2a2a2a2a2a2a2a2a
def BZ : Nat := 0x2a2a2a2aaaaaaaaa
def CA : Nat := 0x2aaa2aaaaaaaaaaa
def CB : Nat := 0x30003000f000f000
def CC : Nat := 0x30003030f000f0f0
def CD : Nat := 0x30003300f000ff00
def CE : Nat := 0x3000f000f000f000
def CF : Nat := 0x30103010f050f050
def CG : Nat := 0x30300000f0f00000
def CH : Nat := 0x3030303030303030
def CI : Nat := 0x30303030f0f0f0f0
def CJ : Nat := 0x3030f0f0f0f0f0f0
def CK : Nat := 0x30b030b0f0f0f0f0
def CL : Nat := 0x30ba30baf0faf0fa
def CM : Nat := 0x30cc30ccf000f000
def CN : Nat := 0x30f03030f0f0f0f0
def CO : Nat := 0x30f030f0f0f0f0f0
def CP : Nat := 0x30fc30fcf0f0f0f0
def CQ : Nat := 0x30fc30fcf0fcf0fc
def CR : Nat := 0x30ff0000f0ff0000
def CS : Nat := 0x30ff3030f0fff0f0
def CT : Nat := 0x31003100f500f500
def CU : Nat := 0x32003000fa00f000
def CV : Nat := 0x32223000faaaf000
def CW : Nat := 0x32323030fafaf0f0
def CX : Nat := 0x32fa30f0fafaf0f0
def CY : Nat := 0x33000000ff000000
def CZ : Nat := 0x3300330033003300
def DA : Nat := 0x33003300ff00ff00
def DB : Nat := 0x3300ff00ff00ff00
def DC : Nat := 0x33223300ffaaff00
def DD : Nat := 0x33303330fff0fff0
def DE : Nat := 0x33330000ffff0000
def DF : Nat := 0x33333030fffff0f0
def DG : Nat := 0x33cc33ccff00ff00
def DH : Nat := 0x33ff0000ffff0000
def DI : Nat := 0x3c3c3c3c3c3c3c3c
def DJ : Nat := 0x3c3c3c3cf0f0f0f0
def DK : Nat := 0x3c3c3c3cfcfcfcfc
def DL : Nat := 0x3ccc3cccf000f000
def DM : Nat := 0x3f003f00ff00ff00
def DN : Nat := 0x3fff0000ffff0000
def DO : Nat := 0x4444cccc00000000
def DP : Nat := 0x4444cccc4444cccc
def DQ : Nat := 0x4444ecec0000a0a0
def DR : Nat := 0x44cc44cc00000000
def DS : Nat := 0x4500cf0005000f00
def DT : Nat := 0x4c4c4c4c00000000
def DU : Nat := 0x4f00cf000f000f00
def DV : Nat := 0x5000f0005000f000
def DW : Nat := 0x5050505050505050
def DX : Nat := 0x5050f0f05050f0f0
def DY : Nat := 0x50f050f050f050f0
def DZ : Nat := 0x5444fccc5000f000
def EA : Nat := 0x5454545454545454
def EB : Nat := 0x5500ff005500ff00
def EC : Nat := 0x5550555055505550
def ED : Nat := 0x5f005f005f005f00
def EE : Nat := 0x6666666666666666
def EF : Nat := 0x70007000f000f000
def EG : Nat := 0x70707070f0f0f0f0
def EH : Nat := 0x77007700ff00ff00
def EI : Nat := 0x8080808000000000
def EJ : Nat := 0x8080808080808080
def EK : Nat := 0x8800880000000000
def EL : Nat := 0x8800aaaa0000aaaa
def EM : Nat := 0x8888888800000000
def EN : Nat := 0x8888888888888888
def EO : Nat := 0x8888aaaa0000aaaa
def EP : Nat := 0x88aa88aa00aa00aa
def EQ : Nat := 0x88aa88aa88aa88aa
def ER : Nat := 0x8a8a8a8a0a0a0a0a
def ES : Nat := 0x8a8a8a8a8a8a8a8a
def ET : Nat := 0x9898989898989898
def EU : Nat := 0xa000a000a000a000
def EV : Nat := 0xa0a0a0a0a0a0a0a0
def EW : Nat := 0xa0a0aaaaa0a0aaaa
def EX : Nat := 0xa0aaa0aaa0aaa0aa
def EY : Nat := 0xa2a2a2a2a2a2a2a2
def EZ : Nat := 0xa2a2a2a2aaaaaaaa
def FA : Nat := 0xa4ecaceca0a0a0a0
def FB : Nat := 0xa888a888a000a000
def FC : Nat := 0xa8a8a8a8a0a0a0a0
def FD : Nat := 0xa8a8a8a8a8a8a8a8
def FE : Nat := 0xaa00aa00aa00aa00
def FF : Nat := 0xaa00aaaaaa00aaaa
def FG : Nat := 0xaa0aaa0aaa0aaa0a
def FH : Nat := 0xaa22aa22aaaaaaaa
def FI : Nat := 0xaa88aa88aa00aa00
def FJ : Nat := 0xaa88aa88aa88aa88
def FK : Nat := 0xaaa0aaa0aaa0aaa0
def FL : Nat := 0xaaaa0000aaaa0000
def FM : Nat := 0xaaaa00aaaaaa00aa
def FN : Nat := 0xaaaa0222aaaa0aaa
def FO : Nat := 0xaaaa0aaaaaaa0aaa
def FP : Nat := 0xaaaa2222aaaaaaaa
def FQ : Nat := 0xaaaaa0a0aaaaa0a0
def FR : Nat := 0xaaaaaaaaaaaaaaaa
def FS : Nat := 0xaeaeaeaeaeaeaeae
def FT : Nat := 0xb0003000f000f000
def FU : Nat := 0xb030b030f0f0f0f0
def FV : Nat := 0xb0b03030f0f0f0f0
def FW : Nat := 0xba003000fa00f000
def FX : Nat := 0xbaaa3000faaaf000
def FY : Nat := 0xbaba3030fafaf0f0
def FZ : Nat := 0xbafa30f0fafaf0f0
def GA : Nat := 0xbb003300ff00ff00
def GB : Nat := 0xbbaa3300ffaaff00
def GC : Nat := 0xc000c00000000000
def GD : Nat := 0xc000c000c000c000
def GE : Nat := 0xc000c000f0f0f0f0
def GF : Nat := 0xc0c0c0c000000000
def GG : Nat := 0xc0c0c0c0c0c0c0c0
def GH : Nat := 0xc0c0cccc00000000
def GI : Nat := 0xc0c0f0f00000f0f0
def GJ : Nat := 0xc0ccc0cc00000000
def GK : Nat := 0xc0f0c0f000f000f0
def GM : Nat := 0xc4c4c4c400000000
def GN : Nat := 0xc800c00000000000
def GO : Nat := 0xc8c8c8c8c8c8c8c8
def GP : Nat := 0xcc00cc0000000000
def GQ : Nat := 0xcc00cc00cc00cc00
def GR : Nat := 0xcc00cc00cccccccc
def GS : Nat := 0xcc00cccc00000000
def GT : Nat := 0xcc00eeaa0000aaaa
def GU : Nat := 0xcc00ff000000ff00
def GV : Nat := 0xcc0ccc0c00000000
def GW : Nat := 0xcc0ccc0ccc0ccc0c
def GX : Nat := 0xcc44cc4400000000
def GY : Nat := 0xcc4ccc4c00000000
def GZ : Nat := 0xcc4ccc4ccc4ccc4c
def HA : Nat := 0xccc0ccc000000000
def HB : Nat := 0xcccc000000000000
def HC : Nat := 0xcccc0000cccc0000
def HD : Nat := 0xcccccccc00000000
def HE : Nat := 0xcccccccc0c0c0c0c
def HF : Nat := 0xcccccccccccccccc
def HG : Nat := 0xccecccec00a000a0
def HH : Nat := 0xcceeccee00aa00aa
def HI : Nat := 0xccfcccfc00f000f0
def HJ : Nat := 0xccffcccc00ff0000
def HK : Nat := 0xcd00cf0005000f00
def HL : Nat := 0xce00ce000a000a00
def HM : Nat := 0xce0ace0a0a0a0a0a
def HN : Nat := 0xcececece0a0a0a0a
def HO : Nat := 0xceeeceee0aaa0aaa
def HP : Nat := 0xcf00cc000f000000
def HQ : Nat := 0xcf00cf000f000f00
def HR : Nat := 0xcf00ff000f00ff00
def HS : Nat := 0xcf0fcc000f0f0000
def HT : Nat := 0xcf30cf300ff00ff0
def HU : Nat := 0xcf8acf000f0a0f00
def HV : Nat := 0xcfcccfcc0f000f00
def HW : Nat := 0xcfcf00000f0f0000
def HX : Nat := 0xcfcfcccc0f0f0000
def HY : Nat := 0xd0d0d0d050505050
def HZ : Nat := 0xdcccfccc5000f000
def IA : Nat := 0xdcdcdcdcdcdcdcdc
def IB : Nat := 0xdd00dd0055005500
def IC : Nat := 0xdf00df005f005f00
def ID : Nat := 0xe000c000a0000000
def IE : Nat := 0xe0a0c000a0a00000
def IF : Nat := 0xe0c0e0c0a000a000
def IG : Nat := 0xe0e0c0c0a0a00000
def IH : Nat := 0xe0e0e0e0a0a0a0a0
def II : Nat := 0xe0e0e0e0e0e0e0e0
def IJ : Nat := 0xe0f0c0f0a0f000f0
def IK : Nat := 0xe4e4ececa0a0a0a0
def IL : Nat := 0xea00c000aa000000
def IM : Nat := 0xeaaac000aaaa0000
def IN : Nat := 0xeaeac0c0aaaa0000
def IO : Nat := 0xeaeaeaeaeaeaeaea
def IP : Nat := 0xeafac0f0aafa00f0
def IQ : Nat := 0xec00ec00a000a000
def IR : Nat := 0xeca0eca0a0a0a0a0
def IS : Nat := 0xeccceccca000a000
def IT : Nat := 0xececececa0a0a0a0
def IU : Nat := 0xeceeeceea0aaa0aa
def IV : Nat := 0xee00cc00aa000000
def IW : Nat := 0xeeaacc00aaaa0000
def IX : Nat := 0xeeaaeeaaaaaaaaaa
def IY : Nat := 0xeecceeccaa00aa00
def IZ : Nat := 0xeecceecceecceecc
def JA : Nat := 0xeeeeccccaaaa0000
def JB : Nat := 0xeeeeeeeeaaaaaaaa
def JC : Nat := 0xeeeeeeeeeeeeeeee
def JD : Nat := 0xef00cf00af000f00
def JE : Nat := 0xefaacf00afaa0f00
def JF : Nat := 0xefefcf00afaf0f00
def JG : Nat := 0xf0000000f0000000
def JH : Nat := 0xf000f000f000f000
def JI : Nat := 0xf000f000f0f0f0f0
def JJ : Nat := 0xf000f000ff00ff00
def JK : Nat := 0xf000f0f0f000f0f0
def JL : Nat := 0xf000fcccf000f000
def JM : Nat := 0xf000ff00f000ff00
def JN : Nat := 0xf020f020f0a0f0a0
def JO : Nat := 0xf0303030f0f0f0f0
def JP : Nat := 0xf030f000f0f0f000
def JQ : Nat := 0xf030f030f030f030
def JR : Nat := 0xf030f030f0f0f0f0
def JS : Nat := 0xf050f050f050f050
def JT : Nat := 0xf070f070f0f0f0f0
def JU : Nat := 0xf080f080f000f000
def JV : Nat := 0xf0a0f000f0a0f000
def JW : Nat := 0xf0a0f0a0f0a0f0a0
def JX : Nat := 0xf0aaf0aaf0aaf0aa
def JY : Nat := 0xf0c0c0c0f0000000
def JZ : Nat := 0xf0c0f000f000f000
def KA : Nat := 0xf0c0f000f0c0f000
def KB : Nat := 0xf0c0f0c0f000f000
def KC : Nat := 0xf0ccf0ccf000f000
def KD : Nat := 0xf0f00000f0f00000
def KE : Nat := 0xf0f0f0f0f0f0f0f0
def KF : Nat := 0xf0faf0faf0faf0fa
def KG : Nat := 0xf0fcf0fcf0f0f0f0
def KH : Nat := 0xf0fff0f0f0fff0f0
def KI : Nat := 0xf222f222faaafaaa
def KJ : Nat := 0xf2f2f2f2f2f2f2f2
def KK : Nat := 0xf300f300ff00ff00
def KL : Nat := 0xf333f000fffff000
def KM : Nat := 0xf3f0f3f0f3f0f3f0
def KN : Nat := 0xf444fcccf000f000
def KO : Nat := 0xf500f500f500f500
def KP : Nat := 0xf888f888f000f000
def KQ : Nat := 0xf8f8f8f8f8f8f8f8
def KR : Nat := 0xfa00f000fa00f000
def KS : Nat := 0xfaaaf000faaaf000
def KT : Nat := 0xfaaafaaafaaafaaa
def KU : Nat := 0xfaf0faf0faf0faf0
def KV : Nat := 0xfafaf0f0fafaf0f0
def KW : Nat := 0xfafafafafafafafa
def KX : Nat := 0xfc00cc00f0000000
def KY : Nat := 0xfc00fc00f000f000
def KZ : Nat := 0xfc00fc00fc00fc00
def LA : Nat := 0xfc30fc30f0f0f0f0
def LB : Nat := 0xfccc0000f0000000
def LC : Nat := 0xfccc0cccf0000000
def LD : Nat := 0xfcccccccf0000000
def LE : Nat := 0xfcccf000f000f000
def LF : Nat := 0xfcccf000fcccf000
def LG : Nat := 0xfcccfcccf000f000
def LH : Nat := 0xfcecfcccf0a0f000
def LI : Nat := 0xfcf0fcf0f0f0f0f0
def LJ : Nat := 0xfcfcccccf0f00000
def LK : Nat := 0xfcfcfcfcf0f0f0f0
def LL : Nat := 0xfcfcfcfcfcfcfcfc
def LM : Nat := 0xfe00fc00fa00f000
def LN : Nat := 0xfeccfcccfa00f000
def LO : Nat := 0xfeeefcccfaaaf000
def LP : Nat := 0xfefafcf0fafaf0f0
def LQ : Nat := 0xfefefefefefefefe
def LR : Nat := 0xff000000ff000000
def LS : Nat := 0xff005500ff005500
def LT : Nat := 0xff00ff00ff00ff00
def LU : Nat := 0xff00ffaaff00ffaa
def LV : Nat := 0xff0aff0aff0aff0a
def LW : Nat := 0xff0cff0cff00ff00
def LX : Nat := 0xff0cff0cff0cff0c
def LY : Nat := 0xff0fff00ff0fff00
def LZ : Nat := 0xff20ff20ffa0ffa0
def MA : Nat := 0xff22ff22ff22ff22
def MB : Nat := 0xff22ff22ffaaffaa
def MC : Nat := 0xff30ff30fff0fff0
def MD : Nat := 0xff33ff00ffffff00
def ME : Nat := 0xff88ff88ff00ff00
def MF : Nat := 0xffa0ffa0ffa0ffa0
def MG : Nat := 0xffaaff00ffaaff00
def MH : Nat := 0xffaaffaaffaaffaa
def MI : Nat := 0xffc0ffc0ff00ff00
def MJ : Nat := 0xffccccccff000000
def MK : Nat := 0xffccff00ff00ff00
def ML : Nat := 0xffccff00ffccff00
def MM : Nat := 0xffccffccff00ff00
def MN : Nat := 0xffccffccffccffcc
def MO : Nat := 0xfff0ff00fff0ff00
def MP : Nat := 0xfff0fff0fff0fff0
def MQ : Nat := 0xffff0000ffff0000
def MR : Nat := 0xffffcc00ffff0000
def MS : Nat := 0xffffccccffff0000
def MT : Nat := 0xffffcf00ffff0f00
def MU : Nat := 0xfffff000fffff000
def MV : Nat := 0xfffff0f0fffff0f0
def MW : Nat := 0xffffff00ffffff00
def MX : Nat := 0xffffffff00000000
def n0_T : Nat := 0x6a6a6a6a6a6a6a6a
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,8,32,64]
def n0_QM : List Nat := [1,4,16,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 15 4 4 16 0x1111 0xffff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[FR,GG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[FR,GG,HF],[FR,GG],[AP,FR,HF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [0]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 3 = n0_d2.length := by decide +kernel
def n0_d3 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 3) (nx := n0_x2) (hintWords 8 170 [0x5458]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x6ac06ac06ac06ac0
def n1_R : List Nat := [0,1,2,3]
def n1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_s0 : SliceProp true n1_R n1_T (0xaaaa,4,[3,1,2],false) :=
  mkSlice (w := 1) n1_B n0_B n0_L (by decide +kernel)
def n1_Z : List SliceD := [(0xaaaa,4,[3,1,2],false)]
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n1_s0
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[6,7,9,11,13,14],[0,1,2,3,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000]
def n1_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x8000]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := [0,1,2,3]
def n1_d4 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4 : LevelN true n1_T 4 n1_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe5400]) n1_cfg (LevelN_nil true n1_T 3) rfl rfl (by decide +kernel)
def n1_x4 := toC16 n1_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len4 : 1 = n1_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 :=
  lowSearch n1_B n1_l4 (by decide +kernel)
def n2_T : Nat := 0x1e1e1e1e1e1e1e1e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,16]
def n2_QM : List Nat := [1,32,64,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[JC,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 1 = n2_d1.length := by decide +kernel
def n2_d2 := [[FR,JC,KE],[JC,KE],[BR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 1) (nx := n2_x1) (hintWords 2 512 [0]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 3 = n2_d2.length := by decide +kernel
def n2_d3 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 3) (nx := n2_x2) (hintWords 8 170 [0x5458]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0x7f807f807f807f8
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n3_B n2_B n2_L (by decide +kernel)
def n3_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n3_s0
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n3_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,1,2]
def n3_d4 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0x2c2c2c2c2c2c2c2c
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,32]
def n4_QM : List Nat := [1,2,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[HF,II],[IA,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2 := [[HF,JC,KE],[BR,HF,KE],[EV,HF,KE],[DW,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 512 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 4 = n4_d2.length := by decide +kernel
def n4_d3 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 4) (nx := n4_x2) (hintWords 4 256 [0xe4]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0xacacacacacacacac
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,8,32,0x80]
def n5_QM : List Nat := [1,2,16,64]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d2 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2 : LevelN true n5_T 2 n5_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 1 = n5_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 :=
  lowSearch n5_B n5_l2 (by decide +kernel)
def n6_T : Nat := 0x6e6e6e6e6e6e6e6e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,32,64]
def n6_QM : List Nat := [1,16,0x80]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d1 := [[EY,HF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1 : LevelN true n6_T 1 n6_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2 := [[EV,FR,HF],[AL,FR,HF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 512 [1]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3 := [[FR,HF,KE]]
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
def n7_T : Nat := 0x7ac07ac07ac07ac
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n7_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s1 : SliceProp true n7_R n7_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n7_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s2 : SliceProp true n7_R n7_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n7_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s3 : SliceProp true n7_R n7_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n7_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s4 : SliceProp true n7_R n7_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n7_B n5_B n5_L (by decide +kernel)
def n7_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,3,0],false),(0xff,3,[0,1,2],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n7_s0
  · exact n7_s1
  · exact n7_s2
  · exact n7_s3
  · exact n7_s4
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(4,[]),(1,[]),(3,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(3,[(2,0,2)]),(0,[(2,0,1)]),(3,[(2,1,2)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400]
def n7_QM : List Nat := [1,2,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0,1,3,2,4,7,5,8,11,6,9,10,12]
def n7_d3 := [[FR,KU,LL,LT],[FR,KF,LL,LT],[FD,KQ,LL,LT],[AF,FD,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [7]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 4 = n7_d3.length := by decide +kernel
def n7_d4 := [[FR,HF,KE,KJ,LT],[FR,HF,KE,LT,MA],[FR,HF,KE,LT,LV],[M,FR,HF,KE,LT],[R,AL,HF,KE,LT],[FR,HF,KE,KU,LT],[FE,FR,KE,LL,LT],[AP,FE,FR,KE,LT],[FE,FR,HF,KE,MN],[FE,FR,HF,KE,MP],[FR,HF,KE,KF,LT],[R,FR,KE,LL,LT],[R,AP,FR,KE,LT],[R,FR,HF,KE,MN],[R,CZ,FR,HF,KE],[R,FR,HF,KE,MP],[R,AW,FR,HF,KE],[FD,FR,HF,KE,LT],[FD,HF,KE,LT],[AF,FR,HF,KE,LT],[FD,FR,KE,LL,LT],[FD,KE,LL,LT],[EA,KE,LL,LT],[FR,KE,KZ,LL,LT],[AF,FR,KE,LL,LT],[FJ,FR,HF,KE,LT],[AZ,FR,HF,KE,LT],[EQ,FR,HF,KE,LT],[EQ,HF,KE,LT],[FR,HF,KE,KM,LT],[FK,FR,HF,KE,LT],[FK,HF,KE,LT,MP],[FK,HF,KE,LT],[EC,HF,KE,LT,MP],[EX,FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4 : LevelN true n7_T 4 n7_d4 :=
  levelStep_fast (nl := 4) (nx := n7_x3) (hintWords 32 102 [0xa52b020180c000600028e701cea8000801d0f3a0e138120401093810738022308e1738450b5a519420]) n7_cfg n7_l3 n7_len3 rfl (by decide +kernel)
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 35 = n7_d4.length := by decide +kernel
def n7_d5 := [[BR,FR,HF,KE,LT],[AL,FR,HF,KE,LT],[FE,FR,HF,KE,LT],[R,FR,HF,KE,LT],[FR,HF,KE,LL,LT],[FR,KE,LL,LT],[AP,FR,KE,LT],[FR,HF,KE,LT,MN],[CZ,FR,HF,KE,LT],[FR,HF,KE,LT,MP],[AW,FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l5 : LevelN true n7_T 5 n7_d5 :=
  levelStep_fast (nl := 35) (nx := n7_x4) (hintZip n7_h 262 (hintWords 16 128 [0x1115110d020104040004101030300d0d155004dddddd2332d339331dd14004222d2ddd2223662212d240023211d311312dd2134004114040030020d010d00030,0xd222124002d232112221210404113d3d3ddddd200040d22010d000dd00330004d00100002040300ddd0411118d8d1111444414148840d0d11114115d5dd500dd,0x212211]) (hintWords 64 85 [0x76fb90b6cadc59baa9a2799a5595259184e38a181f79d71b69961141759551349140f38d])) n7_cfg n7_l4 n7_len4 rfl (by decide +kernel)
def n7_x5 := toC16 n7_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len5 : 11 = n7_d5.length := by decide +kernel
def n7_d6 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l6 : LevelN true n7_T 6 n7_d6 :=
  levelStep_fast (nl := 11) (nx := n7_x5) (hintWords 32 102 [0x2e1b06a4a103324a211404f0b84113444]) n7_cfg n7_l5 n7_len5 rfl (by decide +kernel)
def n7_x6 := toC16 n7_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len6 : 1 = n7_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 7 :=
  lowSearch n7_B n7_l6 (by decide +kernel)
def n8_T : Nat := 0x6aea6aea6aea6aea
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n8_B n6_B n6_L (by decide +kernel)
def n8_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n8_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,1,2,3,4]
def n8_d4 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)
def n9_T : Nat := 0xaac0aac0aac0aac0
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n9_B n5_B n5_L (by decide +kernel)
def n9_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n9_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0]
def n9_d3 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0x2e2e2e2e2e2e2e2e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32]
def n10_QM : List Nat := [1,16,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d2 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)
def n11_T : Nat := 0x2828282828282828
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,32]
def n11_QM : List Nat := [1,2,4,16,64,0x80]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 63 2 6 64 65 0xfff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[EN,EV],[AL,BR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 2 = n11_d1.length := by decide +kernel
def n11_d2 := [[EN,FR,KE],[AL,FR,HF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 2) (nx := n11_x1) (hintWords 2 512 [2]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 2 = n11_d2.length := by decide +kernel
def n11_d3 := [[FR,HF,KE]]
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
def n12_T : Nat := 0xaea0aea0aea0aea
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n12_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d3 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x3e3e3e3e3e3e3e3e
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,16,32]
def n13_QM : List Nat := [1,64,0x80]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 7 5 3 8 0x1249 0x7fff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[HF,KJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 1 = n13_d1.length := by decide +kernel
def n13_d2 := [[HF,JC,KE],[AL,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 1) (nx := n13_x1) (hintWords 2 512 [1]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 256 [0x6c]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x3cec3cec3cec3cec
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n14_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n14_B n13_B n13_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n14_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [0,2,1,4,3,5]
def n14_d3 := [[FR,HF,JQ,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
def n14_d4 := [[FR,GQ,HF,KE,LT],[FR,HF,KE,LT,MN],[X,FR,HF,KE,LT],[CZ,FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 1) (nx := n14_x3) (hintWords 8 170 [0x22e4410c8]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5 : LevelN true n14_T 5 n14_d5 :=
  levelStep_fast (nl := 4) (nx := n14_x4) (hintWords 16 128 [0x22222298762222010000000020010000]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 1 = n14_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 :=
  lowSearch n14_B n14_l5 (by decide +kernel)
def n15_T : Nat := 0x606060606060606
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4]
def n15_QM : List Nat := [1,8,16,32,64,0x80]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 63 2 6 64 65 0xfff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := []
def n15_d1 := [[KW,LL],[AL,AP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1 : LevelN true n15_T 1 n15_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 2 = n15_d1.length := by decide +kernel
def n15_d2 := [[FR,KE,LL],[AL,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 2) (nx := n15_x1) (hintWords 2 512 [2]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 256 [0xc6]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)
def n16_T : Nat := 0x6ac06ac06ac06ac
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n16_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n16_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s2 : SliceProp true n16_R n16_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n16_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s3 : SliceProp true n16_R n16_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n16_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s4 : SliceProp true n16_R n16_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n16_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s5 : SliceProp true n16_R n16_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n16_s0
  · exact n16_s1
  · exact n16_s2
  · exact n16_s3
  · exact n16_s4
  · exact n16_s5
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(5,[(2,1,2)]),(0,[]),(3,[]),(1,[]),(5,[(2,0,2)]),(5,[(1,0,2)]),(3,[(2,1,2)]),(1,[(2,0,2),(2,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(5,[(2,0,2),(2,1,2)]),(5,[(1,0,2),(1,1,2)]),(3,[(0,1,2)]),(0,[(1,0,1)]),(5,[(1,1,2)]),(1,[(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(2,0,2)]),(1,[(0,0,1)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,5,7,9,10],[0,1,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,0x80,0x200,0x400]
def n16_QM : List Nat := [1,2,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 22 22 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [2,4,1,0,5,16,12,6,3,17,15,9,18,7,20,8,14,19,11,13,21,10]
def n16_d3 := [[R,AL,AP],[FR,KU,LL,LT],[FE,FR,KU,LL],[FD,FE,HF,KE],[FD,FE,KE,LL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x2709c1ce]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 5 = n16_d3.length := by decide +kernel
def n16_d4 := [[FR,HF,KE,KJ,LT],[R,AL,HF,KE],[AL,AP,FR,LT],[FR,HF,KE,KU,LT],[FE,FR,KE,LL,LT],[AP,FE,FR,KE,LT],[FE,FR,HF,IZ,KE],[FE,FR,HF,KE,KU],[FE,FR,HF,KE,LL],[FE,FR,KE,LL],[AP,FE,FR,KE],[R,FR,HF,KE,LL],[R,FR,KE,LL],[R,AP,FR,KE],[FD,FR,HF,KE,LT],[FD,FR,KE,LL,LT],[FR,KE,KZ,LL,LT],[EQ,FR,HF,KE,LT],[FR,HF,KE,KM,LT],[EX,FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 5) (nx := n16_x3) (hintWords 32 102 [0x62006ba84215cc0564b18c8d183a0e09842118c2348318f7b06384a4c9321a842107bf118c899860817a06f8c0b705d01b358d62d8c289964a929410e701c62,1]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 20 = n16_d4.length := by decide +kernel
def n16_d5 := [[BR,FR,HF,KE,LT],[AL,FR,HF,KE,LT],[FE,FR,HF,KE,LT],[FE,FR,HF,KE],[R,FR,HF,KE],[FR,HF,KE,LL,LT],[FR,KE,LL,LT],[AP,FR,KE,LT],[CZ,FR,HF,KE,LT],[AW,FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5 : LevelN true n16_T 5 n16_d5 :=
  levelStep_fast (nl := 20) (nx := n16_x4) (hintWords 64 85 [0x1d01201c0010410010400010406da00100100110f0001406401820800406052c51571c41c4104105001040104182086105182104084082002042142582082102,0x100829504054101420420021424421820821850850a17840829104100821898d48a12445c41041041041010410410410440413e049f78f1041043c41041043c0,0x1000145040000040182080a40100002082182040002142a020829c21021430c53230c381b31814c1451830c614614630c1824429854511461454224517da]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 10 = n16_d5.length := by decide +kernel
def n16_d6 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l6 : LevelN true n16_T 6 n16_d6 :=
  levelStep_fast (nl := 10) (nx := n16_x5) (hintWords 32 102 [0xf8425f04262f4dcd949a0873825c8525886]) n16_cfg n16_l5 n16_len5 rfl (by decide +kernel)
def n16_x6 := toC16 n16_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len6 : 1 = n16_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 7 :=
  lowSearch n16_B n16_l6 (by decide +kernel)
def n17_T : Nat := 0xacccacccacccaccc
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n17_B n5_B n5_L (by decide +kernel)
def n17_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n17_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0]
def n17_d3 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
def n18_T : Nat := 0x676067606760676
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n18_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n18_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n18_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n18_B n15_B n15_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n18_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,1,2,4,5,3,6]
def n18_d3 := [[FR,IA,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
def n18_d4 := [[FR,HF,JC,KE,LT],[FR,HF,KE,KW,LT],[CH,FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 1) (nx := n18_x3) (hintWords 16 128 [0x6180431]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 3 = n18_d4.length := by decide +kernel
def n18_d5 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5 : LevelN true n18_T 5 n18_d5 :=
  levelStep_fast (nl := 3) (nx := n18_x4) (hintWords 16 128 [0x40020292b20101c1812171]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)
def n19_T : Nat := 0xaac0c0c0aac0c0c0
def n19_R : List Nat := [0,1,2,3,4]
def n19_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,17,25),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n19_B n17_B n17_L (by decide +kernel)
def n19_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,3)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[6,7,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,9,10,11,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [64,0x80,0x4000,0x8000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n19_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 2 2 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1]
def n19_d4 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [2]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0x8f808f808f808f8
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n10_B n10_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,16,32,64,0x80,0x800]
def n20_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0]
def n20_d3 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x3eee3eee3eee3eee
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n21_B n13_B n13_L (by decide +kernel)
def n21_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n21_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,1,2]
def n21_d4 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)
def n22_T : Nat := 0x6a006a006a006a
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n15_B n15_L (by decide +kernel)
def n22_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,32,64]
def n22_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,3,4]
def n22_d4 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x6a7f6a006a7f6a
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n23_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n23_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n23_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n23_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s4 : SliceProp true n23_R n23_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n23_B n22_B n22_L (by decide +kernel)
def n23_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x3030303,3,[0,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
  · exact n23_s4
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(4,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,5,6,8,9,10,11,12,13,14,17,19,21,22],[0,2,4,7,15,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000]
def n23_QM : List Nat := [1,4,16,0x80,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 10 10 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3,4,5,6,7,8,9]
def n23_d6 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6 : LevelN true n23_T 6 n23_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x19111110108070101030303030033301212625202420232]) n23_cfg (LevelN_nil true n23_T 5) rfl rfl (by decide +kernel)
def n23_x6 := toC16 n23_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len6 : 1 = n23_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 7 :=
  lowSearch n23_B n23_l6 (by decide +kernel)
def n24_T : Nat := 0x777f8880777f888
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xaaaaaaaa,5,[2,3,1,4],false) :=
  mkSlice (w := 1) n24_B n3_B n3_L (by decide +kernel)
def n24_Z : List SliceD := [(0xaaaaaaaa,5,[2,3,1,4],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[3,7,11,12,13,14,15,16,17,18,20,21,22,24,25,26],[0,1,2,4,5,6,8,9,10,19,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def n24_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 4 4 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2,3]
def n24_d5 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe5400]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)
def n25_T : Nat := 0x3cccf8883cccf888
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n25_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n25_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0xcccccccc,5,[0,4,2,3],false) :=
  mkSlice (w := 2) n25_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s3 : SliceProp true n25_R n25_T (0xf0f0f0f0,6,[0,3,1,4],false) :=
  mkSlice (w := 4) n25_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s4 : SliceProp true n25_R n25_T (0x55550000,4,[1,2,3],false) :=
  mkSlice (w := 16) n25_B n0_B n0_L (by decide +kernel)
def n25_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[0,4,2,3],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0x55550000,4,[1,2,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
  · exact n25_s3
  · exact n25_s4
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[3,7,11,12,13,14,15,18,19,22,23,26,27,28,29],[0,1,2,4,5,6,8,9,10,16,17,20,21,24,25,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def n25_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x40000000,0x80000000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,2,3,4,1]
def n25_d6 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6 : LevelN true n25_T 6 n25_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1249248db6db6d2492492492001000000008000]) n25_cfg (LevelN_nil true n25_T 5) rfl rfl (by decide +kernel)
def n25_x6 := toC16 n25_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len6 : 1 = n25_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 7 :=
  lowSearch n25_B n25_l6 (by decide +kernel)
def n26_T : Nat := 0x6aaac0006aaac0
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n26_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0x3030303,4,[0,3,4],false) :=
  mkSlice (w := 0) n26_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n26_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s3 : SliceProp true n26_R n26_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n26_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s4 : SliceProp true n26_R n26_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n26_B n22_B n22_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x3030303,4,[0,3,4],false),(0xcccccccc,7,[0,2,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
  · exact n26_s4
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(4,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(2,0,2)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,3)]),(2,[(3,2,3)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[6,7,9,11,13,15,17,19,21,22],[0,1,2,3,4,5,8,10,12,14,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000,0x20000,0x80000,0x200000,0x400000]
def n26_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 13 13 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [3,4,0,2,1,7,9,5,6,8,10,11,12]
def n26_d7 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7 : LevelN true n26_T 7 n26_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xc020b2230a39904223043440434334443182277061015131413]) n26_cfg (LevelN_nil true n26_T 6) rfl rfl (by decide +kernel)
def n26_x7 := toC16 n26_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len7 : 1 = n26_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 8 :=
  lowSearch n26_B n26_l7 (by decide +kernel)
def n27_T : Nat := 0x7aa07aa07aa07aa
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n27_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n27_B n6_B n6_L (by decide +kernel)
def n27_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n27_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,2,1,3]
def n27_d4 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xac24]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0x7f8888007f8888
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,19,23),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n28_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n28_B n20_B n20_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n28_s0
  · exact n28_s1
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(1,1,2)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,7,11,15,16,17,18,19,20,21,22],[0,1,2,4,5,6,8,9,10,12,13,14,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000]
def n28_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 7 7 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,3,4,5,6]
def n28_d5 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1ac25a208000]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x6a6a6a006a6a6a
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n29_B n22_B n22_L (by decide +kernel)
def n29_Z : List SliceD := [(0xff00ff00,5,[0,1,2,4],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,3,5,6,9,11,13,14,17,19,21,22],[0,2,4,7,8,10,12,15,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,32,64,0x200,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000]
def n29_QM : List Nat := [1,4,16,0x80,0x100,0x400,0x1000,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [1,0,2,3]
def n29_d5 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5 : LevelN true n29_T 5 n29_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55780]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)
def n30_T : Nat := 0x6868686868686868
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,32,64]
def n30_QM : List Nat := [1,2,4,16,0x80]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 31 3 5 32 0x421 0x7fff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := []
def n30_d1 := [[EN,II],[AU,EE],[ET,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l1 : LevelN true n30_T 1 n30_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n30_cfg (LevelN_nil true n30_T 0) rfl rfl (by decide +kernel)
def n30_x1 := toC16 n30_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len1 : 3 = n30_d1.length := by decide +kernel
def n30_d2 := [[FR,HF,KE],[EN,JC,KE],[FD,HF,KE],[AU,FR,HF],[EN,IO,KE],[DI,FR,HF],[EN,FR,II],[DI,FR,GG],[DI,FR,LL],[EN,II,JC],[EN,II,KE],[EN,II],[AU,EN,JC],[AH,FR,GG],[EN,EV,GG],[AL,FR,GO],[AL,FS,HF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2 : LevelN true n30_T 2 n30_d2 :=
  levelStep_fast (nl := 3) (nx := n30_x1) (hintWords 16 128 [0x53039b910a090]) n30_cfg n30_l1 n30_len1 rfl (by decide +kernel)
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 17 = n30_d2.length := by decide +kernel
def n30_d3 := [[EN,FR,HF,KE],[FR,HF,JC,KE],[AL,FR,HF,KE],[AL,EV,HF,KE],[EJ,FR,HF,KE],[FR,HF,IO,KE],[AK,FR,HF,KE],[BY,FR,HF,KE],[EN,FR,JC,KE],[EN,JC,KE],[EN,EV,HF,KE],[AL,FR,GG,HF],[AL,FR,HF,KW],[FD,HF,KE,LL],[FD,FR,HF,KE],[FD,HF,KE],[FR,HF,KE,LQ],[AU,FR,HF,JC],[AU,FR,HF,KE],[AU,FR,HF],[AH,FR,HF,KE],[FR,FS,HF,KE],[ES,FR,HF,KE],[AL,DW,FR,HF],[AL,AP,FR,HF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 17) (nx := n30_x2) (hintWords 128 73 [0x832069c1901a086460651b6462fa5397ac723c6c3c0121a39359054460b142664b0d6a3242a109000718081]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 25 = n30_d3.length := by decide +kernel
def n30_d4 := [[EN,FR,HF,KE],[FR,HF,JC,KE],[AL,FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 25) (nx := n30_x3) (hintWords 256 64 [0x180b7b170c031a0c6114470619037813121110737271251b574d5725093a08883c6f0a4e1c093a086b0669044d4e1b1c]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 3 = n30_d4.length := by decide +kernel
def n30_d5 := [[FR,HF,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 3) (nx := n30_x4) (hintWords 32 102 [0x8a1497088359420]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 1 = n30_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 :=
  lowSearch n30_B n30_l5 (by decide +kernel)
def n31_T : Nat := 0xff80ff80ff80ff8
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n13_B n13_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n31_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,1,2,3,4]
def n31_d4 := [[FR,HF,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)
def n32_T : Nat := 0x7f8f88807f8f888
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x11111111,6,[2,3,4],false) :=
  mkSlice (w := 0) n32_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n32_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n32_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n32_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n32_B n3_B n3_L (by decide +kernel)
def n32_Z : List SliceD := [(0x11111111,6,[2,3,4],false),(0xf0f0f0f,5,[0,3,4,1],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(4,[]),(2,[]),(0,[(0,1,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[3,7,11,12,13,14,15,19,20,21,22,23,24,25,26],[0,1,2,4,5,6,8,9,10,16,17,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n32_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 6 6 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,1,4,2,3,5]
def n32_d7 := [[FR,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7 : LevelN true n32_T 7 n32_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x26ac30c3086c04819086c0481908000000]) n32_cfg (LevelN_nil true n32_T 6) rfl rfl (by decide +kernel)
def n32_x7 := toC16 n32_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len7 : 1 = n32_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 :=
  lowSearch n32_B n32_l7 (by decide +kernel)
def n33_T : Nat := 0x1e443cec5a00f0a0
def n33_R : List Nat := [0,1,2,3,4,5]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,32,34),(2,1,5),(3,4,12),(4,5,21),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x555500005555,5,[1,2,3,5],false) :=
  mkSlice (w := 0) n33_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xf0f0f0f0f0f0f0f,5,[3,1,5,0,4],false) :=
  mkSlice (w := 0) n33_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f0f0f0f0f0f0f0,7,[3,1,5,0,4],false) :=
  mkSlice (w := 4) n33_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xff00ff00ff00ff00,6,[0,4,1,5,2],false) :=
  mkSlice (w := 8) n33_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0xffff0000ffff,7,[0,2,1,5,3],false) :=
  mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s5 : SliceProp true n33_R n33_T (0xffff0000ffff0000,8,[3,1,5,0,2],false) :=
  mkSlice (w := 16) n33_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s6 : SliceProp true n33_R n33_T (0x22222222,4,[3,2,4],false) :=
  mkSlice (w := 1) n33_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s7 : SliceProp true n33_R n33_T (0x444400004444,4,[5,2,3],false) :=
  mkSlice (w := 2) n33_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s8 : SliceProp true n33_R n33_T (0x8888888888888888,7,[3,5,4,2],false) :=
  mkSlice (w := 3) n33_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s9 : SliceProp true n33_R n33_T (0xa5a5a5a5a5a5a5a5,6,[1,5,3,4,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n33_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s10 : SliceProp true n33_R n33_T (0xa0a0a0a0a0a0a0a,4,[3,1,5,4],false) :=
  mkSlice (w := 1) n33_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s11 : SliceProp true n33_R n33_T (0x505000005050,4,[3,1,5],false) :=
  mkSlice (w := 4) n33_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s12 : SliceProp true n33_R n33_T (0x550000005500,4,[2,1,5],false) :=
  mkSlice (w := 8) n33_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s13 : SliceProp true n33_R n33_T (0xaa00aa00aa00aa00,5,[1,5,4,2],false) :=
  mkSlice (w := 9) n33_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s14 : SliceProp true n33_R n33_T (0xaaaa0000aaaa,5,[2,1,5,3],false) :=
  mkSlice (w := 1) n33_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s15 : SliceProp true n33_R n33_T (0x5555000055550000,5,[1,2,3,5],false) :=
  mkSlice (w := 16) n33_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s16 : SliceProp true n33_R n33_T (0x555500000000,4,[1,2,3],false) :=
  mkSlice (w := 32) n33_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s17 : SliceProp true n33_R n33_T (0xaaaaaaaa00000000,7,[3,1,4,2],false) :=
  mkSlice (w := 33) n33_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s18 : SliceProp true n33_R n33_T (0xc0c0c0c0c0c0c0c,4,[3,5,0,4],false) :=
  mkSlice (w := 2) n33_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s19 : SliceProp true n33_R n33_T (0x30303030,3,[3,0,4],false) :=
  mkSlice (w := 4) n33_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s20 : SliceProp true n33_R n33_T (0xc0c0c0c0c0c0c0c0,6,[3,5,0,4],false) :=
  mkSlice (w := 6) n33_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s21 : SliceProp true n33_R n33_T (0xcc00cc00cc00cc,4,[5,2,0,4],false) :=
  mkSlice (w := 2) n33_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s22 : SliceProp true n33_R n33_T (0x33003300,4,[2,0,4],false) :=
  mkSlice (w := 8) n33_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s23 : SliceProp true n33_R n33_T (0xcc00cc00cc00cc00,5,[0,4,5,2],false) :=
  mkSlice (w := 10) n33_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s24 : SliceProp true n33_R n33_T (0xcccc0000cccc,6,[0,5,2,3],false) :=
  mkSlice (w := 2) n33_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s25 : SliceProp true n33_R n33_T (0x33330000,4,[3,0,2],false) :=
  mkSlice (w := 16) n33_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s26 : SliceProp true n33_R n33_T (0xcccccccc00000000,4,[2,0,4,3],true) :=
  mkSlice (w := 34) n33_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s27 : SliceProp true n33_R n33_T (0xf00ff00ff00ff00f,6,[2,1,5,0,4],false) :=
  mkEqSlice (src := 2) (dst := 3) n33_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s28 : SliceProp true n33_R n33_T (0xf000f000f000f0,4,[1,5,0,4],false) :=
  mkSlice (w := 4) n33_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s29 : SliceProp true n33_R n33_T (0xf0f00000f0f0,5,[0,3,1,5],false) :=
  mkSlice (w := 4) n33_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s30 : SliceProp true n33_R n33_T (0xf0f00000f0f0000,4,[3,1,5,0],false) :=
  mkSlice (w := 16) n33_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s31 : SliceProp true n33_R n33_T (0xf0f00000f0f00000,5,[3,1,5,0],false) :=
  mkSlice (w := 20) n33_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s32 : SliceProp true n33_R n33_T (0xf0f0f0f00000000,4,[3,1,0,4],false) :=
  mkSlice (w := 32) n33_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s33 : SliceProp true n33_R n33_T (0xf0f0f0f000000000,6,[1,3,0,4],false) :=
  mkSlice (w := 36) n33_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s34 : SliceProp true n33_R n33_T (0xff0000ffff0000ff,8,[1,5,0,2,3],false) :=
  mkEqSlice (src := 3) (dst := 4) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s35 : SliceProp true n33_R n33_T (0xff000000ff000000,5,[1,5,0,2],false) :=
  mkSlice (w := 24) n33_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s36 : SliceProp true n33_R n33_T (0xff00ff00000000,4,[1,2,0,4],false) :=
  mkSlice (w := 32) n33_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s37 : SliceProp true n33_R n33_T (0xff00ff0000000000,5,[0,4,1,2],false) :=
  mkSlice (w := 40) n33_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s38 : SliceProp true n33_R n33_T (0xffff00000000,6,[0,1,2,3],false) :=
  mkSlice (w := 32) n33_B n14_B n14_L (by decide +kernel)
def n33_Z : List SliceD := [(0x555500005555,5,[1,2,3,5],false),(0xf0f0f0f0f0f0f0f,5,[3,1,5,0,4],false),(0xf0f0f0f0f0f0f0f0,7,[3,1,5,0,4],false),(0xff00ff00ff00ff00,6,[0,4,1,5,2],false),(0xffff0000ffff,7,[0,2,1,5,3],false),(0xffff0000ffff0000,8,[3,1,5,0,2],false),(0x22222222,4,[3,2,4],false),(0x444400004444,4,[5,2,3],false),(0x8888888888888888,7,[3,5,4,2],false),(0xa5a5a5a5a5a5a5a5,6,[1,5,3,4,0],false),(0xa0a0a0a0a0a0a0a,4,[3,1,5,4],false),(0x505000005050,4,[3,1,5],false),(0x550000005500,4,[2,1,5],false),(0xaa00aa00aa00aa00,5,[1,5,4,2],false),(0xaaaa0000aaaa,5,[2,1,5,3],false),(0x5555000055550000,5,[1,2,3,5],false),(0x555500000000,4,[1,2,3],false),(0xaaaaaaaa00000000,7,[3,1,4,2],false),(0xc0c0c0c0c0c0c0c,4,[3,5,0,4],false),(0x30303030,3,[3,0,4],false),(0xc0c0c0c0c0c0c0c0,6,[3,5,0,4],false),(0xcc00cc00cc00cc,4,[5,2,0,4],false),(0x33003300,4,[2,0,4],false),(0xcc00cc00cc00cc00,5,[0,4,5,2],false),(0xcccc0000cccc,6,[0,5,2,3],false),(0x33330000,4,[3,0,2],false),(0xcccccccc00000000,4,[2,0,4,3],true),(0xf00ff00ff00ff00f,6,[2,1,5,0,4],false),(0xf000f000f000f0,4,[1,5,0,4],false),(0xf0f00000f0f0,5,[0,3,1,5],false),(0xf0f00000f0f0000,4,[3,1,5,0],false),(0xf0f00000f0f00000,5,[3,1,5,0],false),(0xf0f0f0f00000000,4,[3,1,0,4],false),(0xf0f0f0f000000000,6,[1,3,0,4],false),(0xff0000ffff0000ff,8,[1,5,0,2,3],false),(0xff000000ff000000,5,[1,5,0,2],false),(0xff00ff00000000,4,[1,2,0,4],false),(0xff00ff0000000000,5,[0,4,1,2],false),(0xffff00000000,6,[0,1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
  · exact n33_s5
  · exact n33_s6
  · exact n33_s7
  · exact n33_s8
  · exact n33_s9
  · exact n33_s10
  · exact n33_s11
  · exact n33_s12
  · exact n33_s13
  · exact n33_s14
  · exact n33_s15
  · exact n33_s16
  · exact n33_s17
  · exact n33_s18
  · exact n33_s19
  · exact n33_s20
  · exact n33_s21
  · exact n33_s22
  · exact n33_s23
  · exact n33_s24
  · exact n33_s25
  · exact n33_s26
  · exact n33_s27
  · exact n33_s28
  · exact n33_s29
  · exact n33_s30
  · exact n33_s31
  · exact n33_s32
  · exact n33_s33
  · exact n33_s34
  · exact n33_s35
  · exact n33_s36
  · exact n33_s37
  · exact n33_s38
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,1,2)]),(10,[]),(18,[]),(26,[]),(3,[(0,2,3)]),(19,[]),(1,[]),(28,[]),(3,[]),(0,[]),(30,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(14,[]),(4,[]),(8,[]),(2,[]),(29,[]),(23,[]),(15,[]),(20,[]),(33,[]),(37,[]),(17,[]),(4,[(0,2,3)]),(0,[(0,0,3)]),(10,[(0,1,2)]),(14,[(0,1,2)]),(6,[]),(29,[(0,2,3)]),(30,[(0,1,2)]),(22,[]),(15,[(0,0,3)]),(28,[(0,0,1)]),(8,[(3,1,3),(2,0,4)]),(11,[(0,1,2)]),(8,[(3,1,3)]),(13,[(0,0,1)]),(3,[(0,2,3),(2,0,5)]),(4,[(0,2,3),(0,4,5)]),(35,[(0,0,1)]),(34,[(0,0,1)]),(2,[(0,1,2),(1,0,5)]),(12,[(0,1,2)]),(4,[(0,2,3),(2,4,5)]),(8,[(2,0,1)]),(5,[(0,1,2)]),(8,[(0,0,3)]),(8,[(0,0,3),(1,1,4)]),(27,[(0,1,2)]),(12,[]),(11,[]),(32,[]),(35,[]),(13,[]),(27,[]),(5,[]),(34,[]),(7,[]),(21,[]),(16,[]),(36,[]),(2,[(1,0,3)]),(23,[(0,0,1)]),(29,[(1,0,1)]),(3,[(0,0,1)]),(37,[(0,0,1)]),(29,[(0,2,3),(1,0,1)]),(3,[(0,2,3),(0,0,1)]),(22,[(0,1,2)]),(29,[(1,0,1),(0,2,3)]),(3,[(0,0,1),(0,2,3)]),(1,[(0,1,2),(0,3,4)]),(1,[(0,3,4),(0,1,2)]),(6,[(1,0,1)]),(18,[(0,2,3)]),(1,[(0,3,4)]),(32,[(0,2,3)]),(2,[(0,1,2),(1,0,3)]),(2,[(1,0,3),(0,1,2)]),(26,[(0,1,2)]),(29,[(2,0,1),(0,2,3)]),(20,[(3,0,2),(1,1,4)]),(2,[(3,0,3),(0,1,2)]),(20,[(2,0,2)]),(8,[(2,0,3)]),(17,[(2,0,3)]),(6,[(2,0,1)]),(33,[(2,1,2)]),(20,[(0,2,3)]),(29,[(0,2,3),(1,0,4)]),(33,[(0,2,3)]),(13,[(0,0,1),(3,2,4)]),(13,[(0,0,1),(1,2,4)]),(33,[(0,2,3),(2,0,4)]),(0,[(0,0,3),(0,1,2)]),(0,[(0,1,2),(0,0,3)]),(0,[(0,1,2)]),(25,[]),(5,[(0,1,2),(1,3,5)]),(35,[(0,0,1),(1,2,4)]),(8,[(1,1,3)]),(0,[(3,1,2),(0,0,3)]),(29,[(0,2,3),(2,0,4)]),(0,[(0,0,3),(3,1,2)]),(8,[(0,0,3),(1,1,3)]),(7,[(0,1,2)]),(17,[(0,0,3)]),(0,[(3,1,2)]),(2,[(0,1,2),(1,3,5)]),(8,[(1,1,3),(0,0,3)]),(15,[(3,1,2),(0,0,3)]),(20,[(3,1,2),(1,0,4)]),(2,[(0,1,2),(2,3,5)]),(15,[(0,0,3),(3,1,2)]),(31,[(0,1,2)]),(15,[(3,1,2)]),(31,[]),(15,[(0,0,3),(0,1,2)]),(9,[(0,0,1)]),(15,[(0,1,2),(0,0,3)]),(9,[]),(15,[(0,1,2)]),(8,[(3,0,3)]),(17,[(3,0,3)]),(0,[(2,1,2),(0,0,3)]),(15,[(2,1,2),(0,0,3)]),(0,[(2,1,2)]),(15,[(2,1,2)]),(29,[(2,0,1)]),(29,[(0,2,3),(2,0,1)]),(2,[(0,1,2),(3,0,3)]),(2,[(3,0,3)]),(3,[(0,0,1),(2,2,5)]),(37,[(0,0,1),(2,2,4)]),(20,[(0,2,3),(1,0,2)]),(33,[(0,2,3),(1,1,2)]),(20,[(1,0,2)]),(33,[(1,1,2)]),(24,[]),(17,[(2,1,2)]),(8,[(2,1,2)]),(5,[(0,1,2),(3,3,5)]),(13,[(2,0,2)]),(8,[(3,2,3)]),(17,[(3,2,3)]),(8,[(2,0,2)]),(17,[(2,0,2)]),(8,[(1,1,2)]),(8,[(3,1,3),(1,1,2)]),(4,[(0,2,3),(3,4,5)]),(8,[(1,1,2),(0,0,4)]),(14,[(0,1,2),(0,3,4)]),(8,[(1,1,2),(0,3,4)]),(8,[(1,1,2),(2,3,4)]),(8,[(1,1,2),(0,0,3)]),(5,[(0,1,2),(2,4,5)]),(5,[(0,1,2),(2,0,5)]),(8,[(0,0,3),(1,2,4)]),(5,[(0,1,2),(0,0,4)]),(5,[(0,0,4),(0,1,2)]),(17,[(0,0,3),(1,2,4)]),(5,[(0,0,4)]),(6,[(0,0,2)]),(8,[(0,0,3),(2,1,2)]),(8,[(2,1,2),(0,0,3)]),(24,[(0,2,3)]),(17,[(0,0,3),(2,1,2)]),(8,[(1,2,3)]),(8,[(1,2,3),(3,1,4)]),(14,[(0,1,2),(0,0,3)]),(8,[(0,0,3),(1,2,3)]),(8,[(1,2,3),(0,0,3)]),(8,[(1,2,3),(0,0,4)]),(14,[(0,0,3),(0,1,2)]),(0,[(0,0,3),(2,1,2)]),(14,[(0,1,2),(2,0,3)]),(14,[(2,0,3),(0,1,2)]),(14,[(0,0,3)]),(14,[(2,0,3)]),(8,[(2,0,2),(0,3,4)]),(17,[(2,0,2),(0,3,4)]),(8,[(3,2,3),(0,0,3)]),(17,[(3,2,3),(0,0,3)]),(8,[(1,0,2)]),(17,[(1,0,2)]),(8,[(1,0,2),(0,3,4)]),(17,[(1,0,2),(0,3,4)]),(4,[(0,2,3),(1,4,5)]),(8,[(2,0,1),(3,2,4)]),(8,[(2,0,1),(1,1,2)]),(8,[(1,1,2),(2,0,4)]),(8,[(0,0,3),(1,1,2)]),(27,[(0,3,4),(0,1,2)]),(8,[(1,1,3),(0,0,4)]),(8,[(3,1,3),(1,2,4)]),(8,[(2,0,3),(3,1,3)]),(8,[(2,0,1),(1,2,4)]),(20,[(3,0,2),(0,2,3)]),(33,[(3,1,2),(0,2,3)]),(22,[(2,1,2)]),(3,[(2,0,1),(0,2,3)]),(13,[(0,0,1),(2,2,4)]),(3,[(0,2,3),(2,0,1)]),(20,[(2,2,3)]),(33,[(2,2,3)]),(3,[(2,0,1)]),(23,[(2,0,1)]),(37,[(2,0,1)]),(17,[(0,0,1)]),(4,[(0,2,4),(0,2,3)]),(4,[(0,2,4)]),(4,[(2,2,4),(0,2,3)]),(33,[(2,1,3)]),(38,[]),(20,[(1,0,3)]),(33,[(0,0,3)]),(24,[(3,1,2)]),(20,[(2,0,1)]),(24,[(3,1,3)]),(33,[(3,0,1)]),(25,[(0,0,2)]),(8,[(2,0,1),(0,3,4)]),(8,[(3,1,3),(0,0,3)]),(24,[(3,1,2),(0,2,3)]),(23,[(2,0,2)]),(8,[(0,0,1)]),(20,[(1,0,1)]),(8,[(1,0,1)]),(8,[(1,0,1),(0,3,4)]),(24,[(2,2,3)]),(25,[(2,0,2)]),(3,[(0,2,3),(2,1,5)]),(35,[(0,0,1),(2,2,4)]),(34,[(3,3,4),(0,0,1)]),(8,[(2,0,3),(1,1,4)]),(5,[(2,0,4),(0,1,2)]),(5,[(0,1,2),(2,0,4)]),(4,[(2,2,3)]),(5,[(2,1,2),(0,0,4)]),(13,[(2,0,1)]),(3,[(2,2,3)]),(35,[(2,0,1)]),(12,[(2,1,2)]),(5,[(2,1,2)]),(20,[(3,0,2)]),(33,[(3,1,2)]),(33,[(2,0,1)]),(20,[(3,0,3)]),(38,[(0,2,3)]),(34,[(3,3,4)]),(33,[(3,1,3)]),(38,[(2,2,3)]),(5,[(2,0,4)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[4,3,2,1,2,3,4]],[5,7,12,13,14,15,25,27,28,30,34,35,37,38,39,42,43,44,45,50,54,57,58,59,60],[0,1,2,3,4,6,8,9,10,11,16,17,18,19,20,21,22,23,24,26,29,31,32,33,36,40,41,46,47,48,49,51,52,53,55,56,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [32,0x80,0x1000,0x2000,0x4000,0x8000,0x2000000,0x8000000,0x10000000,0x40000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x4000000000000,0x40000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000]
def n33_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x20000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x10000000000,0x20000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 255 255 549755813887 25 39 549755813888 0x1000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [26,34,5,27,0,29,30,4,9,3,38,31,18,1,2,8,7,28,6,44,32,36,19,11,21,33,16,41,10,55,0x74]
def n33_d3 := [[FA,FL,HD,KR],[FY,JA,JW,LT],[FL,HQ,JA,JW],[IH,JA,KS,LT],[FL,JA,JD,JW],[BK,IW,JA,KE],[IV,IW,JA,JW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 73 [94]) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 7 = n33_d3.length := by decide +kernel
def n33_d4 := [[EV,FL,GN,HD,KR],[EV,FL,HD,KR,LN],[AJ,EV,FL,HD,KR],[CU,EV,FL,HD,KR],[DM,FL,IT,KE,LT],[FL,HQ,IT,KE,LT],[IT,IW,KE,LT],[HQ,JA,KE,MH,MQ],[AV,CI,FR,LT,MQ],[FR,JA,JL,KE,LT],[JA,JD,KE,MH,MQ],[AV,BF,FR,LT,MQ],[FR,JA,JF,KE,LT],[JA,KE,KT,LT,MU],[JB,KE,KS,LT,MS],[FR,JA,KE,KN,LT],[FR,HD,IM,KE,KR],[FR,HQ,JA,KE,MG],[BN,FR,JA,KE,MG],[FR,JA,JD,KE,MG],[FR,JA,JE,KE,LT],[BJ,FR,IV,JA,KE],[FY,JA,KE,LT,MH],[FR,FY,IG,JA,LT],[FR,FY,JA,JH,LT],[FR,FX,JA,KE,LT],[FL,HQ,JA,KE,MH],[AV,CI,FL,FR,LT],[DW,GB,JA,KE,LT],[FR,GB,IV,JA,KE],[FL,FR,IV,KE,LG],[JA,JB,KE,KS,LT],[DZ,FR,JA,KE,LT],[FL,JA,JD,KE,MH],[AV,BF,FL,FR,LT],[IV,IW,JA,KE,MH],[FR,IV,JA,KE,KS],[FL,FR,IV,KE,LO],[JA,KE,KS,KT,LT],[BN,FR,HD,IW,KE],[FR,HD,IW,KE,LM],[FR,IW,KE,LG,LT],[FR,HV,IW,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 7) (nx := n33_x3) (hintWords 512 56 [0x46300b0c1058217a06511618e05012f090c10028868341a0d068582c2f178ca6525128c0ff]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 43 = n33_d4.length := by decide +kernel
def n33_d5_0 := [[FL,HD,JH,KE,MF],[FL,HG,KE,LT],[DO,FL,IK,KE,LT],[DO,EV,JA,KE,LT],[EV,FL,HD,KR],[FL,IT,JA,KE,LT],[DO,FL,IT,KE,LT],[DQ,FL,HD,IT,KE,LT],[FL,GF,IT,KE,LT],[CI,FL,IT,KE,LT],[FL,GP,IT,KE,LT],[DA,FL,IT,KE,LT],[FL,HD,IQ,IT,KE,LT],[FL,HD,IT,JH,KE,LT],[FL,HD,IT,JH,LT],[AW,FL,HD,IT,LT],[FL,HD,KE,LZ],[FL,HD,IK,KE,LT],[DM,EV,FL,HD,KE,LT],[EV,FL,HD,HQ,KE,LT],[FL,HD,IR,KE,LT],[EV,HD,IW,KE,LT],[EV,FL,HD,KE,LG,LT],[EV,FL,HD,JH,LG,LT],[AR,EV,FL,HD,JH,LT],[DM,FR,IT,KE,LT,MQ],[FR,HQ,IT,KE,LT,MQ],[CF,FL,HD,KE,LT],[CI,FL,HD,JS,LT],[R,JA,KE,MG],[FL,HH,JA,KE,LT],[R,CI,FL,HD,JH],[FL,HD,JH,JX,KE,LT],[FL,HD,JH,JX,KE],[R,FL,HD,JH,KE,LG],[DM,FR,JA,KE,LT,MQ],[FR,HQ,JA,KE,LT,MQ],[CI,FR,JA,JH,LT,MQ],[CI,FR,JA,KE,LT,MW],[CO,FR,JA,KE,LT,MQ],[FR,GK,JA,KE,LT,MQ],[E,FR,IG,JA,KE,LT],[E,FR,IV,JA,KE,LT],[E,FR,JA,JH,KE,LT],[AV,FR,HD,KE,LT,MQ],[FR,ID,JA,KE,LT,MQ],[BN,FR,JA,KE,LT,MQ],[FR,IG,JA,KE,LT,MW],[FR,JA,JD,KE,LT,MQ],[BF,FR,JA,JH,LT,MQ],[BF,FR,JA,KE,LT,MW],[BH,FR,JA,KE,LT,MQ],[FR,IV,JA,KE,LT,MR],[FR,IV,JA,JH,KE,MQ],[FR,IJ,JA,KE,LT,MQ],[AV,FR,JA,KE,LT,MQ],[FR,JA,JH,KE,LT,MU],[FR,FY,HD,JH,LT,MQ],[FR,FX,HD,KE,LT,MQ],[FR,HD,JE,KE,LT,MQ],[D,FL,HD,HQ,KE,LT],[FR,HD,KE,KS,LT,MS],[DZ,FR,HD,KE,LT,MQ],[D,FL,HD,KE,LG,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 43) (nx := n33_x4) (hintWords 512 56 [0x2e974381c0d068341a16074b65b0d068341d24120944824128a248289209424289288a4522914921a0d124341a28868a21a24128904a25128964a249108e47,0xe14494512886858510d18ca21a289460501803fcc06030180c26130984c26130180c06030984c26130180c0600f0b0342c0e068a2512f178341a0d074b62c,0x2d928a24a2d946084a25128a24a2496cb64a81928944a12128b65b2496c345128928345b16174ba1c0e068342c0e928941a0d144a25b16144584a25178a251,0x300b0582c1616c944628928944a25144905125074582c22944a251161443a51251289051289449451160b0585124120a25128928942c0e8b0581d0ec143a2c,0x24120945124144904a259449445229148a490d068921a0d14434510d120902c1619cce5b2d96cb65b2d8b0b65b2d96cb65b2d9209046230b0584a251289460,0x16178bc65318743b050e8b0582c25120944a25144582c0e8b09469231284d042540cd24a1316c584824128942c0e96cb61a25144341a0d068a21a0d120904a,0xd068341a0d068944a12090944825128a44a24890944a12144944825128a24a2489001040040c921d251a8944a23118944a25144582c2f178bc2c161788c5e,0x25120901b0d890481b0d948361b1206c48480d920a22428870a25112144a25128868bc510d118a21a28944a45e29178bc5e2f178485229090341a0d068341a,0x8380006770d070bc2184090ca1a0e178421a16090421e83890ee5e0d0860c1a0e068421a0e06ca41b0d920361b0d920361b23960361b2206c88472386c901b,0x512886c0a1f0dc348c1f0e06c36050207cc01a3b886190a10868bc033000d32600d194425e858843d0a121dcbc1a10c24341c0d084341c0d084341c]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_1 := [[DO,FR,IG,JA,KE,LT],[BF,DO,FR,JA,KE,LT],[DO,FR,IV,JA,KE,LT],[BI,DO,FR,JA,KE,LT],[DO,FR,JA,JH,KE,LT],[DO,FL,FR,FT,KE,LT],[DO,DU,FL,FR,KE,LT],[DO,FL,FR,FV,JH,LT],[DO,FL,FR,GA,JH,KE],[DO,FL,FR,KE,KN,LT],[CU,FL,FR,HD,KE,LT],[FL,FR,HD,HK,KE,LT],[CW,FL,FR,HD,JH,LT],[FR,HD,IW,KE,KV,LT],[CX,FL,FR,HD,KE,LT],[FL,FR,GP,HD,KE,KR],[DA,FL,FR,HD,KE,KR],[FL,FR,HD,KE,LN,LT],[FL,FR,GN,HD,KE,KR],[FL,FR,HD,KE,KR,LN],[AJ,FL,FR,HD,KE,KR],[CU,FL,FR,HD,KE,KR],[FL,FR,HD,HZ,KE,LT],[FL,FR,HD,JD,KE,LT],[DX,FR,HD,IW,KE,LT],[CI,FR,JA,KE,LT,MG],[FR,HD,IV,JA,KE,MG],[FR,IG,JA,KE,LT,MG],[BF,FR,JA,KE,LT,MG],[FR,IV,JA,KE,MG],[FR,IW,JA,KE,LT],[FL,FR,HD,HQ,KE,MG],[FL,FR,HD,HU,KE,LT],[FL,FR,HD,KE,LH,LT],[BI,FL,FR,HD,IV,KE],[BM,FL,FR,HD,KE,LT],[DM,EB,FL,FR,HD,KE],[DS,FL,FR,HD,KE,LT],[EB,FL,FR,HD,HQ,KE],[DM,FL,FR,JA,KE,LT],[FR,FY,HD,JA,KE,LT],[CI,FR,FY,JA,KE,LT],[FR,FY,JA,KE,LT],[CB,FL,FR,JA,KE,LT],[FL,FR,HQ,JA,KE,LT],[CI,FL,FR,IG,JA,LT],[CI,FL,FR,JA,JH,LT],[CO,FL,FR,JA,KE,LT],[DA,FL,FR,HD,IV,KE],[FR,GB,JA,KE,LT],[FL,FR,GK,JA,KE,LT],[DA,FL,FR,IV,JA,KE],[BN,FL,FR,HD,KE,LT],[FR,HD,IV,IW,KE,LT],[FL,FR,HD,IV,JH,KE],[FR,HD,JA,KE,KS,LT],[FL,FR,JA,KE,LG,LT],[FL,FR,HD,KE,LO,LT],[AV,FL,FR,HD,KE,LT],[BF,FL,FR,IG,JA,LT],[FL,FR,ID,JA,KE,LT],[BN,FL,FR,JA,KE,LT],[BF,FR,FY,JA,KE,LT],[BE,FL,FR,JA,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_1 : LevelN true n33_T 5 n33_d5_1 :=
  levelStep_fast (nl := 43) (nx := n33_x4) (hintWords 512 56 [0xd178365e16090c01a0d868341b0d0721c1e16180ba2430074b01a0e068382416068385e0ec38485128868385e520b0341c2f178342c0f144a2510f0683824,0xd444bc240d070342c2f078485e88178381a16078bc650d86836510dc08c0ab808b03c605598157007f981566087878a21b16078c0ab0f0b0c0ab30120941a,0xd868361a0d868361b4c944361f0d86c35102f178341a2f178bc5e2f0b0ca5e32868bc1a2f4503c1e2f178bc5e2f0b0ca5e0d194345e0d07849132f448bc1c,0x4c870351a12078bc608b86a2d190d072201a89868341c0d4603d170f458bc5e0d06849150f078a2512886834240d144a2510d868a25128918341c0d118341b,0xd07435168d06c341f0d878a21b8e86ca2518f86c3a24124783d1d16264c05e2f290ca5e0d06c34998e070342c8e068341a0d0b0591b16144a22c0d118341b,0x68391828c58345128c44341c0d118341c]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_2 := [[FL,FR,JA,JD,KE,LT],[BF,FL,FR,JA,JH,LT],[FR,IV,IW,JA,KE,LT],[BH,FL,FR,JA,KE,LT],[BI,FL,FR,IV,JA,KE],[FL,FR,IV,JA,JH,KE],[BI,FR,GB,JA,KE,LT],[FL,FR,IJ,JA,KE,LT],[FR,JA,JH,KE,KS,LT],[FR,JA,KE,KS,LT],[FL,FR,JA,KE,LO,LT],[AV,FL,FR,JA,KE,LT],[DU,FL,FR,HD,KE,LT],[FL,FR,GA,HD,JH,KE],[CB,DO,FL,FR,KE,LT],[DO,FL,FR,HQ,KE,LT],[CI,DO,FL,FR,JH,LT],[FL,FR,HD,KE,KN,LT],[DO,FL,FR,KE,LG,LT],[FL,HD,JN,KE,LT],[FL,HD,JN,LT],[BS,FL,HD,HQ,KE,LT],[BS,CI,FL,HD,JH,LT],[FL,HD,JH,KE,KI,LT],[FL,FR,HD,IL,KE,LT],[FL,FR,HD,KB,LK,LT],[FL,FR,HD,KE,KY,MM],[DA,FL,FR,HD,KE,KY],[FL,FR,FW,HD,KE,LT],[FL,FR,FY,HD,JH,LT],[CI,FL,HD,KE,LZ],[BO,FL,HD,HQ,KE,LT],[FL,FR,FX,HD,KE,LT],[FL,FR,HD,JE,KE,LT],[BP,FL,HD,HQ,KE,LT],[FL,FR,HD,HQ,KE,MM],[DA,FL,FR,HD,HQ,KE],[FR,HD,IE,IW,KE,LT],[FR,HD,IW,KE,LP,LT],[AT,FR,HD,IW,KE,LT],[BG,FR,HD,IW,KE,LT],[BI,FR,HD,IW,KE,LT],[FR,HD,IW,JH,KE,LT],[AW,FR,HD,IW,KE,LT],[FL,FR,FZ,HD,KE,LT],[AW,CO,FL,FR,HD,LT],[FL,FR,GP,KE,LG,LT],[FL,FR,GP,HV,KE,LT],[DA,FL,FR,KE,LG,LT],[DA,FL,FR,HV,KE,LT],[FL,FR,HD,IP,KE,LT],[CV,FL,FR,HD,KE,LT],[AN,FL,HD,KE,LG,LT],[AN,AR,FL,HD,KE,LT],[FL,HD,HO,KE,LT],[DZ,FL,FR,HD,KE,LT],[FL,HD,IU,KE,LT],[D,FR,HD,KB,LK,LT],[D,FR,HD,KE,KY,MM],[D,DA,FR,HD,KE,KY],[D,FR,HD,HQ,KE,LU],[D,FR,HD,HQ,KE,LS],[D,FR,HD,HQ,KE,MM],[D,DA,FR,HD,HQ,KE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_2 : LevelN true n33_T 5 n33_d5_2 :=
  levelStep_fast (nl := 43) (nx := n33_x4) (hintWords 512 56 [0x300b0c0240d494341e30078c0248f1803c1a120b049250e06a381a1611a481e16264c12330069331c0e068bc5e0d488ca5e908903c5e3045e401a0e4483513,0x25128a24530124c02424924481d12068381a0d06e1c242e980b01a0e068381e16180361a0dc84bc1a0e074341e92144a31f0d180341e0f07859230e8744824,0x2c1443a260e928b05113308904a24120944824120904a0e8749445229148a6022924c02c248743a6116074c2c224128944825128944a24120944a251283a1d,0x16178361b0d86c361f0dc4c341f0dc6094692309a082425128a24a25090a24625120944a25144941a248909248121822e1a0d06c3624288b034a40d06c364a,0xd868a21b0d86ca21b2886c361a0d920941a0d86e52469419c904a0d178b02c0eca4585e0eca08c2c161788c2c16178bc650e8a0585e2f49cbc2c931783a28,0x361b0d86c8c1b12120364a25144a21a28868a31f0d06836480d928941b0d86ca21a]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5_3 := [[FR,GT,HD,JH,KE,LT],[AW,FR,GT,HD,KE,LT],[D,AW,CO,FR,HD,LT],[D,FR,GP,KE,LG,LT],[D,FR,GP,HV,KE,LT],[D,DA,FR,KE,LG,LT],[D,DA,FR,HV,KE,LT],[FR,HQ,KE,LG,MQ],[FR,HD,HT,KE,MQ],[CS,FR,HD,JH,MQ],[CM,FR,KE,LG,LT,MQ],[DL,FR,KE,LG,LT,MQ],[DL,FR,KE,LT,MQ],[FO,HD,KE,LG,LT,MQ],[FR,HD,KE,LC,LT,MQ],[FQ,HD,JH,LG,LT,MQ],[DF,FR,JH,LG,LT,MQ],[FN,HD,KE,LG,LT,MQ],[FM,HD,KE,LG,LT,MQ],[FR,HD,KE,LD,LT,MU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_3 : LevelN true n33_T 5 n33_d5_3 :=
  levelStep_fast (nl := 43) (nx := n33_x4) (hintWords 128 73 [0x51a26cd9b366c0000a7cf9f3e78f9f0b80d9b366cd9b]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := ((n33_d5_0 ++ n33_d5_1) ++ (n33_d5_2 ++ n33_d5_3))
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := (LevelN_append (LevelN_append n33_l5_0 n33_l5_1) (LevelN_append n33_l5_2 n33_l5_3))
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 212 = n33_d5.length := by decide +kernel
def n33_d6_0 := [[CB,FR,HD,KE,LT,MQ],[FR,HD,HQ,KE,LT,MQ],[CI,FR,HD,JH,LT,MQ],[BX,HD,KE,LT,MQ],[CO,FR,HD,KE,LT,MQ],[FR,HD,KB,KE,LT,MQ],[FR,HD,JR,KE,LT,MQ],[FR,HD,JR,LT,MQ],[FR,HD,JH,KE,LG,LT,MQ],[FR,HD,KE,LG,LT,MQ],[FR,HD,IS,KE,LT,MQ],[FL,HD,KE,LT,MF],[FL,HF,JH,KE,MF,MX],[FR,HD,JH,KE,MF,MQ],[FR,GY,KE,LT,MQ],[Q,FL,HD,KE,LT],[FR,HG,KE,LT,MQ],[BL,FR,HD,KE,LT,MQ],[ED,FR,GF,HD,KE,LT,MQ],[CI,ED,FR,HD,KE,LT,MQ],[ED,FR,GP,HD,KE,MQ],[ED,FR,HD,JH,KE,MQ],[FL,HD,IT,KE,LT,MQ],[DO,EV,FL,KE,LT],[EV,FL,HD,KV,LT],[EV,FL,HF,KR,MX],[DX,EV,FL,HD,LT],[EV,FL,HD,IT,KE,LT],[FL,HD,IT,KE,LT],[BO,FL,HD,KE,LT],[DT,EV,FL,HD,KE,LT],[EV,FL,HD,JA,KE,LT],[EV,FL,JA,KE,LT],[DO,EV,FL,HD,KE,LT],[EV,FL,GF,HD,KE,LT],[CI,EV,FL,HD,KE,LT],[EV,FL,GP,HD,KE,LT],[DA,EV,FL,HD,KE,LT],[EV,FL,HD,JH,KE,LT],[EV,FL,HD,JH,LT],[AW,EV,FL,HD,LT],[FR,GF,IT,KE,LT,MQ],[CI,FR,IT,KE,LT,MQ],[FR,GP,IT,KE,LT,MQ],[DA,FR,IT,KE,LT,MQ],[FR,HD,IQ,IT,KE,LT,MQ],[FR,HD,IQ,KE,LT,MQ],[FR,HD,IT,JH,KE,LT,MQ],[FR,HD,IT,JH,LT,MQ],[AW,FR,HD,IT,LT,MQ],[FR,HD,KE,LZ,MQ],[FR,HD,IC,KE,MQ],[CI,DT,FR,KE,LT,MQ],[DM,EV,FR,HD,KE,LT,MQ],[EV,FR,HD,HQ,KE,LT,MQ],[FR,HD,IR,KE,LT,MQ],[EV,FR,HD,KE,LG,LT,MQ],[EV,FR,HD,JH,LG,LT,MQ],[AR,EV,FR,HD,JH,LT,MQ],[CT,FR,HD,KE,LT,MQ],[FR,HD,HL,KE,LT,MQ],[FR,HD,HN,JH,LT,MQ],[FR,HD,HM,KE,LT,MQ],[AL,FR,HD,JH,LG,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 :=
  levelStep_fast (nl := 212) (nx := n33_x5) (hintZip n33_h 2003 (hintWords 32 102 [0x21080401045f088211000000001ffc20084020004b588841108318c645908721087210241908400561210810912948921ffc631806118d64590242112419064,0x8350c4b22c822088b22c8120884210422104920c6418c8418c84590eb22c8121c84211240a48318c8418c81204831848120481210812248320c9f0fc2100401,0x139827302569024490902922d29090842000348c09025690244908489224242109ff8d2301022210875aceb22c822089b5ac4711c441088352c6a50ce339063,0x8300c4b59c84211672109f20c7f58c6319064ffffffffffffffffffffffffffffffffffffebfafffffffffffffffffffffffffffffffcfffffff3fffffffc1f,0x3e00006719c8319069183fffffffffffffffffffffff801f00000003fffd7fffffffffffffffff07fe75aceb22c82208805ac4711c441088302c6000ce339063,0x16121081210e408c610e56121141ffc20084294848900424105412088421033225339812b48524484894806349d6b3ac8b21ce439c895a4093a4e4fa48018163,0x26600000000000000004c00880000000004cb3298c6303e00001f00019c8019c83f3fe5795fc1ffad7f5e72bf82735ad6b000000008122c84207e418c6420c84,0x3e0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe6318c6fccc69ce73318c600000300000000000000044000000000000318c6,0x1f07c1ffffff07cbfffc159cd4a9fcc6fce7ffffe0000000001304c050140507fe0f800004e73980000000000000f83e0f83e007c00f98df34fe6f9be0303e0,0x26a517e637fff00000f80b5ffff3ffcbf2fffff800007c00f801f07c0007ffff801f283ff07c00f801fffe7ffffff9ffff8ffffd7fff2ffe5ffffff9400fcc13,0x3e000000980110000007c0000000000d39a953f98df9ce73318c600013000a0f94000001388000fffff07c00f83ff00000ace65ffc00000132801f2fc00,0x3ff318df01bfffffffffcbff83ffd7ffff98d399665318c600000f940004e2000000f94000026a517e637c000141f003e02fcc631a669ce73318c60001300000,0x2732a945997e637d4a9ccb3280a0f96609ffff9a9452fcb3280bff967fdccdff9bfff98c6ffffffffffffcdffabfff9be0f9bff8ffff07fe6fffff37feafffe6,0x27ffcfffdfe7ff98dff98df37ffff98dff97fffffff37fe037cc6ffffffffffffffafffffffcd39a8aa2ce739ffea54ffffcf73297e637d4a04e6007e73fcfff,0x3eb18c9352a6637cc6f98df31bf5fffeafd6bffd7ff37cdffccc6318c6f98c637d46318c69a953fffff9ffeaffe7ffce7f9cff39fe73ffff357e3ffff5f9fff3,0x614a4e9217e02ce674a5339fe734aca9210e94a4804ce6939d255e5654a484994a5fcca0280a0f908921063fac645fc8421d2421064213e42108bf9084a9063,0xe418c8348c1ff9cfffce7fffebffd43fffe7fffffffffff5ace7a516b9cc8421273fce7ffcfe1fffff0909449084213e02802b0a52408489490490ce6308221,0x3e5ffc81510632108b11084190440902400561204244ad20205244fd2118163000831906018469180eb59d64590e721ce44ad2049d2727d2400c0b1fc0000ce3,0x63204244a5224867318c610442308c601ac61190632246318c84f949f27c94a109f291249cc0b581243848109082488a5fcca108c218946027fe1a048a20be4,0x308c6118c2308c23090632246308c6318c6488c63ffc4358ce318c63ffc631846318c8318c6300561]) (hintWords 512 56 [0x261209048241209048241209048241209048243fc90462412090482412090482411890462391c8c45229148a45229148a452291088311889c4e271389c4623,0x25120904824128a452251148a4522924924824120904a24120904a801189048251148a492292496ff211349c4d211349a4d26131fe4e261309a41271348241,0x2d168b45a31188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46281c0a025b28944904828944b0582c14e0048241289048,0x2894613082896ca3072896cb66383144c85182946085125128944a25128a24a25128944a25124924a25128944a25128945c2e170b85a2d168b45a81970b45a,0x28928c85125146085124924924925128944a331a0946825144a24a34144944924944a2482543c904a25198a24924c38b65b86c30a2482414616512d944cd0a,0x25126244a25128944a24924944a25128944a25128944a88928944a251289249249288c4a25128950725128944a25128944981414944a254409502321289502,0x2498092492492894ff24128944a25120944a25128944a861248a4528c28a24a251288c462512895142411891092544c944a25128944925118944a2512a1051,0x2419c906733c38ce673399cce693492a2f1625180c06030124c04930984904a241289448250c0944a25434946024980924a25128944a25128944a8a928c060,0x3545a2b1334c4a33118c1a4b071879c0e0703819cce5b8716cce67339b8dc6e371b8c060371ba1a60301bcc060301ba190b85424dd088c9ba31073399cce67,0x60301dcef17])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6_1 := [[AL,AR,FR,HD,JH,LT,MQ],[FR,HD,IF,KE,LT,MQ],[FR,FU,HD,KE,LT,MQ],[CI,FE,FR,HD,JH,LT,MQ],[CI,FE,FR,HD,JH,MQ],[FE,FR,HD,KE,LG,LT,MQ],[FE,FR,HD,JH,KE,LG,MQ],[AR,FE,FR,HD,JH,KE,MQ],[FL,HD,JS,KE,LT],[CF,FR,HD,KE,LT,MQ],[CI,FR,HD,JS,LT,MQ],[FL,HD,HH,KE,LT,MQ],[R,HD,JA,KE,LT,MQ],[R,JA,KE,LT,MQ],[R,DO,FL,KE,LT],[R,FL,HD,KE,MG],[R,EB,FL,HD,KE],[FL,HD,HH,KE,LT],[N,FL,HD,KE,LT],[R,FL,HD,JA,KE,LT],[R,FL,JA,KE,LT],[R,CI,FL,HD,KE,LT],[R,FL,HD,JH,KE,LT],[R,FL,HD,JH,KE],[R,AA,FL,HD,KE],[FL,HF,JH,JX,KE,LT,MX],[FL,HF,JH,JX,KE,MX],[FR,HD,JT,LT,MQ],[CK,FR,HD,KE,LT,MQ],[CL,FR,HD,KE,LT,MQ],[R,CI,FR,HD,JH,MQ],[FR,HD,JH,JX,KE,LT,MQ],[FR,HD,JH,JX,KE,MQ],[R,FR,HD,JH,KE,LG,MQ],[DO,FR,FV,KE,LT,MQ],[DO,FR,JH,KE,LT,MQ],[DV,FR,HD,KE,LT,MQ],[BF,FR,HD,KE,LT,MQ],[DX,FR,GP,HD,KE,LT,MQ],[DA,DX,FR,HD,KE,LT,MQ],[DX,FR,HD,JH,LT,MQ],[FR,HD,JV,KE,LT,MQ],[BI,FR,HD,KE,LT,MQ],[EB,FR,GF,HD,KE,LT,MQ],[CI,EB,FR,HD,KE,LT,MQ],[FR,GF,JA,KE,LT,MQ],[CI,FR,JA,KE,LT,MQ],[FR,GP,JA,KE,LT,MQ],[DA,FR,JA,KE,LT,MQ],[FR,HD,IG,JA,KE,LT,MQ],[FR,HD,IG,KE,LT,MQ],[FR,HD,IV,JA,KE,LT,MQ],[FR,HD,IV,KE,LT,MQ],[FR,HD,JA,JH,KE,LT,MQ],[FR,IG,JA,KE,LT,MQ],[BF,FR,JA,KE,LT,MQ],[FR,IV,JA,KE,LT,MQ],[BI,FR,JA,KE,LT,MQ],[FR,JA,JH,KE,LT,MQ],[FR,FV,HD,KE,LT,MQ],[CI,DO,FR,KE,LT,MQ],[FR,HD,IN,KE,LT,MQ],[DM,FL,FR,HD,KE,LT,MQ],[FR,FY,HD,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_1 : LevelN true n33_T 6 n33_d6_1 :=
  levelStep_fast (nl := 212) (nx := n33_x5) (hintZip n33_h 1908 (hintWords 32 102 [0x15a806310c2308c7f085494846318c63318631d47f18c2318c6350ea339c8a110445916409044210444906320c83191645902439084224814906320c6418c23,0x1108221063fac64590e421c84f906421063fac6b22c8121c842248320c9fffffffffffffffffffffffffffd7ffffeb5afebff82bf057ffafc1eafeb5,0x3e0c800007ffffd7ffa800000011000000000000019fd4190000108320c8000fffffafff5000008800000000fe7e006720fe5795fc1ffad7f06720f83ffad7ff,0x3ffafc1f0000000000ffc0007fffffffffffffffffffffffffebffd6a0000000000004fff2d7ff283e088015000000000000000003e000000c80000001fffff5,0x3ffffffff97ffaffffffffff97f52d7e5ffff3ffc150541ffffff07cbfffc15ffea00000000000056bffd6b39ce7fffc1f07c1f07c1f07e2007ffffd7ffffff5,0x2b3ffe75ffeb3ffe75ffea00001ff80a0f940000220a801ffffff07c00f83ff00000003ffffffffffe5f97ffffc0000000f83e0ffff5fffffffffffffe0ffebf,0x3ff5d6a3ffc7f2fcb5ad6bffffe52ffe0ad4031fff5affff5d7ffafebfffff5ffeb59fff3afff500000ffc000000007c00880150000000000f80000000000015,0x3fffffff1ffff1ffe3f8ff5f8c7ff8ea3fd7e3a8ff5a8eb5fd6bf1fffff8ff5ad7f5ffffffffff1fffffffffffffffd7e5f96bfffeb5a82a0ad463ffffffffff,0x1641104402d62388e220844181630006719c831906018bedfb5adfb7fffffff6ffedfb7fffb7edfffff1ffe31ffe3ad7f5afebf1fc7f1ffe3afc7f1ffff1ffff,0x6720c2439fe118c63fd47518fe31fc63198c3a8ea338c6318855a8c621096b004e321021209291048300884110831ac8b20482210871108921064190eb59d64,0x3ffffc5f30819c804237ea6fffff8822035293a1a82a0ab4150591005f1504229a221004210842108421fc63f8ffff8ce318fe319c63ffc631ffe318c6318ea3,0x164210c418c6320c8421024210e4210e4210c3228893100b00d4121886210831816422c84090e421124190645848418c631900b2116420484208892006420c84,0x3fff9529318a6a9620880c3585412088150c819916108533f84200252b48c29224244a40048c694ad645908722c8b2048439c84210862092418c63190831916b,0x13f499274a5294a4004a6314a7ff2fce7003f9ce4a04a7e6317e52ffff880a08962037cdf4a4294a6a6afc094e7294fd3f499204a5294a4098a4df2982106720,0x21224214a422005219fc210fc61044230fd29064ff4a53f4ffe08ac8b204872108421124204044906320c6419121fa529324dffa5274a533fffe002539ca53f,0x23f880df37d2932529a9abf00129ce529fa7e9325290262937fe6498c906720fffff4a4c6a9abf88220303233848127d24ffcc92a4b504421084010e5610a524,0xdff9a7ff993f4fea6affffffff105411fc41ffa53f4a533fffe002539ca53f4fd264a520025318a53ffcffffa7ff4801fce73f0253f31bfffcffffffff883e0,0x2408485318c930406488a6a956b22c60150a610821108591005f150421444010844208845916409044210022112420c6418c86f9bffffcdf3180036739f80c6,0x18c5f108421906b0004138824084801092910aa65ac42591630081f0d0bf0672004401a04df18c641ac00304e7]) (hintWords 512 56 [0x2f178ca522912090512892090512892090482446ca91a41920944824129064825120904a241209446241208d1b25148a44a8d1289445229250649249245677,0x241209048241209048291488a458e1189048241209048241209048241209048229148a4522914a45d29174ba52291188c5232978a46532978bc6529148ca65,0x23120a245229448a51241208c512412090518d144a24623144904824144a25124120a245229188c51321448c518e944a452291488a45229209048241209048,0x24148bc522f178a4528e1788c6424120a4522f178a452231788c4828920c851241463a5124120904828920a248289448a4522914a251241209048289209051,0x24120c04530114a448241209048241489048231209046231188c452298094482412890568f92090468f118a4522312090462914a364a25144a31a25120904a,0x20904824120904844d2110a3e52291f8a47e3f1209048229148a48241209048241209045229148a4824120904824478a45223484c05230184c2482420c9120,0x328a24e5e2f0a051264b8a0ca6592c912d232f11a445e2f0b4c0603b9dcba5d30180c0602e952427730180ee502c480891f8f1dca842449091088902251088,0x2f178bc2d3299451352f17a692914178bc5e99cca585e2f0a132654c19532654c4c6609b9797a5d2896978bd2c4d4ae55241426451292f0a131282f1785a65,0x13831c888c5d30178c0773b97a6e5e954d2613696194c06530180c09c])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6_2 := [[CB,FL,FR,HD,KE,LT,MQ],[FL,FR,HD,HQ,KE,LT,MQ],[CI,FL,FR,HD,JH,LT,MQ],[FR,HD,IW,KE,LT,MQ],[CO,FL,FR,HD,KE,LT,MQ],[FL,FR,GK,HD,KE,LT,MQ],[FR,HD,JH,KE,KS,LT,MQ],[FR,HD,KE,KS,LT,MQ],[FL,FR,HD,KE,LG,LT,MQ],[DO,FR,JA,KE,LT],[DO,FL,FP,KE,LT],[DO,FL,FR,FV,KE,LT],[DO,FL,FR,GA,KE,LT],[DO,FL,FR,JH,KE,LT],[CW,FL,FR,HD,KE,LT],[FL,FR,GP,HD,KE,KV,LT],[DA,FL,FR,HD,KE,KV,LT],[FL,FR,HD,JH,KV,LT],[FL,FR,HD,KE,KR,LT],[FL,FR,HD,KE,KR],[AD,FL,FR,HD,KE],[DV,FL,FR,HD,KE,LT],[BF,FL,FR,HD,KE,LT],[DX,FL,FR,GP,HD,KE,LT],[DA,DX,FL,FR,HD,KE,LT],[DX,FL,FR,HD,JH,LT],[FR,HD,JA,KE,LT,MG],[FR,JA,KE,LT,MG],[CI,FL,FR,HD,KE,LT,MG],[DC,FL,FR,HD,KE,LT],[FL,FR,HD,JV,KE,LT],[BI,FL,FR,HD,KE,LT],[EB,FL,FR,GF,HD,KE,LT],[CI,EB,FL,FR,HD,KE,LT],[BS,FL,HD,JA,KE,LT],[BS,FL,JA,KE,LT],[FL,FR,GF,JA,KE,LT],[CI,FL,FR,HD,JA,KE,LT],[CI,FL,FR,JA,KE,LT],[FL,FR,GP,JA,KE,LT],[DA,FL,FR,HD,JA,KE,LT],[DA,FL,FR,JA,KE,LT],[FL,FR,HD,IG,JA,KE,LT],[FL,FR,HD,IG,KE,LT],[BF,FL,FR,HD,JA,KE,LT],[FL,FR,HD,IV,JA,KE,LT],[FL,FR,HD,IV,KE,LT],[BI,FL,FR,HD,JA,KE,LT],[FL,FR,HD,JA,JH,KE,LT],[FL,FR,IG,JA,KE,LT],[BF,FL,FR,JA,KE,LT],[FL,FR,IV,JA,KE,LT],[BI,FL,FR,JA,KE,LT],[FL,FR,JA,JH,KE,LT],[FL,FR,FV,HD,KE,LT],[FL,FR,GA,HD,KE,LT],[BS,DO,FL,KE,LT],[CI,DO,FL,FR,KE,LT],[DA,DO,FL,FR,KE,LT],[DO,FL,FR,HD,JH,KE,LT],[FL,HD,HY,KE,LT],[FL,HD,KE,LT,MB],[BS,CI,FL,HD,KE,LT],[BS,DA,FL,HD,KE,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_2 : LevelN true n33_T 6 n33_d6_2 :=
  levelStep_fast (nl := 212) (nx := n33_x5) (hintZip n33_h 2157 (hintWords 32 102 [0x3f3fffffffc7f0972b2801f49ce120424f94bfffd3f103e917fff2ffffffcb31fd7128c05298cba98d4f8fea593e0ce41ff8221a041f08beba2403c8c11013e4,0x22588000ce41f047e948289fcfe61906b000c13fce60986331824090df48922a9bff22c605fd7fafcc33846408c6602c03c8d6b5d3e40848b17c03c8d6b09024,0xc6318a6314a62febfa80002800500000000000000000000294a52ffe50441f0140699bff9cfff31bf1f80b1016208fc11f800588005f97e5294c628000f80a0,0x27f37e66fc415047f107fe631806054df9fcdf2fcb5f9bf3ffcbf31bf32967104c112c41fffc1f017ff2fcbff94bf29bfffffe62d4a6344b104415018c601805,0xd3f9ab5fcfe6fccdf0541f057fff8c60018de32bea9cfe637c1157fe63155398220f9be6357e637fe6378dffffe30006630223f8c00f806601be6318c6fd6bf,0xc631bf5fffff37fffffcdfffebffffe6f9be6f9be637cc6ff8df318c63180300ff39ffe5f97f5afff3ffc60a823f180df99bf5f9be6f8fe6018de32be6f98c6,0x3e300fe618c75a8c63f8e7f1d47ff98c3598631947f180631c46319866318c6fffe6ffebf57fe6f9be637cc6ff8df51be637d5f57ffffffffffcdff98c6fffff,0x1f9fc1f0467307ff101875a8c6300c631d47ff8c03198c358c7f18c6018c661ff63f987356c03198c398060f98661ab6618c751ffff198c35fc7f18c6618e23,0x3e3ffe2000006f9be637cc6fffffffffffffffffcc6fc7e007e20047ff003f1003f1046608fc1f8800031bff2fcbffffffffffff97fffffe637c00f83e0ffc1f,0x26388fe0ffc63f8cc3183e318c6330cbf1d7e318fe39fc6300c7118c751ffe330c06198c35fffffaa7ffffeadabff50cc61ffe004c711a800ffc0619963affe3,0x1ff8000ffd5f9ffffafcbf2ffff2ffe09fc05f83e0f83e52fc1ffc7fffc7ffffca0f9ab51fd5107c731fd550447f98ea3ffe73fcffffffff9ffff198c3fcc00,0x3e6f80c32fc7ff940330cdff83e637fff298a6354a6354b1014112c406f94c60180537ebfafe7f9ffffa8000980000000500000fcc1fa83e007c1f07e20ffc00,0x3ffffc0af97ffffca0ffc1f0441ffffe5f98c5f96652ce65880a089620ffcbff83e0f97e02fcdf318dfafcc6ffcdf29aa6fffff31400318c600231fc400f80c6,0xc6fffff1fc6318c6330c6600c03a8fff1806388c63a8c66180c33186b198df300c032c608d7fffcfff9cff3fffff2fe7ff97e637c0057fff000138c63f0001f,0x2b304563afcc0ffe7fffffffffe08fe7fffc6630ffffcc1ff83e057e7f9fff3182608fc609ffffffffff97ff07ff3ffe7ffcc1f07ff3f8233ffc05f987f1ffff,0x3ffffc1f07fff04fe6f98c6fd7e637fe6ffcd537ffff9be630231fc400ffcdff98c6fffff37cc6afcc6afe20a823f880df31be6300c0a995f1987ff8fe6f97e5,0x266fc415047f1057e637fff318c0303ff303e6a9bf3ffe73fcffffffff9fffff98dfffc009c631f83fffcfffffe7fffcc6fffff9fe7ffce7f882608fe20fffff,0xa33186007d5ff82652cca51826089460ffffffffe02fcc319863f8fe318c0018cc31d47ff9471f8c6307c63318c30186359be6318c6fcfff37ffffd6bf9fcdf,0xc6f80138c625003ff07e66fd4a6314c6314a62fffff98a08c4b1002a03180637ebfa800000000014a5297ff280a000005000a000000000000022004fff2fcbf,0x3fff83f5054052826507ffff97fff97e007ca5294bff97ff8ffe52fea0a83e0ffcbf078bf29415283e6f97e5acc11affff50cc32fc751cca5997fff94bf2fcbf,0x3f3fffe5ffcbffffe5fffff2ffffaffffffcbfffd5f2ffff07ebff94bffffe31fcb1fffff07fffffffffffffffff5ffffff97fffffe5ffffff94a52cffffffff,0x2bfff97e5ffffffffe0]) (hintWords 512 56 [0xa1d0a83409f91a04632f178c93e9e980c0609e180c0603027e4f262f17850283198c505e140a0505e2f178505e31994ca5e14194ca65921de713b11cea4739,0x3053c8d49a7536994b55144a34a24122925128974ba6030180c0a6301828f46a25214b43a38a08d44168b45a2d16974ba5d2e8b68d452e9768868341a0d064,0x22982a953a95455660572acc0ab301815703301815e61572bcc26030180c061309829f4ea4d415660572acc0ae301815c60301149048a5980c060302b55860,0x2f5608c5e2f118bc5e2f194bc5e2f180c0482512aae4a25146ac4825128944a30986aab23f2c8fcb23f2c8fc7e3f1f8fc7e2412090485812090b1241216045,0x288b45a4824120902d16d62be48af120bc5e2f178bc5e2f17aba5e2f178bc5eae17ab75a2f17a385e2f178ca5e2f178bc5e2f17ab25e2f178bc5e2f178bc5e,0x28944a26828944a25128944a25128944a25128944a25128944a365b258ec45e2f2f8a2512f1785a2d168a2c2bd230b48c4824580904a25180c045229148a51,0x4b978bc28140a2ba28145b6d89628946b16b2f17ad45128da6d05128944a251b3d98bc5e231a0d05128944d05128944a25128944a25128990a25128944d051,0x2f0a130984c566825128946805128d9ee6482512ad89a9f9148b725f944a25e2f0b45a28b8da85a5e241185a2db80b48d6f28944a25116920bc46241205b6e,0x2f5eef49a4d26ab53fbade6f16db55dd3976a1d84a2512894684485e91aea2db0dbcbc5e2f12050994c26530984c0a0bc5e140a0bc45ba0a05028145849172,0xc35f8bc5e605c05b85c260cbc5e16e0f057b2f17932984ca6130981417ab85e1450450282f577022814602f49b28946b740bf978bd7ebd144a369bedeaf85e,0x341a3185d2e8a05a482e8b45a2d168b48a2d16e2c904a25128945e2f613017ec5626f66030180c09c60980bc60c461e865e2f60d805128978bd42168b45183,0x241148a45229148a45229148a68251a0944825120944a251a0d04a251a09449341249249c7e3722a6a1e33202d229145a28236345a2d5ee3f1c5d2ee34d068,0x28944a251ca9a0a25128947285128944a25128944a24a28944945125144a251251449048241209048241232648c91209048241209048241209048241209048,0x28944a25128918a26828944a25128944a24528944a251289449051])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6_3 := [[BS,FL,HD,JH,KE,LT],[FL,FR,HD,IN,KE,LT],[BZ,FL,HD,KE,LT],[DM,FL,FR,HD,KE,LT],[FC,FL,HD,KE,LT],[FL,FR,HD,KE,LK,LT,MM],[DA,FL,FR,HD,KE,LK,LT],[FL,FR,HD,JH,LK,LT],[FL,FR,HD,KE,KY,LT],[EZ,FL,HD,KE,LT],[FL,FR,HD,KE,KK,LT],[CI,FL,FR,FY,HD,KE,LT],[FL,FR,FY,HD,KE,LT],[BO,CI,FL,HD,KE,LT],[CB,FL,FR,HD,KE,LT],[CI,FL,FR,HD,KE,LT,MC],[CI,FL,FR,HD,HQ,KE,LT],[FL,FR,HD,HQ,KE,LT],[CI,FL,FR,HD,KE,LT,MM],[CI,DA,FL,FR,HD,KE,LT],[CI,FL,FR,HD,JH,LT],[AW,CI,FL,FR,HD,LT],[FL,FR,HD,IW,KE,LT],[FR,HD,IW,KE,LT],[BX,FL,HD,KE,LT],[CO,FL,FR,HD,KE,LT],[FL,FR,GP,HD,JH,KE,LT],[AW,FL,FR,GP,HD,KE,LT],[FL,FR,HD,KB,KE,LT],[FH,FL,HD,KE,LT],[FL,FR,HD,KG,LT],[FL,FR,HD,JR,KE,LT],[FL,FR,HD,JR,LT],[FL,FR,GB,HD,KE,LT],[BI,DA,FL,FR,HD,KE,LT],[EP,FL,HD,KE,LT],[CB,DA,FL,FR,HD,KE,LT],[AI,DA,FL,FR,HD,KE,LT],[FL,FR,GK,HD,KE,LT],[DA,FL,FR,HD,JH,KE,LT],[AW,DA,FL,FR,HD,KE,LT],[FL,FR,HD,JH,KE,KS,LT],[FL,FR,HD,KE,KS,LT],[AN,FL,HD,JH,KE,LT],[AN,FL,HD,KE,LT],[FL,FR,HD,JH,KE,LG,LT],[FL,FR,HD,KE,LG,LT],[AR,FL,FR,HD,JH,KE,LT],[FK,FL,HD,KE,LT],[DD,FL,FR,HD,KE,LT],[FL,FR,HD,HI,KE,LT],[EX,FL,HD,KE,LT],[FL,FR,HD,HV,KE,LT],[D,DM,FR,HD,KE,LT],[D,FR,HD,KE,LK,LT,MM],[D,DA,FR,HD,KE,LK,LT],[D,FR,HD,JH,LK,LT],[D,FR,HD,KE,KY,LT],[D,FR,HD,KE,KK,LT],[D,CB,FR,HD,KE,LT],[D,CI,FR,HD,KE,LT,MC],[D,CI,FR,HD,HQ,KE,LT],[D,FR,HD,HQ,KE,LT],[D,CI,FR,HD,KE,LT,MM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_3 : LevelN true n33_T 6 n33_d6_3 :=
  levelStep_fast (nl := 212) (nx := n33_x5) (hintZip n33_h 1978 (hintWords 32 102 [0x6018c0088c030000307ffff8c00198c03180601aa531860a8225180a537c6318ca5318c537d4afffea57ebf2fcbffd6b505415afffffcfff282bf2fcbf18d75,0x3e0f80110000000000f80000000000c65294bf297e52ffe5f97e318cdf1995f3001f1c465003ff07c7f194a528fff1800000c001800000003f83e301463,0x11f8c06357e631806018de37fe631be3194b5ad7f537e66fd7f5f98c6318de32bea9fd46f8fe6a94c3fffff37cbffaa66318d334cb3298c6300000000000000,0x65356a529460a8225180c6294c6300c031bc6318c6294a5318c60000000000000000001f07c0088000000000440000000000c6318c330fff1ffeaad6bfa8c15,0x3ffffebfffe7ffffff07ebfffffff97fffffffac7ff37cc6fffff18003000c631815f98d5fc7e300c1500c6637fe618ea631bf5f981fa8c66318c6198652a8bf,0x661fc7ffffe318c6337c7ff9be650ffff8fff183e08fc60ffffff83e0fffff19863a8c63fffe618c751fc6354fe3fffe3ffc6bf8c63f8c0318e2318c03f8ebf,0x3fffffff2fca5fffe5fffe5fd7f5f98c6378dff98dffd7f531863298c6f98c319463ffc6318c7f198dff8d631fc631a86330c7f98fe3f8cd51fd5ff98661987f,0x220000000000007ffffffffffffff97ffffca5294bffffe52ffff2ffe5f97ff2ffe0297e02fca52fcbffffe33187ff83ff07c0a994b318260894602967f,0x27551be5f8cdf34d45f8cc33187f9cd5519bff1947f1ffe5197e35fc7f18c6a1986388fe300fe01fc7552aa5528a5294a0000000000000000003e0f800500000,0xc631bc632bff52bff514a5283ff000000000000000fffff02800000000022007c0000003f987f18c63f8cdf1fc7f1cfe31806388c6398c73182639cc6b57cdf,0x273194a5994aada943f8cc3f8c63194a3194c3f8d5f18c73f8e3f18c60f8ca31ce63182632cc6b37fe657fea318c657ffffa8c6318c65154a528dff98c6318c6,0x3e0f80000000007e7fffff39a81fffffff8cc61801f57fe09cff39fc609823f1827ffffffffff3fa87f1abff50ca518ffff8d4a18c7318caa50d4affd43,0x3ff9cd4330cc61d47f18fe51fc631986a1fc7fffc71f8c6307c7ff8c1f18d7f357fffcd431ffe3ffe6a3554aacd4a2d4b528000000000000000000f83e005400,0x2b5afc631fc7ff8e231d46b19bfff98c63180300fe5f96b5fcfe305411f8c06fccdfafe7f37c6318cc6ffcd537cc33181558e75f98631fe7f35545fcd43314c5,0x23f183fffffe0f83ffffc6628c63fd47ffffe3f8e6a54c7ff8c000000300003000000007f07c60a8c63f8c6007c60180001806350fe318c751ffe3ffc75182a3,0x3ff0447f1801f018c0318dffa8c657fea318c6003e0f8000000000000007ffff8220000000000a003e00000018c7fffca337ea337fe630cc3ffc6318fff183e0,0xf83e00440000000003e0000000000a52bff50cc61ffe318c7ffaa7150c0304c03fabe3982609cd5b32bff31bff31bff31bc650fea198c3,0xc657d46f8fe630fffffcdf296a3194a528c6337c7e57cc018c05fc57158ffff8cdf1ffe6318d5f98c307c11f8c1ff9806018de318c6318d352a66318c000000,0x631ffc31fc63f8c63f8c6318c6b1ad63318c630cc329545f8cbe29460183de8ae2b318c6318c330fff1ffeaad460183de8ae2b31bff31bdf18ca5ad7fff796b,0xf0c75f0fe3ffc6318c66f8fff37fca18c60183ff8ae2bffc7e]) (hintWords 512 56 [0x379ab345124118903124667305128920906623446c646b318c9048235888c68341a0d048245889048cb918d068341a32a5128980c04824128c04a301472c51,0x25144944a28e78944a25128a24a24924944ace918944a25420a24a24928959cb2120919b623118969b392ad0c424120919acc920624661b0c904823118c060,0x6299c8d1e236571f6d24128959cd1944a2512468890512892347a224118464611c4b4223ca08ecb5eb26831d6b11cec9023cf08c8c4a251471b6a118c73e4a,0x2f5d34fa6d2e90bc5e2f178505e2f574bc462f178bc5e2f450bc632f178bc2d24120505e2f17890282f1785157145305028140a2ba281418c5046629209067,0x251289048241209048241208a45241209048229149048241208a482466062482512b5858d56b847ad236a758462512adc232412895ab24123545e2f6a7505e,0x251288d71d89188d9ad81188da3d79209048231788c2d235bcba5d14120902d16920bac6231185a2d16dc08c2d230b45a48241209048241148a4824120944a,0xdb5e3237718cfa4316d98c4a452291489048246d4a5b4d9980c048251209448301236578301813e603027cc060c45d8c09fc391b61af231188c48231289446,0xd86b88c5128944a248246dc9048241209048289448a4522914a251241209051289209048241148a482412090452345f6831241235fad23118a25118c54a251,0x656f594cadf6f595bcdd88e76ca1188c62cadd6e59431653299260306e994c9650c595b9dc3299463241204648])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6_4 := [[D,CI,DA,FR,HD,KE,LT],[D,CI,FR,HD,JH,LT],[D,AW,CI,FR,HD,LT],[FR,GT,HD,KE,LT],[D,BX,HD,KE,LT],[D,CO,FR,HD,KE,LT],[D,FR,GP,HD,JH,KE,LT],[D,AW,FR,GP,HD,KE,LT],[D,FI,HD,KE,LT],[D,FR,HD,KB,KE,LT],[D,FR,HD,KG,LT],[D,FR,HD,JR,KE,LT],[D,FR,HD,JR,LT],[D,CB,DA,FR,HD,KE,LT],[D,AI,DA,FR,HD,KE,LT],[D,FR,GK,HD,KE,LT],[D,DA,FR,HD,JH,KE,LT],[D,AW,DA,FR,HD,KE,LT],[D,FR,HD,JH,KE,LG,LT],[D,FR,HD,KE,LG,LT],[D,AR,FR,HD,JH,KE,LT],[D,DD,FR,HD,KE,LT],[D,FR,HD,HI,KE,LT],[D,FR,HD,HV,KE,LT],[CI,DK,FR,HD,LT,MQ],[FR,GE,HD,KE,LT,MQ],[CI,FR,HD,JI,LT,MQ],[CQ,FR,HD,KE,LT,MQ],[G,FR,HD,KE,LT,MQ],[I,FR,HD,JH,LT,MQ],[FR,HD,KA,KE,LT,MQ],[FR,HD,JH,KE,LF,LT,MQ],[FR,HD,KE,LF,LT,MQ],[EF,FR,HD,KE,LT,MQ],[EG,FR,HD,JH,LT,MQ],[FR,HD,JU,KE,LT,MQ],[FR,HD,JH,KE,KP,LT,MQ],[FR,HD,KE,KP,LT,MQ],[FR,HD,JN,KE,LT,MQ],[FR,HD,JN,LT,MQ],[BS,FR,HD,HQ,KE,LT,MQ],[BS,CI,FR,HD,JH,LT,MQ],[FR,HD,JH,KE,KI,LT,MQ],[CA,HD,KE,LT,MQ],[FR,HD,JH,KE,MI,MQ],[DM,FR,HD,JH,KE,MQ],[DM,FR,HD,KD,KE,LT,MQ],[DJ,FR,HD,LT,MQ],[FR,GF,KE,LG,LT,MQ],[CP,FR,HD,KE,LT,MQ],[FR,GP,KE,LK,MM,MQ],[FR,HD,KB,LK,LT,MQ],[FR,HD,KE,KY,MM,MQ],[FR,HD,JR,LK,LT,MQ],[FR,HD,KE,LA,LT,MQ],[DA,FR,HD,KE,KY,MQ],[FR,HD,JH,LG,LK,LT,MQ],[FR,HD,KE,KY,LG,LT,MQ],[CI,DJ,FR,HD,LT,MQ],[CI,FR,HD,KE,LZ,MQ],[CI,FR,HD,IC,KE,LT,MQ],[CI,FR,HD,IC,KE,MQ],[BO,FR,HD,HQ,KE,LT,MQ],[CI,FR,KE,LG,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_4 : LevelN true n33_T 6 n33_d6_4 :=
  levelStep_fast (nl := 212) (nx := n33_x5) (hintZip n33_h 1385 (hintWords 32 102 [0x7ffff97ff294a52c6318c6318c6318c6318c6318c6318c6208c6208ffe637fe3197dff18dfff86328c6318c7f18c6a18fc318d6b1ad631fbea30fc3,0x3e00015f35545f8cdf37be5f8fc3378751afff1947f1fc631a86618c631ad6358d6b1d54aa954a294a528000000000000000000000000000000000,0x16b18d66fffcaffd5e31bcaffd5e31bca5295efffde31bdef7bc63187f30fe318c7f19be318c6318d631ad631ad5ffa95ffaaa5a941ff8000000000001ff8000,0x3e318cc350c6318c6b58c6bf9bff18ffff9943f8d5ffa86528c7f1a86318c6a1ab6a5abeb1ad63daf6b56d4a1fc661fc6318ca518ca618c6318c631ad635ac63,0x6318c60180638ae2bded5bf2bff31943fa86630fff00c6031a2b8ac6318fdf37ffe30cc3ffc6318c601822b8afff1f8a318fe62fc66298bf1f866f0fe31fca3,0x84084814a44118c022104420c645904421c84110642096459024110841112418c83190a5750894b9ce1ffff19be3ffcc6318601822b8acc65295ffa86630fff,0x86a2569154c300c040896b22c8759164090e4210862092418c6420c645ad641106318c81210e4210e4210c322c231ac8b204842088920c8322525285610042e,0x12307ff5a102222c8759164090e4210952092418c63190831916b1104418c631908b210e4210e42102320c6318c8b22c81210822248320c9ffb88b0044708481,0x3e739ce42948a1a963fed5f19ce3f9c831907f1fd6b59164f9c843908b22c81210e721084214a42092418feb18c6418c8418c805ac0111c21204841a455affe4,0x6b590822108220c6318c800ac2120481204805ac41114240848302c6000c030906320c031049f4fcbfaabe42849ff8221f852a49ceb5fceb22c9f390e727d6b,0x2921021384240912208c60210240908418c6437bc64892248922317de298a5294494885e11854150494884511481f1081210812088418c64584842048439023,0x89490490884528c430096b988e2a04221042421044094a310ca9324414a5294ffe9aad2748429a10894ffe99a5294a4210a42908425284210a521114a158401,0x24112a42248418feb1ac8b250872108920c83214a2a108948922489224a522489224a52249024a08814a53ff992949c294a4294a6a912d604904115041204e2,0x7c89210831fc24210e921084213ff0d15fa90892106359164210249912419064a904409264]) (hintWords 512 56 [0xe2b277dc46532994ca6632994ca6532994ca6533198ca656e062ca6532994ca6533198cce0f0c47c0e16ff82236570196cbdfb2d96ca6519ccec93399d95be,0xdc660e396ca98328582c180646130e4cc06030984659230180c0603018194ca11b2b8bc36532994ca6532994ca650c594cae2708633e64f1788c964b2993ba,0x57c634e7a339ddd66b7399])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6_5 := [[CB,FR,HD,KE,MC,MQ],[CB,FR,HD,HQ,KE,MQ],[AW,CB,CI,FR,HD,LT,MQ],[CB,FR,KE,LG,LT,MQ],[CI,FR,HD,JH,MC,MQ],[CI,FR,HD,JR,LT,MQ],[FR,HD,JH,KE,MC,MQ],[CI,FR,HI,KE,LT,MQ],[CI,FR,HD,KB,LT,MQ],[O,FR,HD,HQ,KE,MQ],[CG,FR,HD,HQ,KE,LT,MQ],[C,FR,HD,HQ,KE,LT,MQ],[CI,FR,HD,HQ,JH,LT,MQ],[CI,FR,HD,HQ,JH,MQ],[BP,FR,HD,HQ,KE,LT,MQ],[D,FR,HD,HQ,KE,LT,MQ],[FR,HD,HQ,KE,MM,MQ],[DA,FR,HD,HQ,KE,MQ],[FR,HD,HQ,KE,LT,MQ,MS],[DE,FR,HD,HQ,KE,LT,MQ],[FR,HD,HQ,KE,LT,MQ,MT],[CR,FR,HD,HQ,KE,LT,MQ],[FR,HD,HQ,JH,KE,MQ],[AA,FR,HD,HQ,KE,MQ],[FR,HD,HQ,KD,KE,LT,MQ],[H,FR,HD,HQ,KE,LT,MQ],[CI,FR,HD,HR,KE,LT,MQ],[BX,CI,HD,KE,LT,MQ],[CI,DH,FR,HD,KE,LT],[CI,DE,FR,HD,JH,LT,MQ],[AR,CI,FR,KE,LT,MQ],[FR,HD,JH,JR,LT,MQ],[CI,FR,HD,JH,LG,LT,MQ],[CI,FR,JH,LG,LT,MQ],[AR,CI,FR,JH,LT,MQ],[CI,FR,HD,JH,LR,LT,MQ],[CI,FR,HD,JH,LR,MQ],[AG,CI,FR,HD,JH,MQ],[CI,FR,GV,KE,LT,MQ],[CS,FR,HD,KE,LT,MQ],[CC,FR,HD,KE,LT,MQ],[CI,FR,HD,JK,LT,MQ],[HD,IX,KE,LI,LT,MQ],[CO,HD,IX,KE,LT,MQ],[HD,IX,KE,LT,MR],[DH,HD,IX,KE,LT],[BX,CO,HD,KE,LT,MQ],[BX,HD,KE,LT,MR],[BX,DH,HD,KE,LT],[BU,BX,HD,KE,LT],[B,BX,HD,KE,LT],[BX,HD,JH,KE,LT,MQ],[CO,FR,HD,KE,LT,MR],[CO,DH,FR,HD,KE,LT],[CO,FR,HD,JH,LT,MQ],[AW,CO,FR,HD,LT,MQ],[EL,FR,HD,KE,LT],[DH,FR,HD,JH,KE,LT],[DG,FR,HD,KE,MQ],[DG,FR,KE,LT,MQ],[AW,FR,GP,KE,MM,MQ],[FR,GP,KE,LG,LT,MQ],[FR,GP,HV,KE,LT,MQ],[FR,HD,HS,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_5 : LevelN true n33_T 6 n33_d6_5 :=
  levelStep_fast (nl := 212) (nx := n33_x5) (hintZip n33_h 1346 (hintWords 32 102 [0x4421044210822246318c6420c442088418d645904411084110641916b1108418c63110841106418fe121d242105f3d0a319087093e92106220c7f1108449083,0x2815c43f0842118d6b2108418c6322c8411024190442084727e7fd90831909f1112420c442248418c8b210e4210e422483204844908319081210874908420d6b,0x6420484490640908b090840908720481213e448c63210631843f0ac010833f0853b4fd29081614a53ff9129224870a52918c84489290a5290a7ff18c0b583e1,0x4418c640908421082204c527f7b25c5408822308a60fc4110821144401184015022088591003f10442084a528942100822108120884f84862103e22c2420c63,0x16b5ad6b354cb5ad665ad610fd66593675ad641106318c6421084250815afe4a106318c8421084150840d16b22c8439164590442108120a8418c631908319164,0xc4190643112418d645902439084490641904bfd162108553048b004eb21041384441252210c6021063204840908332d6b5996b5accbfad6659aa65afeb32ccb,0xa1ffc3f084a517c41f8bff088211145f1046318c61184611846118c6318c6118461f8621184210842528c23284a30844110884110831ac8b250872108439084,0x320c87390e421c8b391042110441c84010842108441114a50a82100421086310c4218845f0882114451106310c4218c6318c6228c45f0fc21f87e10843f2ffe5,0x11000a000000000110000000000000000000000001084211142208441000200840200041000200840200040000000643908721c84210e4591045f0882116419,0x2108421585615857f0fc21084200e421084219d02115035afc21f84050d7ffa97ff294a528000000000000000000000000000000000002b5ad4a5294a529400,0xfffe1084410fc8410421584242088418c6320484090843908408c810844117c2528421084211044188401d8401584215aca158561,0x28a52942d8a69124491244a2ed452a8422892914f7b9d042a09291154a284210842108674084540fc21f84110fc26084060d4c6f9aa5ffca5318a00000000000,0x2bf8d63084210a5210883ff84340a421484210a53f0909ffd0210ec27084270842a5054109c210a42709c21d87610842a5294a504e70a82156f7bd84e70d021,0x84810e5610a4210902122569]) (hintWords 512 56 [0xd61c0ce63301dcc060753a9d4ea7532cbc5e3298cbc652f178bc5e32978bc5e2f1979060e418056637489ce7c6743a12fbed1ef7453bd09cdd1c7e30af8dc7,0x28e1ebb93c2d6980c06065b2d97c1])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6_6 := [[BB,FR,HD,JH,KE,LT,MQ],[BB,FR,HD,KE,LT,MQ],[FR,HD,KC,KE,LT,MQ],[FR,HD,KB,KE,LG,LT,MQ],[FR,HD,JR,KG,LT,MQ],[AW,FR,HD,JR,LT,MQ],[FR,HD,JH,KC,KE,LT,MQ],[DA,FR,KE,LG,LT,MQ],[DA,FR,HV,KE,LT,MQ],[CD,FR,HD,KE,LT,MQ],[CE,FR,HD,KE,LT,MQ],[CJ,FR,HD,JH,LT,MQ],[FR,HD,JZ,KE,LT,MQ],[FR,HD,JH,KE,LE,LT,MQ],[FR,HD,KE,LE,LT,MQ],[FR,GI,HD,JH,LT,MQ],[FR,HD,JP,KE,LT,MQ],[BV,HD,KE,LT,MQ],[FR,HD,JH,KE,KL,LT,MQ],[FR,HD,IS,JH,KE,LT,MQ],[EU,FR,HD,KE,LG,LT,MQ],[AR,EU,FR,HD,KE,LT,MQ],[AN,FR,HD,KE,LG,LT,MQ],[AN,AR,FR,HD,KE,LT,MQ],[FR,HD,HO,KE,LT,MQ],[CA,HD,JH,KE,LT,MQ],[DN,FR,HD,JH,KE,LT],[FR,GC,KE,LG,LT,MQ],[FR,HD,JG,KE,LG,LT,MQ],[FR,HD,KE,LG,LT,MQ,MU],[F,FR,HD,KE,LG,LT,MQ],[BD,FR,HD,KE,LG,LT,MQ],[FR,HD,JH,LG,LT,MQ,MV],[H,FR,HD,JH,LG,LT,MQ],[FR,HD,JH,KE,LG,LR,MQ],[AG,FR,HD,JH,KE,LG,MQ],[FB,FR,HD,KE,LG,LT,MQ],[D,FR,HD,KE,LG,LT,MQ],[FR,HD,KD,KE,LG,LT,MQ],[H,FR,HD,KE,LG,LT,MQ],[FR,HD,KE,LB,LG,LT,MQ],[J,FR,HD,KE,LG,LT,MQ],[FR,HD,KE,LG,LR,LT,MQ],[K,FR,HD,KE,LG,LT,MQ],[AR,CB,FR,KE,LT,MQ],[AR,FR,HD,JG,KE,LT,MQ],[AR,BD,FR,HD,KE,LT,MQ],[AR,FR,HD,JH,KE,LR,MQ],[FR,HD,JH,KE,LD,LT,MQ],[BC,FR,HD,JH,LT,MQ],[BC,FR,HD,LT,MQ],[FR,HD,IU,KE,LT,MQ],[FR,HD,KE,KX,LT,MQ],[FR,HD,HP,KE,LT,MQ],[FR,HD,JY,KE,LT,MQ],[FR,HD,JO,KE,LT,MQ],[BW,HD,KE,LT,MQ],[CN,FR,HD,KE,LT,MQ],[CC,FR,HD,JK,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_6 : LevelN true n33_T 6 n33_d6_6 :=
  levelStep_fast (nl := 212) (nx := n33_x5) (hintZip n33_h 994 (hintWords 32 102 [0x4209042108410a94310d4a109444848426fe73816b00449210e1384e40869f2052252bea18060d88e2084425284a02d622092139041488844a44018c4721029,0x29224244a4031a4294a7ff0a5290a4e94a5214a53ff85274a524225242102717c47208821082a50c62fed6b1108210842128631096bd88e220bc2304e208841,0x24090d422d22a98601808112d64590eb22c8121c84210c41248318c8418c8b5ac822088318c640908721087210811916118d645902421044490641917f5a564,0x2108000007ff0d421a80000000100020084000000b591643ac8b20487210843104920c632106322d6b210862112409087210872108618c63193ff49160088e1,0x8b20484210241508318c632106320d6300ce3090632012318d231fc031906318c7f1806318d2317c601a46218c9f27ca4090492108407c8148001c802100401,0x1665afeb0fd6121a94987ff5816948a8b4fffffa56932cc9a7d6121084093ff2108318c632108420481210840905420c632106322c240916b20c6b090242048b,0x215282b090810843f087e4083e2224842104b585745ac0b5a56b1109f18c631902421081f929f4a43ff853b48429483ff4a56431124f112402d60fc5295a523,0x214a4240912920921f7c601852b4812718481490094a400f800348c0901c2709bde304e70995ef28c139c2a52941f87e108421f87e1f87e60f821086940a947,0x1ff8002100020000222c445916409044210442092418c831908b59164090e4210892052418c83190210043958429490212252912433f87e300c200872b,0x310862106359164a10e4210c4190641104418c2459024110841112419064f83e01004017c5500059008a2f884210800]) (hintWords 512 56 [0x1389c4e271426451b7190c86432190c86432e97379697e88c7a0319f0ac57cfe773798311598f97cadaed36658188c5d4ea301805bc5d87135e70338ac562b,0x4e27])) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := ((n33_d6_0 ++ (n33_d6_1 ++ n33_d6_2)) ++ ((n33_d6_3 ++ n33_d6_4) ++ (n33_d6_5 ++ n33_d6_6)))
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := (LevelN_append (LevelN_append n33_l6_0 (LevelN_append n33_l6_1 n33_l6_2)) (LevelN_append (LevelN_append n33_l6_3 n33_l6_4) (LevelN_append n33_l6_5 n33_l6_6)))
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 443 = n33_d6.length := by decide +kernel
def n33_d7_0 := [[FR,GF,HD,KE,LT,MQ],[CI,FR,HD,KE,LT,MQ],[FR,GP,HD,KE,LT,MQ],[FR,HD,KE,LT,MM,MQ],[V,FR,HD,KE,LT,MQ],[DA,FR,HD,KE,LT,MQ],[FR,HD,JH,KE,LT,MQ],[AA,FR,HD,KE,LT,MQ],[EU,FR,HD,KE,LT,MQ],[FL,HF,KE,LT,MF,MX],[FR,HD,KE,LT,MF,MQ],[FR,HF,JH,KE,MF,MQ,MX],[FR,GZ,KE,LT,MQ,MX],[Q,FL,HF,KE,LT,MX],[Q,FR,HD,KE,LT,MQ],[ED,FR,HD,KE,LT,MQ],[ED,FR,HF,JH,KE,MQ,MX],[EV,FL,HD,KE,LT,MQ],[DP,EV,FL,KE,LT,MX],[EV,FL,HF,KV,LT,MX],[DX,EV,FL,HF,LT,MX],[EV,FL,HD,KE,LT],[EV,FL,HF,JH,KE,LT,MX],[EV,FL,HF,JH,LT,MX],[AW,EV,FL,HF,LT,MX],[EI,FR,HD,KE,LT,MQ],[EV,FR,HD,IT,KE,LT,MQ],[FR,HD,IT,KE,LT,MQ],[BO,FR,HD,KE,LT,MQ],[DT,EV,FR,HD,KE,LT,MQ],[DT,FR,HD,KE,LT,MQ],[EV,FR,GF,HD,KE,LT,MQ],[CI,EV,FR,HD,KE,LT,MQ],[EV,FR,GP,HD,KE,LT,MQ],[DA,EV,FR,HD,KE,LT,MQ],[EV,FR,HD,JH,KE,LT,MQ],[EV,FR,HD,JH,LT,MQ],[AW,EV,FR,HD,LT,MQ],[FR,HD,KE,LT,LV,MQ],[FR,HD,KE,KO,LT,MQ],[FR,HD,HN,KE,LT,MQ],[FR,GM,HD,KE,LT,MQ],[AL,FR,GP,HD,KE,LT,MQ],[AL,DA,FR,HD,KE,LT,MQ],[AL,FR,HD,JH,LT,MQ],[R,FE,HD,KE,LT,MQ],[DY,FR,HD,KE,LT,MQ],[EK,FR,HD,KE,LT,MQ],[FR,HD,IY,KE,LT,MQ],[BQ,FR,HD,KE,LT,MQ],[DR,FR,HD,KE,LT,MQ],[FE,FR,GF,HD,KE,LT,MQ],[CI,FE,FR,HD,KE,LT,MQ],[FE,FR,GP,HD,KE,LT,MQ],[DA,FE,FR,HD,KE,LT,MQ],[FE,FR,HD,JH,KE,LT,MQ],[FE,FR,HD,JH,KE,MQ],[AA,FE,FR,HD,KE,MQ],[FL,HF,JS,KE,LT,MX],[FR,HD,JS,KE,LT,MQ],[R,FL,HD,KE,LT,MQ],[R,DP,FL,KE,LT,MX],[R,FL,HF,KE,MG,MX],[R,EB,FL,HF,KE,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 :=
  levelStep_fast (nl := 443) (nx := n33_x6) (hintZip n33_h 4710 (hintWords 32 102 [0x995809f11c8717c97290c648071244602196b32c8b208822196b114451148611ae202f24cac04a14e4394a4b94863086558ca61946520c64194628900388c04,0x321fe4bb006850fc260982509ce25176a2fc27385410944550a21f9405d162a004cb59964592e220be44ad224892235c4649483fac7f30ea3a906320d2310179,0xe901ce739ce73ff7fd98e749d3f39ce73a769d9e893a4e7394e9fa4aa5294a544e749d2039ce73abff5292951c2708761f84210fc5b1142711ca710422f80bf,0x281324c1fa4e7482714c54049ce738b62d88e23ec5b11ca739ce2108425294a528e739d421284a5080738b27388e73ffe711c5731c47114e201ce289ce23a727,0xe1f9037093e42d3ff2907f58fe61d4e3a849718e648900388c041d475384e10ec3f084214ed3f394e7494290a4aafed5ff84e70a8219a929283f94e760494a1,0x865acc139c240848352c6a30ce71a82418c8350d4009c9909c87386e721427250272006724467218e159821d92e12182721cc102f24cac0431827390cb59827,0x3ffffffffffff47d1ffa3ff4002b08481204812016b0054a0902120c0b1800300c2418c8300c005808058093005402140027c002000339c2b30424090ff09c27,0xf4ffe8a02800fed4089ce739c0739ce701d40f8140503fffffffffffffffffffffffffffd7f5ffffffffffffffffffffffffffffffffffffffffffa3ff47fff,0x10d7b5f26b64d7345ce3e5297e52e3e52939dffb9d26b7fc6b5ad936473e4e7380e7c9ce739ce706720398e739cfa3e8e739ce73fce0ce41439ce7394e739cf4,0x3ffffd08fa3e8ffffffa11f423e8fa3fffffffffffffffffffffffffe8fff9fe085ff89fce3ff2fcb92e485214aceb7ddffd84ee384e1385273a4dfb44d471a8,0x16b3ac8b21ce439c805ac0739ce4ffc8018163f800019c6720c641806002ce402ce439cf5393e539ce4fd0e7390071ffffffffffffffffffffffffffffffffff,0x1b29721294a1293e506b4190e7210e4200cc21f8419c803352be1f843f04c009802002801504205014000321ce40100033098270c4259fc33994200442750027,0x32b02cc659a6b0032bcac009ce73598cb00000000005800600160000000017f0016002c0b0017b02e205800bf8160001770000b943f29725273bff73a4d6b652,0x10842108fa1084210842105ffcac6318c6319f621084210842108421084210842108fa11f4210842108f97fffffff2fcbf2b18c623e8421080032bcac0002f2b,0x108fa3e8fffff47d1ffffff423e847fffffd8cfb3fffffff4311f47d1fffffffb18c6318c633ff633fffffffffffffffec631884210842108431084210842108,0x3ff433ecfffffffffffffffd7ffffb3e699bfffce7ff98df98260f981f303ff07fe09fc1f9835aaffe0ffc00f83e007ffffffffffffffffffffd08fa3e842108,0x3fdfffffffffffffffffffdffffffffffffffffffffffffffffffefffffff5ffffffffffffffffffffffb19ffb19ffffff67fffffffffffffffffffb3fffffec,0x85008001f7fdffffffffffffffdefd8cfb19f633ec67d8cfb19fffffffffffefffffffecfb3ff6318cfb18c6319f6318cff58cefffffffff6319fffffffffff,0x2642108007c00003e0180600000000260980a029405024800100002d60591641104402d62288a220844181630006018083190601880b0100b01260390e0012a0,0x33907ff3fffe04e7394801f49e674fff149be64ebe9ce72907d254fcbf4fd3f28009f83e007fff014050141f044a04c52001409480159816b04d4a990c622d73,0xb5826a514863108400c60f80a05ac0b22c95f93f322569024a9293e92006058fe00006018083190691800b0100b013f3000e4f9c00010a027c0900060ce400,0xa517c4211440280050140501442008002804006459c805429c472945a11846144400080088a2500ab35ae6521000f8000108000000004c1301400010a011042,0x84010912134420084b908425d64593e45108431063fac64210640107a20c8b22c9f250842144427ca4244840109a2100420c80ce402c880298a80c8b39150a2,0xaa085430141a28c1fdefff0ccf43cc2a514452fcb3114250149f2cc0120437212e420c7f58c8420d64593e4a1084f8884fa48419164593e4510843100321343,0x9a210042509f20c939a8aa2ce7f9cd410abfbdfc273854aa1669fa6650840b580a5218c452803180049fe69a4e80226732a945000abcaca0994863114a297f3,0x3ebd936b24e6721e6a2448726bf32127327e64bdc6b5ac8b25ee425ee4591643108425ee4217e418feb18c64b9064190041e88322c8b27c2427ce421091210e4,0x2bf57d5f57d5fffbfeffea7f9d5fad7ffafcc6ffffffcef7b9ae6fc4d1bfd57bffeb5ffeb22c97bdfeb5fe6a54c9ff92639ac7f9cfe3ffc7ffc4931fe2320fe3,0x6009ce1380273842308ee730ce338cf719cc119c27183390502719c65084e708c2118d401a81119c671806339c6008c6318c0307fffffffffcd4a99bf5fffe6,0x22300e2300c6048c020003900400c8f3900c0008461198233047119c661dc60ce4015283f1967399463084639807300c0018031180671806318c6300c071e427,0x10ca01940300c0318c6300060144601c46018339008621dc4317c601e4591805f19c471fc57198711dc69c8b291244910cc2324600247f00fe01806018c63,0x2118423104a50a82118020d0461f87610842108441104a118021f8460084a10672010c4310c4306459c88a2288661184300323ce403a14e3394a3b8e2330ee3,0x631fc7f1dc3b18467f84e3f855718ee1f8c33b8c21088219cc2a08401c842118423f8403187e1d8421084212a521987e918021a0460484210842200021ce421,0x21004013843508000004e70d421a80010002700421084000a80139ce739ce7084e739cf701cfff87ff0fc7f198c1fffff0a9411ffe31cfe39fc7ff8fe1f8c71,0x2600d420098200a802f80000056109024504815100b5802a504810906a58d4018061200630106018001c932101141390e1890002142a2542a200712446721c27,0x339ca40a4a92a524a928009028005014a02940501408a8e98a400501290000100420080210840200822504410880000000080010042010002f8000007e000001,0x2008021085204812a4852149400000000801300401080094800002400024a00d420498204a80900000ce400ce40a529404e7394801149d474a94a499464fd49,0x4a228050a8aa01025a833900b220094250322ce44a5094a10842101400280a0280a108020014010019167201294711d5117c461184a10002002228a8e200401,0xe1a8fff184a12d6a3ad0665acc31904220929156a0ce40139c25284208c4000894a22942004831942128339004e70d4a1094a3a9471044065acc319042208a5,0x2138401c8421084213840008551084010c429504200a4210842a00021ce42108421084e1528210a820081418854150421084215082152821884200854108021,0x1411a82100721084210a941f8425f854a1d43f08c3f08020506213056118d44086e10922408021b842020541504e10842a0854a0842a50541084210854a0a549,0x611846388e231a9410fc7f08fe3f8d4a1ffffffc61a8463ffc63afc75f8fe31fc711d47f88c63f8fe6f87e60a866099411c4660deea08d41506b5ffc3f0fc21,0x3ffffffffffffffffffffffffffffffffffd1fffd1ffa3fffffe8ffffffffff404611fffff8c2118d5f1abe318c63f8fe6f87e608fe13046a0a82739c2308eaa,0xe439c805e49958086f9c873dc873900b582873d3e4fd7e4f90b5ad4a4a8eab1feb500ce30100318091200711808300c1fffffffffffffffffffffffffffffff,0x320c8000fefffaec00c83200037ffeebffd40006c00f83e0000000000007fe000000f83ff0001ffc41fa83e007c00ffc1f0001ff8000f9d6b02f24cac9f,0x3fffffffffffffffffffffffffffffffffffff2fffffffe8421084211f47d084211f2fffffffe5fffe5fffe547d08fa3ff47fe8fa11f423e847d1f47fffc83ff,0x10842108421084210847ffffffffffffffffffffd1f47d1f47d1f47d1f47fe847ffffffffffffffffffffffffffffffffffffff42108423e8fa108421084211f,0x3ffffffffffffffffffffe8]) (hintWords 512 56 [0x2190c6642211088442199088442211088241199008040848ca02ff8441c6030168b45c2e168b5ff06828ac5704158ac562814064502a818a205011289600ff,0x2110884422110884432110884422090c82432110884422110884422110884422142c84402010080408510c8040211088442211088442201088041209006643,0x26930984d271388442211089a4d26130844e269089c4d21108843421134844c26908984d211089a42268d46a351a8d46b0d0b8d46b0c1ac2e1850284289e42,0x2f8cc660e1d8ecbe5f8b0f4763b1d9685f151ac506b1489c4a23102a1521d0d879089c4e211389a4e26908844d211089a40261009c4c8710c8040261089842,0x260ec983b27138984c271349c4d26934984d261349a4d271349c4d268cc9a4c269309a4d269349a5c2e170b91819968b45a2d16a2e5c2d168b45a2d1681c5f,0x31134c44d26934984d26c2c844d269349a42269349a4d269364f2692c92472290c662f169047e3d0e85476391b8d0bc5e3327138663b260ec9c4c8c8f4763b,0x271346633211348433268389a42268c0664d269309a4c269886c4d199889a4e269389a4d269349c4d271349a4d269309925271309a4c261349a4c261349c62,0x369b4da6d368ccda6d27138664e269389a30260c09c4c931b0603026130664d261309a3319938664e310ccc46231188664d310cc664d199ac9833261889c4d,0x9899a606e374be5d1096cb0dc6695caa526e94198cd1b8a998dd1a37170b85a2d168b45a93970b45a2d168da6d369b4da6d2e1b4b86d1a108da4236968da5a,0x399a4d26930180c06030986733893180c060301806061308c25f3792c52192e920b45b2b8848c502889caa6d22894ce53359a486232899c74cc72391ca3932,0x3c9e4c33f9f180c06030180f06130980c13c158b674289ecf2753b128967467381c0ce67381c0ce673399e4e673399cce673399cce673399ccf303399cd273,0x260d0987e3f9fcfc7e3f1f8fc7e3f0c8ee77301dcc2793c9868746a2980c060300c0c26130180c0603b9de8544301828742a0d00322a81180c07730180ee61,0x211349c4d27135044226908844d211089a30260c09c4ca39b0604626108984026930984d26930984d1a0d09c34270d084421a1346882268d09a761a134683b,0x430d10c86432190c8624120904829120904824148a44522d32962f241209048241209048a51208a2a22a1109492a1529147211389c43271349c4d411089a42,0x2110884422110884422110884422110884422110884422110884424321d0c874121d04821a2190c341a2190c3b1da1d0f4d1e8ec7686430ed0482202190c0e,0x198d06882410d0683b201007642211088442211088442211081c4221108848221a088642211088434211008040201029c43201008442211088082411008442,0x4110d04341d90076432053c7a3b1d90104821d8cc8643])) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7_1 := [[R,FL,HD,KE,LT],[R,FL,HF,JH,KE,LT,MX],[R,FL,HF,JH,KE,MX],[R,AA,FL,HF,KE,MX],[P,FR,HD,KE,LT,MQ],[FR,HD,HH,KE,LT,MQ],[N,FR,HD,KE,LT,MQ],[FR,GX,HD,KE,LT,MQ],[R,BS,HD,KE,LT,MQ],[R,CI,FR,HD,KE,LT,MQ],[R,FR,HD,JH,KE,LT,MQ],[R,FR,HD,JH,KE,MQ],[R,AA,FR,HD,KE,MQ],[FR,HF,JH,JX,KE,LT,MQ,MX],[FR,HF,JH,JX,KE,MQ,MX],[DO,FR,KE,LT,MQ],[DP,FR,JH,KE,LT,MQ,MX],[DV,FR,HF,KE,LT,MQ,MX],[DX,FR,HD,KE,LT,MQ],[DX,FR,HF,JH,LT,MQ,MX],[FR,HD,KE,LT,MG,MQ],[FR,HF,JV,KE,LT,MQ,MX],[EB,FR,HD,KE,LT,MQ],[FR,HD,JA,KE,LT,MQ],[FR,JA,KE,LT,MQ],[DO,FR,HD,KE,LT,MQ],[BS,FL,HD,KE,LT,MQ],[FL,FR,GF,HD,KE,LT,MQ],[CI,FL,FR,HD,KE,LT,MQ],[FL,FR,GP,HD,KE,LT,MQ],[DA,FL,FR,HD,KE,LT,MQ],[FL,FR,HD,JH,KE,LT,MQ],[FR,HF,JH,KE,KS,LT,MQ,MX],[FR,HF,KE,KS,LT,MQ,MX],[DO,FL,FR,KE,LT],[DP,FL,FR,JH,KE,LT,MX],[FL,FR,HD,KE,KV,LT],[FL,FR,HF,JH,KV,LT,MX],[FL,FR,HF,KE,KR,LT,MX],[FL,FR,HF,KE,KR,MX],[AD,FL,FR,HF,KE,MX],[DV,FL,FR,HF,KE,LT,MX],[DX,FL,FR,HD,KE,LT],[DX,FL,FR,HF,JH,LT,MX],[FL,FR,HD,KE,LT,MG],[FL,FR,HF,JV,KE,LT,MX],[EB,FL,FR,HD,KE,LT],[FL,FR,HD,JA,KE,LT],[FL,FR,JA,KE,LT],[DO,FL,FR,HD,KE,LT],[BS,FL,HD,KE,LT],[FL,FR,GF,HD,KE,LT],[FL,FR,HD,KE,LK,LT],[AO,FL,FR,HD,KE,LT],[CI,FL,FR,HD,KE,LT],[FL,FR,GP,HD,KE,LT],[FL,FR,HD,KE,LT,MM],[V,FL,FR,HD,KE,LT],[DA,FL,FR,HD,KE,LT],[FL,FR,HD,JH,KE,LT],[FL,FR,HD,KE,LT,MP],[AA,FL,FR,HD,KE,LT],[AW,FL,FR,HD,KE,LT],[FL,FR,HF,JH,KE,KS,LT,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_1 : LevelN true n33_T 7 n33_d7_1 :=
  levelStep_fast (nl := 443) (nx := n33_x6) (hintZip n33_h 4587 (hintWords 32 102 [0x1bfffffffffffffffffffffffffffffffffffffffff47d1ffb5bffffffffffcfd7ffffffffffffad7ff9ffff0541507fe0ffc1ad7ff5fd7fffffffffc1fffc1f,0x3fffb7fffb7ffffffffffedfffedfb7edfb7edffdbfffffffffff6ffed6ffedffffffffedfffedfb7fffb7ffffffffffff6fffffb7ffffffffffffffffffffff,0x400000001ce738042008005004039c4039c4739ff5388e2b98e2388a7100e7fb7edfffffffffffb7ff6fffffffedffdbffffffffdbf6ffedfb7edffdbffb7ff,0xe7a0139ce5200512739d252fd26a9934a2739ca40939ce92a6a5aa4a73a7e0f801fffc0a39c0a02811501314800a0252001ce738802008e23804011c4710842,0x14210045000aa00a22f94002c54011ce73800001ce73a409024e93a4a928000003e0000e739c0000009480073a4073a4e73d4e7498e74d0e901ce7c9c00ce415,0x7c00f941f07c1f2801f0001f0001ff8000f9f2700b22008e2a0322ce445388e7108a2a885f0141917f25c805429c473945f118461144738805000a051ce0,0x2b5a0c75ad019c82873d0a5ffc11880cb59863f92a2b8aa412522ad7e4a9c47f8aa721fe0f8000002b5ffeb5000009ffe5a96a5000000026007c1f0000000140,0xc739be71feb5a9ea7ad7e7f9fffffce719ce7067203fce7a1cf4a5685a154afed4118ea1ffff1044155196b38c64384e1390fff9e87a1c21a8ff41fcbf2d6bf,0x6719c671c4e3198e739ce719ce639c6739cea39ce339ee739c7ff8fff1fc7f19ce3ffffff8ff5f8c74f8ea3afc7fad7e3f8c7f1c46388c63affe3f9be7f98e3,0x33fc8285997e6317e08fe206ffff6bdadfb5bf6b5edfffffffdad6ffed6b5ad6b5af936127bfff87c7f1fffff8fff1a86af8ffb57c6318c75fa87f38ce3a9c67,0x1ad6b65f92648e4a5c94a12949d27490d949b297ffff8bec10bff123ff4084cffd9ffffff47d14a7e9467ffff8be2067200672034cdf07c00f822088220883e0,0x2526c80b58006590cb010c621be402d60fce7f218c41d563300601808018c0418060f80cbc93265808631c8737c80010c6f90c6290038922301390949ceffdcd,0x19c80c739ce7f9cc739ce7f833bc828739ce729ce739e863500a0014089ce739c0739ce701e208823302a20e73929499273bff735ad6c9b294a5094a4f94a4f,0x275640100033098260fc259fc339943f04c1109f710079c972527cbf24cb92e4a1293df294a4e77fee939d26b5ad6ca4d6c8e7c9ce73fc0739ce739c0739ce7,0x3e5fa4c6327e500120f801f047e0fc41104411881314801188131480005002ac8021c8406084c1083390054a0fc21f826007c01d801b88031084110441f07c19,0x3200672034cdf07f39f83f39ffe637c1f003e08fc1f8822088220883e0cff200672034cdf02725ce53f07c1f49e674ffff498c64ffe04ff25ce520f83e999669,0x298a80f8322fe4b900a8528a6528be2308c228805003e08822088840888a007cb18805f07c19164b900a85388e528be2308c22880017c05044512c402f833f,0xb5801906400000190640007ebfa80190640004cb32d7ff280000001300000000a00000000000f80000000000000d8015000000440000000f80000033900b22,0x1710016000be627cc200086ffcc619866294c5318c001b391e7250007f528a6298c3facab1d4ab594b1014112c4031fcd4310422144637ca6114860181f29804,0xe70fc21f945fffcbf1143f07c1f2fc0106f66ffcc619866f98bf318c628febaac75fad75f8c7f350c41089f1193f4984b58006ce479cfc001fd4af98a630231,0x3fbd801fce7f9cfc00ffcbf31bea500138c63f0001fffd34fd0004aa6afffffffca5f954a2801fce4b9c9400ffcbf318aa52bfb2ed5bd96652c405044b102941,0x37f5fe6bfc415047f1057e3184c7f9cc1ffc860dc2627c860181ff980407e8637fe632d6a9abfffffff2ffea2a8aafee7b56f7f9cfea504e70fc21fd0bf4fd3f,0x3ef6418d6b1909425ffffff709c2fb3ff971a8e7f9f635f06ca0d6b11fe1be69a8df31bff1ffe61994630006ce479cfc00198c651bff37cdf2fca3faeab1d77f,0x3fffb3ff67fe8fa3fffa18cffd8c62188fb3fffffffffcbf2b3e699bf1f83f107e208fc1f07c060181ff83e5997e6317e08fe20fffffffd824a44d937884320f,0xc637fe6318c637cc0003f39ffe6318c6298c631a3507e20d1a3100231f9800344008fcc0046a0fc40601806318c6000c0018c03181e3019f630bff958c67fff,0x18c6310d437fffffffffffffffffffffffffed47d1ffb50cffd9f6319f67dbf6218cfb3bf67d8c633fffffffffffffb3ff67d1f47d0c67fed6a10c67d8637d46,0x18cff7fdfffffffffffb3fffffec6319f6319ffffffffffffffff6318cffffffffffffd9ffffff67ffffffec67d8cfb3ecfb3ecfb19f633ff67ffffffffffd8c,0x3ffffffffb5adfb7ff6b19ffb18de15bf6b1ad695bf6a1ad6fdad6b1ac6319fffffffffff6318cfffff67fff67fffffd8cfb19f67d9f633ec67fecff7fdff59f,0x1a86b5bffb7ec698c337c7f9cfe331863a83e30186018fe600c7507c60300c03000630066300c6054c03194331be30006637c66314601ea261c47f01866319ad,0x14affd5f31bf18ffe0febf1f8011ffc1fffc00544119823302a2057d4a503ea000c0303fff83ffffc0ad818dffffffffed6b50d6b5ac67fed435ac6378d6fdad,0x2739967f04c118ea338800a529adfb4adfb58d6a3ed6b5bffffff697edffdad6fdbffb5a86b7ed6b58cffdac6a18d631bc003e632be6ffd4637cdf57d4afabe5,0xffe31003ff07fe0300c02ffff2ffe007c00ffc06328c69cd4a9fcc6fc7f300271003f1046608cc1f88140029400180607fe0ffc13f800004e66318df9967f,0x3f1f83f107e208fc11f83f107fe0ffc060181ffffff01a66fffea9aa7ffffe6318dfffff32ce7f2ffe6318df280008fc1f883f1047e08c7ff0035f8c4008c7ff,0xb3294bf298c6314b1f80b1016208fc118fca007cb18801f07c060181f003e5ffc002fc1f2a8aa294bf298c6314a0003e028231d44b1003e5f9a66ffe73ffcc6,0x631fc63294a32c47f2807a2c4601fcdf30cc6194a6f94c5180df28065f96b3affe5997e5a9660982a0a83e507fe02fc1f283e5017e0d68a0f83e001a66ffca5,0xa6f98c6318c5316b5f96ba344c0344df300c6318c6316a5f94a6318c6300c6300c6318c6318c6378c630cc3294a528cc6314df2a86a2947f28cc630fe528ca5,0xc6294a5314c6318c5a94a5298c6318c5294a5298c6318c6318c6318de31be631946318c6314c6f80c689b5131806018c6318063194631be6318c6f98c637cbf,0xbf283ff2fca0f97e5f9866f8fe5f94c5318c518ff5f8ebf18c7f18fe5f8cbf37cc33187f29bff37ff5ffd4357fe32946631803d47e388fe0f8c06f8fff00cc6,0x14a54d40fabe052bff54ff3fccbf9cfeadabea57ca552945514a52fca5f94c5314a55294afa8aa5154557caa294aa2c55f280ba2c5402cd4affffff94bff97e5,0xbf997eada94afffea51bff3294af954af814a8ff515281f0295f9a81f52be652be6ffd4affd4afa94a57d4557cbf2c55ff83fafc7e052bffffd4a5295352a6a,0x15f9abe5fa8b352bfffffff2ffffffff3294bff9be6fffea52be0fce2ad47ea04c1ffffff07d5ffa94552bea514a52abffffd4a52953528aa5294affd53fcfe5,0x66f987f197fff9463ffeaaf8eaaf8e631fff31c47ff807afc46018ff5f8eb33194637c66f987f180dff807ff9bff37ff5fa95f5154a514bf2fcaafabea57d53,0x3e6318c637d4637cc6f9be532bff518c6368d1303f1ffcc032bffffd46318c632aaa52946303e6f80c637cdf318c6318c6318de318c650d46318c65287f52bff,0xc0300c6318c0328c637d4357fea198c31ffeaffc6a528631cc639a943528dff98c33187399a7332b6a31bff50caa50fea50c03d47e388fe0f8c0650e6a00cca,0x7d8d6311fff1bfffd8d6b546318c637d4affcc6318caaabea518c631be6a9955afd55318c6318c6318c6318c631bc637cc6318c5318df318df018d136a26]) (hintWords 512 56 [0x200d0863421108c4341a0d0683420134844226908ad58210d2ae482455aaa46241208d542353c8b4e22d348d53a91228e48871208d51245408c48179145e45,0x1a0d0d6621a100c4432110c84422120885591a0d0804220108c4423110884432110d04422110884422190c864321208844220102aa43201008442201008040,0x211086842211088442211088442211088442211088442211088442412088c432110860401810c8156360c08c824111880341a1886843310d0c434410d0c434,0x1389c4e271389c4e2713c084e1917d6e0551a40b85d50a50bab48241100804020102ae432010104821a10d004321a0100821a10100402020084421a1088442,0x3f180ee773b980ee613c9e4c35d2a152c060ab180c060308c0c26030212be603b980ee772a152aa6030180ad5eae950a9542a1529348ae09c4e271389c4e27,0x3d9ed205f2f85028901a188c462310381d622d1acd63b1dd891c190ca3ec28f471ecc462459ed148aafa2d148aac906bd583f1fcfc7f3f9f8a8543f55cfc7e,0xbc5deed754a86698950c992e8190cda6e772b25c6e0640cdbedd6db6254334b4adaed4190c866c769150d6d0350cda033671ad9ecd650cd8ec9631a8d4c462,0x140b70663b28a05028b70a05028c10a13a9dc0a753a2512daef76d4ee02ff64bf18c8d7d31daad97c341a0d068178bc328fbd8651c190cde85e19325e4c819,0xc0dff0ea030180c060180c0c060b3d8f0d85b15e6e82d16a793c2d16a785a9e170bacc2d16dbc5a2d16a788c2d14612fe4616da45a2d140a0c663140a05028,0x70c01c62310d150a8c62a14e6b358ec765ac65351c8e8b064328e0ce2f1589470671019310ccc4624fa7f0ca24f8d0c4623118b0a6030280eea03ba8142a1,0x1a0395c6219988c462211d8844219968b5902e1686834310ccc4621998868ad31188ed93c9647218fc7635522f8baa5205f2fa406834310ccc462199881c34,0x598d0c4ae599896662312ce3062312ccc4b331188c46231188c462311d8c45c2e170b85c2190cb85a2d644b85a2d168b45a20168805a598d06862570cd6662,0x402d100b4402d100b4402d10080402010080401d900422110884422120084425a108848021108b85c2e170c45a2d168b45ac9170b45a2d168b45a599896662,0xc91432190ce6b32190cadd6f985c2dc683431188844d1b1373197cb2463291ca6545eb55ae516cb51a0d09a3326988c44320038b4402d10c81932e168b4b4,0xca5433a0cfd3d26930c86432190ce533c2f2110c84bb5de7578bb200d0844d199341c62311209048ce920919c241209048cd9185e4824120914e241209048,0xced367b2d8ec2a6954ac7cc8950c8673419c406432950cebf3daed6eb32babd56a751a7d369749a3a92552b1e179912ba2d0a552a190ce6432190ce203219,0x12c739995e5f2b93c8e3f1b8bc41299b8666e10948d21e0e7c8da3e018f7fbedeedf45a1a8ef3771c178bf75b9dc11a41b7470643219c40643219db6d45e19,0x241209048241208a45229157abd5eaf7b5d9177608d23eb8a32c28c70a051a61406451d6ea8a0c7d4e9f4ba3541289645bd12e8337b8d2e904a9de873f9dcd,0xd38b45c9ef291bc846e6f8fc446230b73de1f01185a48241209048241208a454ba5d2e972477fbc48ee923b848241148a4824123b648240b891d1e25449048,0x241209048229148a45f3767a7c6e6fbbdbecab554603093497d7ea186fc6198c8653d3e8c66eb69af18283cfe6e97148c46174937c2e16e5c5b8f16ee45ba8,0x317a068331a27fcfdaea15a4e56187cfe44824122ae48241208a45240c3e248871209048f812090482412091ef])) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7_2 := [[FL,FR,HF,KE,KS,LT,MX],[AN,FL,HF,JH,KE,LT,MX],[AN,FL,HF,KE,LT,MX],[FK,FL,HF,KE,LT,MX],[EX,FL,HF,KE,LT,MX],[D,FR,GF,HD,KE,LT],[D,FR,HD,KE,LK,LT],[D,AO,FR,HD,KE,LT],[D,CI,FR,HD,KE,LT],[D,FR,GP,HD,KE,LT],[D,FR,HD,KE,LT,MM],[D,V,FR,HD,KE,LT],[D,DA,FR,HD,KE,LT],[D,FR,HD,JH,KE,LT],[D,FR,HD,KE,LT,MP],[D,AA,FR,HD,KE,LT],[D,AW,FR,HD,KE,LT],[FR,GD,HD,KE,LT,MQ],[U,FR,HD,KE,LT,MQ],[CI,FR,GG,HD,LT,MQ],[FR,HD,KE,LT,LX,MQ],[FR,HD,JJ,KE,LT,MQ],[AP,CI,FR,HD,LT,MQ],[AB,FR,HD,HF,KE,LT,MQ],[AB,FR,HD,KE,LT,MQ],[BX,HF,KE,LT,MQ,MX],[CO,FR,HF,KE,LT,MQ,MX],[FR,GE,HF,KE,LT,MQ,MX],[Y,FR,HD,KE,LT,MQ],[CI,FR,GQ,HD,KE,LT,MQ],[FR,GQ,HD,KE,MM,MQ],[DA,FR,GQ,HD,KE,MQ],[FR,GQ,HD,JH,KE,LT,MQ],[X,FR,HD,JQ,KE,LT,MQ],[FR,HD,HF,JI,KE,LT,MQ],[FR,HD,JI,KE,LT,MQ],[FR,HF,JR,KE,LT,MQ,MX],[FR,HF,JR,LT,MQ,MX],[FR,GR,HD,KE,LT,MQ],[X,CI,FR,HD,KE,LT,MQ],[X,FR,HD,KE,MM,MQ],[X,DA,FR,HD,KE,MQ],[X,FR,HD,JH,KE,LT,MQ],[G,FR,HF,KE,LT,MQ,MX],[I,FR,HD,KE,LT,MQ],[I,FR,HF,JH,LT,MQ,MX],[FR,HD,KE,LT,ML,MQ],[FR,HF,KA,KE,LT,MQ,MX],[L,FR,HD,KE,LT,MQ],[CI,FR,HC,HD,KE,LT,MQ],[FR,HC,HD,JH,KE,LT,MQ],[FR,HF,JH,KE,LF,LT,MQ,MX],[FR,HF,KE,LF,LT,MQ,MX],[CB,FR,HF,KE,LT,MQ,MX],[FR,HF,HQ,KE,LT,MQ,MX],[CI,FR,HF,JH,LT,MQ,MX],[FR,HF,KB,KE,LT,MQ,MX],[FR,HF,JH,KE,LG,LT,MQ,MX],[FR,HF,KE,LG,LT,MQ,MX],[CI,FR,HD,HE,KE,LT,MQ],[CB,FR,HD,HF,KE,LT,MQ],[FR,HD,HF,HQ,KE,LT,MQ],[CI,FR,HD,HF,JH,LT,MQ],[BX,HD,HF,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_2 : LevelN true n33_T 7 n33_d7_2 :=
  levelStep_fast (nl := 443) (nx := n33_x6) (hintZip n33_h 3935 (hintWords 32 102 [0x3edfb7ed6b7fffffedffdbffffedfb51f6fffffb5adfb7ff6fdade34bff959fffd8c631886a1bfffffff97e5ffffffb51f47fed433ff67d8cffd9f6b5ad633ec,0x3ffffd1f421084210847d084211dff7ff6fdbf6fdbfffffffffffff7bf6ffed42108421084210d4210d42108421a86a1bf47da8fb5adfb5a86a1a8421a86b7ad,0x108421084210842108421084211f47d08fa108421084210842108ff7fd6318c6319fff58cffffffffffff7ffeb18c621084210847d1f42108421084210842108,0x7ef78bef9543514a3f947ef78651946318c651962300e2300febfac6b58cab2ae2302e2b00cbf2f7fdfb18c6318c6319fffffffffffff7bf6318c4210842108,0x3c637bdef78c6344c0f47c0378caf78dff78de37fdef1be5f97dff7bde378be2d4b58f8068981ef18de294a5f7bde8f8068981ef18def7bde318de1f865294a5,0x65197ff50d5ff8ca51fbde00e2388c03fafeb1ad632afebffeb11817158066f1bc5294be2fbc6f78a5297c6378a5297fef195ef1bde317de07a268f806f7bde,0xaa528aa294a5f94bf2f8be294aa5294a52945515455162af9405d162a017fb57d5bfeffb2ecbb897e506fe58941b2fcbff0fdf1fcbf2f8bef78a31d47518c63,0x3eadef7bdef7b56d51f8151503ea57fca57fdffa95ffa95f5294afa8aaf97e5d2a2a07e3ffa80a57fea5294a5294a8a81f8fc0a57feadef7bdef7b56d5f52be5,0xa52fffeffbfffa94a04e2a8a813da95bfeffb2effbffe71f8371f836affd4a2a95f528a52955ffa94a5294a5294afffea57bfff294af954a02a3f8a81fdabea,0x3def2943fa95ff8fdff0fe32ffff28c7550eaa1cc6398e2300e2300c751d7fb5fd4b1ed6bd8e2302e2b00febfafffafd4afa8aa528a5f97e55294a54d5351545,0x16afac6b58f6bdad5b544605c5601f95ff78de37beaf7bfef7fdf2f95ffabc637a3e07e3f0795ffabc63794a52a3e07e3f07bdfffbc637bdef78c637bca1abde,0x155ffbdef18bef1bfef181e89a3e01bdef7bde31bdef7bde318d1303d1f00caf7bdf50d5ffa87ef0c6af8d4a18c631a86af7bff50caa50fea50c0388e2300f6a,0x2b08481204812156b1045609481c04805e49958098c06d62145f27c4520cab194a3b0c2418c8328c51200711808af7bc6f7bea57ffe378de5294af78c6af955,0x4418c8b22c8220897ba4a4b12f7b908320c875aceb22c822089b5ac4711c441088352c6a50ce33906320d43101672656721ce7c1c8511c9f11c8019c9119c96,0x1c775dc60b8e171bde3502771dc5084e70b8217195ef28d109dc77002139cea0b8217294a5516ba25691244912c8b26304c1497b8898494832ac6528ca328d23,0x3e1f98213042036439f0026304e1304c1b84def183ff869f0dc3fa04a5b50a137fdef9835ffea1f843f8841589401294a53bb213b80139c27304e7085c1719c7,0x42709c2709ce715ceb389673bee209c9709c271bde3244912449118bef14c5294a24a442709c2709c63244e139c270a8e13ae22b92eb89c270bf7718c1f1821,0x102f856109024f8481f93eb58822f84810907f58fff1fc6120c641946200724c8404f84e4387e4ffc850fc9809c801c491180827396e1384e091ce23be528dc3,0x1b284a1273bff73a4d6c249942509425094a4e93a4d936424204287e088221014050441108420511442f94a24090280bf0142021210242108422084411082048,0xbf17ec210842294a5297f6b7ca2114452881fc8b3f00bff388fff8be2308c2f88a2f8ae23881f88a3f00bf273bff749df9265c9725090a5293a52fba526b64d,0x12928945da8a55252a508451252215942151290882232d62738971084520849488a51946216c5f09c411082128456112c217c2412845b7edf17c5f1585f288a2,0x1224892148ac1b0421084b6126c9284a5294a528425125220dac1a26890a429b59250d937b50292a4a94d93616c531253648922b15291245615856b5842108e2,0x14257c42ffd6b139c2108e41184217c42f8c62b076108421f8761084210da8108a813056173ac4086e1092c409821b8438204e1b07ffb04330fd411d8610fc3f,0x9f18e648900388c0419462709c21384e1384e739cb709c270ac4739ce2588e2b9d6738a47384e125cef94a27384270dc316c4710be2f88e238842108421084a,0x132e4b9284852949ceffdd273a5273a4d6c9ad949ad91d6bfaf64dac82390e220179265602184721c5721ce49ad62f88e2f905f1130428b022907f58ff319c7f,0xbf39fea108a22a851102d15005cff042ffc4fe71ff97e5c9724290a5675beeffec2771c2709c2939d26fda26f78def5af6be4d6c9ae68bf2fcb92e485214bf2,0x42508a65ac4e77c8215c42209291146317c823885f108e411fe7f8b62988e2f945b117e2b1c4210840b6459b0056f9c473d856118461144717c571144a2ed45,0x12928be2f8a85fa4e938b62d89293a44911ca9489225294a528e949d4212849488e238ae739d2749c42108453892749c4711c42a25221084528b62f88e2f8842,0x4738b7fdfc4239fe7a63e2a094a3fd4afa95f32d67738810931f387ff3fc6338b629a44912449128bb514aa108a24a4534ed34489273a4a9527e2f8842108a2,0x82f900b58a82988821107558cc01806020c641806202f24cac04308e438be40008616086164801c4911809c839dffb9adfc932e4b9284a52749d26c9b23ff7b,0xc739ce7f9ce739fe0def60a1ce739ca739ce7a18c5028005022739ce701ce739e20882208839cfcb92149ceffdcd6b5b284a4f94a4f949b202d6002c8b010c2,0x31084110440006427d802000661304c1f84a5a06d3c8400886310079c9724ffc932e4b92849f2949ceffdd273a4d6b6526b6473e4e7380e739ce039ce7018c0,0x3fffc41100ea330a8948842139d4150441088b4a44530ca310b2200ac2a084210042f889e1080220a2200001d80213040108420dec01dec34084a09801f00411,0x24e949b26cbff1252274b88809f084a12ffff4fcb8e17d8d4351280bfff98c2b1840ce40211ac6a50d41504e704e70fc860dc2627c860185ff980412fff354df,0x1b2935b2e73f29485273bff749d2935ad6ca52e4a4f94a4f94a526ca52125304439094a5084842f884e13a1ffb5ad4360e77d2e6b6c9949329725c9425297dd2,0x4e1384e738ce7192e1384e4fdd2726c94a78942449839d0926494fd294fd324bbe94a7fffb52d43a507385ffa7f2e49ff9265c9725093e52939dffba4e749ad,0x4e284494a4491085ffffe204442ffc4e5ba8efb8247388e4ffe370e80765c2739df73ace259cefb889701d1709ce5b84e13857739c5239c9739c92946e1884e,0x3e028840288002fc02100a2a7c4e72dd4751d4215ce7148e709ce77fffa7c6e1d1db738ee73ace7388e25ddf739c01644e7384277c5f1045f088211182ef8857,0x33900b2200be2f80191672017fe517fe517c4517c451005917c5f10842114a201400283e0]) (hintWords 1024 51 [0x6c320820c0307a86c0c03031c340d062188340d0340d0341084d1084d0384310c421884227c9f7a4a227c40100340d0620cc620d00e27c620cc620cc6218834,0x5a168421080e10842108421684016843101ef1705a168421084210842108421080e108c80cc82208822083b31c3b320c77ac3d0ec3b31c3b20882108420d042,0xcc330cc332068142e8120318c6318c630be0218e01801ff7f9fd7f1fb7e89d274630949d7e5f87ddf67d4257d02518cc918c5c1705a1685a1685a7c85c1685a,0x302821083dff7da0e3260d325fa8309e278630b89e278c9328ca328ca328ca82e0a32a09328ca328cc330cc330ca328ca820ca3282e329fe7d4ca32a07328ca,0x350d46c1b01705c350d41605c168420680430858ca328ca328ca0c215330ca32a14328ca328ca328ca328ca330cc330cc83e05801f77ea1384a11280a0284a1,0x3c0f06318c3c0f0170f03c0f03c05c3c0f017f4c1705c3c0f035860350d40d40c350f9020f01705c1718c171f47d1f41705c170581705c3505e170d43505c17,0xd50f3d405a1a0f83e0f83e0f8170f83e0d4350d4350d435418170d4350d435414350f83e864161b06c0f8160d43c0f03c0f03c0d43c34c300c03b18c6334c17,0xd83621f3603487860183d7f5a1f878350586018060180160661b0d61d0d61d06435870358721b86c350d43c0f03c0f03c0f03c0f03c0d43c0f03c0f03c0f03c,0x3b0ec3c3883c3883c38435380e03806b0f03c0f01708c230f0580f03c0f0df37c1605c3c4203e05c350c43141c350d435410350d5010d50008c233fc1718862,0x3883c0ec3c0ec3c])) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7_3 := [[CO,FR,HD,HF,KE,LT,MQ],[FR,HD,HF,KB,KE,LT,MQ],[FR,HD,HF,JR,KE,LT,MQ],[FR,HD,HF,JR,LT,MQ],[FR,HD,HF,JH,KE,LG,LT,MQ],[FR,HD,HF,KE,LG,LT,MQ],[FR,GD,HD,JH,KE,LT,MQ],[AS,FR,HD,JH,KE,LT,MQ],[AS,FR,HD,KE,LT,MQ],[FR,GW,HD,KE,LT,MQ],[BS,EM,HD,KE,LT,MQ],[EG,FR,HD,KE,LT,MQ],[FR,HD,KE,LT,ME,MQ],[EH,FR,HD,KE,LT,MQ],[CI,EM,FR,HD,KE,LT,MQ],[EM,FR,HD,JH,KE,LT,MQ],[FR,HD,HY,KE,LT,MQ],[FR,HD,KE,LT,MB,MQ],[FR,HD,IB,KE,LT,MQ],[BS,CI,FR,HD,KE,LT,MQ],[BS,DA,FR,HD,KE,LT,MQ],[BS,FR,HD,JH,KE,LT,MQ],[BZ,FR,HD,KE,LT,MQ],[CI,FR,GF,HD,KE,LT,MQ],[CI,FR,GF,HD,LT,MQ],[FR,GC,HD,KE,LT,MQ],[FR,HD,KE,LT,MI,MQ],[T,FR,HD,KE,LT,MQ],[DM,FR,HD,KE,LT,MQ],[FR,GF,HD,LK,LT,MQ],[FR,GF,HD,JH,KE,LT,MQ],[FR,GF,HD,KD,KE,LT,MQ],[FR,GF,HD,KE,LR,LT,MQ],[FC,FR,HD,KE,LT,MQ],[FR,GP,HD,KE,LK,LT,MQ],[FR,HD,KE,LK,LT,MM,MQ],[V,FR,HD,KE,LK,LT,MQ],[DA,FR,HD,KE,LK,LT,MQ],[FR,HD,JH,LK,LT,MQ],[FR,HD,KE,KY,LT,MQ],[AE,FR,HD,KE,LT,MQ],[EZ,FR,HD,KE,LT,MQ],[FR,HD,KE,LT,LW,MQ],[FR,HD,KE,KK,LT,MQ],[AO,CI,FR,HD,LT,MQ],[BO,CI,FR,HD,KE,LT,MQ],[CI,ER,FR,HD,KE,LT,MQ],[ER,FR,HD,KE,LT,MQ],[CB,CI,FR,HD,KE,LT,MQ],[CB,FR,HD,KE,LT,MQ],[CI,FR,HD,KE,LT,MC,MQ],[FR,HD,KE,LT,MC,MQ],[O,CI,FR,HD,KE,LT,MQ],[O,FR,HD,KE,LT,MQ],[CI,FR,HD,HQ,KE,LT,MQ],[FR,HD,HQ,KE,LT,MQ],[CG,CI,FR,HD,KE,LT,MQ],[CI,FR,HD,HW,KE,LT,MQ],[CI,FR,GP,HD,KE,LT,MQ],[CI,FR,HD,KE,LT,MM,MQ],[V,CI,FR,HD,KE,LT,MQ],[CI,DA,FR,HD,KE,LT,MQ],[CI,FR,HB,HD,KE,LT,MQ],[CI,DE,FR,HD,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_3 : LevelN true n33_T 7 n33_d7_3 :=
  levelStep_fast (nl := 443) (nx := n33_x6) (hintZip n33_h 4327 (hintWords 32 102 [0x1cb74dc77588e712c477dceb39df239c97092e77ffffb9c08b86e1cc4e72dc2709c1215ce7148e139df2946e1884e1384e139ce2b9d7710ce77dc41392e1384e,0x4e50ace538a2115421384e1384e1384e1384e739cb709c270ac4715ceb39c523ae4715ce339c5239c2139c24b9df295c2139c21386e189db71c0ecb84e3b9ce,0x3e94a7e9fa7ee739c94fff14a4144a68eb889f77d344d1ce71ec7b09c2709c2759db159c5159c711dd6159c5759c57145b158471384275be25176a295473a9c2,0xce3b824738967389f751c31d5612048409164590242108120a8459164c0496212c42509f20c6318c8418c8418c89ca409127e2725c9a2689a26964bbe94d92e,0x56115c2c09c5294a52fed6fb842708a5101d9165c015dc711dc6161c6719c7715df17dc5101d1145c0153eec39df77ddf709ce73b0e151dffd3f873be57396e,0x1c27085c1705c17145b104470b821701d90e5c00d9c709dd60d9c6719d871ddf0d9c50a8bb514a139c2e085c22a851081d170036fdbe2709c2709c51145f,0x63010601880bc932b012a2390e2f900021457218512007124460200000080200aa2aa4491244912449100020004000a60108421140202409024090244928137,0xe739fe739ce706720a1ce739ca739ce729e85a940a0014089ce739c0739ce701d40501530294002d6059164a8882f900b58a8298885108a41d563a806018080,0x1c84390802108419c8025528a1a042504c009802002801504205014000321ce40100033098260fc252d0275442004427500273e4e7380e739ce739c19c80c7,0x4a552b415055afffffc41100eb41996b304e70fc950dc3527c950545ffd40410c75a8a821084528d291996b150541104220c6948b2200942a084210a2207c42,0xa028005ac0b22c9f27c805e4995809529c87294800100b580a5294a4f97e4890df296e428cab1fea500c030100318091200711808300c1ffffe252840ce402,0x221f940029d400a80a01cf939ce039ce7380e739c19c82e731ce739fe7f9ea739ce70672029ce739ca729ce739ca5295405001fda81139ce7380e739ce03a80a,0x894dc4920c624c489025374a40448001c8021c8415086a10fc050643fc972008001984c1304a10672028545504a1096213a8a528405000a00cc002a80150420,0x12a4a409ca4a9a27e94a4004a4b14a7e9da4a14a4a74a4a90a5292a62949d292a5204a6bffa529297f52d4a918d204e53f4a9254a520025258a5264ad2549525,0x3b8c0088c000007ffffff52be0ce41ffa95faa4a92d6bfad6b5fcffffc415017f105063a996b304e7092e1f8664f948505525f940448c75aa929494bf99665,0x861106320c6420c6459164110443088320c80000001807f1fc6000005294a3ffc6018003f800018005180a318c0328c030000300003000a3380e3000a300e23,0x6320ca31449f2807a2c4602516ba25691244912c8b250a429497b886558ca5194651a46220c645916411044bdd37bdc8320c8b22c822089720ae44ac8b25094,0x28739ce7b9ce739ca7a7fe55294a52a2739ce701ce739d5ffa94a52a815842409024090ab58822284a409424f80abc93f92ac04a143f290a510cab194a328c24,0xeb22c822089b5ac4711c441088352c6a50ce33906320d43101672656721ce7ffce429c4019c9119c873e4e7380e739ce739ffbfecc739ce7f9ce739fe7def7b,0xa5296e94dc494884528a81a043f0fc34087e1a1685094b4286940d0252ffe5ffc34284a10fca529414c8734004a50d02609c3f0dcb409e86082910c4a009d6b,0x84212e42905f2508b22c9f0909f3909f213e421c84f90852102418c631908319083190def1926499374dd224892248ae54985e150a22945fb9446308c5f78a6,0x26d989b3500121a810d4c3a8cd10440422c8b2789e21084210c4f105e278805909e5909f26c8420084c909e2100421883190632106322d645909722c8b20884,0x132ccb731ae000000f80009800000000018000001f000000000000260380e000220000c000220003e0000000196ba18cb5ad622088615054084c0ce40139c20,0x1294a7e14a5294fd3ff9529aa92998761f8421084210a43f0a4220842231821f78214a7e1084c1084a1088252a821288a1a84bf09420000000001735cd3b8000,0x294a53549522d8be238a82a08414a42210842114aa108a6178494fc42f884130442084a22893e499224ed3f325274a4e94fd2949ce94fe89324294fd3ffd13f,0x28137bc60d281bfee12d3e509bfef7cc1ad6950dee10cee1afc34afea9da7e9a0529f85210a4214a5294a5214ffea4a6744993e485344a4c949d29fa5340a526,0x39f002630426098c109821304e1306e137bc6f869fa07e13d3ff286e10dcdff7be60d6b4a86210563f006e10de95fd4c60f8c10ecd70982709c21307c131837,0x1ce139821304c73042709c26f78d409ce70dc21b995ef28c139cea0dc21ba94a500273e42739ce1b9c270dcc709c2509cf409ce009cf109ce6307c6080d9,0xe73802139cea0dc21ba94a500000000001ae6b8000014a52dcc6b8000003e0000000140000006000a0000000000000000280e03800088000300002800088000,0xa1a5c370dcdff7be60d6a5a862105625006e10dca5294e7c84e7004e709cc139c21304c609c270dc26084e109bde3502739ce5084e739437086e657bca34427,0x462fbc5314a5289291092248922498c912449308c2a5c57b88b715c5717ff7118c1f182036439f002630426098c109821304e1306e137bc6094b428681294f4,0x621886220c641a4622104310c4310c6310fe320c0324463a908921063fac6b22c9f24c84224801909f19164593ff213f4210a427d241922421bde3244912449,0x6439080000021887510c531804014c5310c4218c001800300c1518c6018c00f8c40180401805319c47180551807118071180571804000c431886318c8448c6b,0x24090244ad344d121205241fd63ffc7418483190691d00bc932b013ff0d284ffd201c4911809f2112420c6b22c9f0909fa1084490641916459044a109f49064,0xe239c421084a5294a544e711c403a8e739cea10942528425acc425c4220be22089fa11224892910842ffc621d46316c53f884239c9fa10421084a14e8158424,0x9119c942112420c6b22c9fa10e721084490641916459044f909f49064193e421c5939c4039ce739ce716c5b3984711c5f3fc4711ce23fcfb16c5711c4711454,0x220892248bff18c751885f17ff420be1208471082117c5f3ad675916439c873912b4ed2749c9f4906a58d4a19c6720c641a46a02ce4cace439cff3928748067,0x2810fc3f0fc21f841fc873f007ff0fc2609c250fc5f17c22fd0220844609c571143ffffffffc34fd03f087f1083f1f8022ffc4227fe432d62210971084520929,0x452104b211625888b591295896b4ad225986b18beb22c0b209625ad795ac4b12c4b310892106302c84fac9f24c842248320c8b27c9427c84f248320c9921281,0x1344fd294ffe348ebf4ed374a4e921d29fa49fa25273a5254a5334a922a24544844117cc25fd6212524b884229042114a3f88bf10c42d8be1388221043f1084a,0x3e9da7e14a6874a4a94a669524c949d24ba53f49054a2522108422945b17c47150421084a114cb58929f9042b8844108a318be2125693245748889fa494a2529,0x13b499294813148129ca4974a40920a895ad22108494d0541104222d6530ca310b2200b62a08421784214440a52894a4294a7ff32569126844a6e249129a8c69,0x1a86fad29499294d4c24fd344fc894dc492253518d200253fca53f]) (hintWords 1024 51 [0x6018060182218822488c66882228862005c3c0f03c0f03c05c160f03c29c630c0300f0300d4160f0170582b3903c0c4310d41605c35058160d4e6398e40d417,0x2b0642a40e2a1c8721c87270460180771dc721c8721ca286fc601806018030180608a5be1c82d8a0726f6270642a40a26895bc1c8721c8721c9bb180601dc77,0x2367d9c53fc978d6342f5088ce320ac2b0ae310adf5710288c630199c3198668b62f8b22b404ff4122e18e2d8b1f418dc25f5343fd064142b0ad048ac2b0ac2b,0xff419059164490dfb739008fdfa7357f4024042242906408fe3e094257323d0963c8ee3a4a62e8e5f9725c88da333fd088e1f871cc330d018ddf77186f1a82d,0x25a094288d49d27649964639625795a55952533fe4040e529465093c237f64e08dd06002308c234d64d08e2708e4c92dfc73e4a92648900238f42b4124891e46,0x9706318c63949ff7482d940ff25e448c2470adfe744bd3fe4f96c9d])) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7_4 := [[CI,FR,HD,JH,KE,LT,MQ],[CI,FR,HD,JH,LT,MQ],[AA,CI,FR,HD,KE,LT,MQ],[AW,CI,FR,HD,LT,MQ],[CI,FR,HD,KD,KE,LT,MQ],[CI,FR,HD,KE,LR,LT,MQ],[AG,CI,FR,HD,KE,LT,MQ],[GP,HD,IX,KE,LT,MQ],[BX,FR,HD,KE,LT,MQ],[BX,GP,HD,KE,LT,MQ],[BX,HD,KE,LT,MQ],[V,FR,GP,KE,LT,MQ],[FR,GP,HD,KE,LI,LT,MQ],[CO,FR,GP,HD,KE,LT,MQ],[CO,FR,HD,KE,LT,MQ],[DA,FR,GP,HD,KE,MQ],[FR,GP,HD,KE,LT,MR],[DH,FR,GP,HD,KE,LT],[DH,FR,HD,KE,LT],[FR,GP,HD,KE,MM,MQ],[FR,GP,KE,LT,MM,MQ],[FR,GP,HD,JH,KE,LT,MQ],[AW,FR,GP,HD,KE,LT,MQ],[FR,GP,HD,KD,KE,LT,MQ],[BA,FR,GP,HD,KE,LT,MQ],[FR,GP,HD,KE,LR,LT,MQ],[FI,FR,HD,KE,LT,MQ],[V,FR,HD,KE,MM,MQ],[DA,FR,KE,LT,MM,MQ],[FR,HD,JH,KE,LT,MM,MQ],[AW,FR,HD,KE,LT,MM,MQ],[FR,HD,KB,KE,LT,MM,MQ],[FR,HD,KB,KE,LT,MQ],[AY,FR,HD,KE,LT,MM,MQ],[FH,FR,HD,KE,LT,MQ],[V,FR,HD,KE,KG,LT,MQ],[V,FR,HD,KG,LT,MQ],[FR,HD,KG,LT,MQ],[V,FR,HD,JR,KE,LT,MQ],[V,FR,HD,JR,LT,MQ],[FR,HD,JR,KE,LT,MQ],[FR,HD,JR,LT,MQ],[V,DA,FR,HD,KE,MQ],[V,DA,FR,KE,LT,MQ],[V,FR,HD,JH,KE,LT,MQ],[V,AW,FR,HD,KE,LT,MQ],[BQ,DA,FR,HD,KE,LT,MQ],[EP,FR,HD,KE,LT,MQ],[CB,DA,FR,HD,KE,LT,MQ],[AI,DA,FR,HD,KE,LT,MQ],[FR,GK,HD,KE,LT,MQ],[CY,DA,FR,HD,KE,LT,MQ],[DA,DE,FR,HD,KE,LT,MQ],[DA,FR,HD,JH,KE,LT,MQ],[AW,DA,FR,HD,KE,LT,MQ],[DA,FR,HD,KD,KE,LT,MQ],[BA,DA,FR,HD,KE,LT,MQ],[DA,FR,HD,KE,LR,LT,MQ],[BT,FR,HD,KE,LT,MQ],[CJ,FR,HD,KE,LT,MQ],[FR,HD,KE,LT,MK,MQ],[DB,FR,HD,KE,LT,MQ],[FR,HB,HD,JH,KE,LT,MQ],[EO,FR,HD,KE,LT,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_4 : LevelN true n33_T 7 n33_d7_4 :=
  levelStep_fast (nl := 443) (nx := n33_x6) (hintZip n33_h 4279 (hintWords 32 102 [0xe43fe84290e4fffe425ef798c839916b59164bdc84b91645904421097b92e427c82f912418c6320c6420c6459164f8484f9c84210a421c84f909f2102419064,0xe721084090641916459044f909f1109f4908320c9f210e427c843909fa2d7ffac8b25ef7fad74a529427cb4ffca41fd63ffc7fa0fff20c641fc745ec9b593ff,0x9e210042188320c86f78c61785415046ffbdf37eb4a8abf10bdef08c23d0e2f98c2a8be2ad4c230bf7b944215c5715c54b896bb908425c8418c6359164f8484,0xcbffd6220889124413069530ea330339004e708022d989b3080121a81082310108b2188b2789e2108431084f105e2248319063201642796427c9b2108021324,0x2252943ff94b10d0a1f84a1f84a1f94a55284ba2cc65fe8b350c6352a606720a1cf4350c6046203196bf90c2b88c412522a8c66f90c711fe231c8732d743196b,0x50000500005000050000007c000001f0000501c070000500006000050001101c00001415043f0fc21085452a8a50a94150425288a22854251542084451285f,0xa128a652882117c052e43fc94a00d0a1f84a1a84a129445294a5284a509421288a5168a528000000000554aa80000154a294a52801f0000007c000140001400,0x210a94a5294139c2a085412a94a09c4711ce73882708ae5388e238819c8019c82b3afc19c8285997e5a941f003e0280a0280a0280a0986610fc3308421288a2,0x21d87e10842108441118210a8250ec3f08421084210842210422088c6087de08421f842130425084412954109435097e1284e13843b0ec21084bb0ef6139421,0x16b10454090a109483fac7ff8e830906320ca3100392642027c2721c3f214a4286e4304e400e2488c040842108822ffc21fac21084a1084a40882528fe12fc23,0x37b09421288a51143f2e4bf294b9087e1fa44912429114a12942108425288a5294a52842512522094a528689a24290a4b44dcb4095254d02b0848127c240fc9f,0x2528825284a10944528a21f9405f96250043f987e10fc5f28be5f94a5f94bfd87610ec3f0842128b6228762d97620845ff94b4287e1f07c12877b114bbd94a1,0x3f429442108e7128bb514aa4a54a108a24a442294aa11a66fd0b32fcc62c411044110441107c1f0180607c1f07c0007c0108425094532944108a850fc2609825,0x2bf08c2739ce709c2739c3b0ec2709fe109c219ec3bd87e7a1cf4084210a94a5294739ce139c2a085419a94a0a769d8b6298929a2449150a94945f488a511762,0x21094410fc41094213043f084c10cc2a0d03b084210fc3b0842108421a50212845f0d03f3043f584210fc810dc2127c8130437084a409c3ffd0219866a08fe1,0x3fbdcfe2f8800fafcbf83ff218c4013fef07def8081dee7f54d5f182608fc60d842108421f8442098c10fbc10843f08426084220ffe1f8661a86bf0a83f0ec21,0x36108021084213877f0fc3b5042008221887610842108800087cb08421084211067f0802088621f8421084211044128420087e108021985410ef61084273877b,0xe739c0a000000000050000000000001101ce73800a00006000110000a0000739c21d84e108421084210843b0ec22d876100021de421084010e421,0xf449e810a4295254949d2716c5b1252748922395291244a5294a51d293a8425092911c4715ce739c4238845388e2388e038000001473a800001473aaa5a941f,0xc7d9cfbd84e721ce127ce73ef7bdfcff3fce7084270d29449525528671a8ea5294a5292749ce1384e738761d8529384210a94a529474a4e139c2a0855b4ed37,0x8749ce7def7b31fe739ce949e8739e894a7e92a94338d4a5294a51fc73085bf84e739ce1f9ce7f842117c22a7d4a51ceafab7fdffe7f9fe739529fabeaf9d6b,0x13f57d5f3ad7b5ec9b593e721ce402f24cac0437ce439ee439c935ae7439e9f27fff27c86ffff720feb1fe6338d4498c73244801c46020e6399d6bd9cfbdfce9,0xe739c000000a0000000000000000440739ce00280001800028000440001ce73f8e610b7f3a4e7487e738421104494a94a39d5f56ffbffcff39ce74a4a9,0x147389473885b16c4711c5b16c4711c420884110842108425294212942128c2f08e2f885f108e111c4208542508e038000001473a800001473a8a5294000001f,0xc6318c639ee6f78d439cb731ae6ffbdf328e755cc6ba8aa29ce738b62d88e23ec5b11ca739ce2108425294a528e739d421284a508c738bc7388e73ffe7114e2,0xea109425285b39c5b39c4739eff388a7128e7128e710b62d88e238b62d88e23884710842108421084a528425284256d6b11c4710be211c82308421286311fc7,0x8611c8715c873926b58a8238be428be2292e4288c22907f58ff319c6a5126350e648900388c041946239ce716c5b11c47d8b62394e739c421084a5294a51ce7,0x134489273a4a952762d88a2114422944a1285fa14a7d9f73dee7f39ff3decb439cbf2fcaafed5f9a8e752a6a9a8aa29d6bdcd7b26d7327c4721c5f2017926560,0xe4ffce10a86339c2708761d84210a94a5294139c2a0855b0ec272842108541504e739ce739ce1384e739cffa1ce2d8a69124491244a2ed452a8422892914d3b,0x42104420884a528e256c5b11c42108421284a1185e11c5f10826088410a84a17c423ef7b11ce2def7b108e70d0e1a5282a094a3a94a5294a32d6739fe4386e1,0x980000000000000050000000000000980e038000a800030000880e0a0000000014a533984204e521485214a52002534527e9da4a1485214a9299a6294ec47,0x1294a6a9a27e9da7e14853f4a669527e9485294fff44ad214d0894d0294a6831a7e9da7e14853f4a669524c948000000000554aa800004d4a2d4b528000003e0,0x1394a681584240928120684a2d740d281a103409001c932101281390e1293f4218272503720feb1ffe3a0c2418c83a0e9120071180814a53ff993e485340a4c1,0x129da5299ffe9f8529a1d29fa4294a669524004a6994a7e9a24c94a4098a4e94e529a25204a4210a5299fc004a69b4852148529481314fd3f0a4290a7694cd2a,0x21a1429fa42198541fa4260868109921a076108421f8761084210d021a0534097e1487ffa04330cd413056108684086e1090a409829b843f224e1a8c61fcf69,0x281081210ef61084273877bdcf7f4953f9fd5357c0b583ff218c4013fef27dea0089dec03183610842108821a07ff0ccc1f0421a042130421386a1507e1d8421,0x210843b0853b0ef614877f0ed4100021de421084010e429d84200a421084e100621d8421088219fc015842108421f8401887e108421084a948661507e908021,0x60200000000001aa6a8000c8005294a5318a000000f80000001100000002200000000340000000001101c07000110001100011000110000000021d84e108421,0x14089ce739c0739ce7882208822002d6002c8b010c220be402d62a0a62218422907558cc01806020c641806202f24cac04308e438be40008615c86164801c491,0x2088220003213ec0100033098260fc252d027de42004431880273e4e7380e739ce039ce7018c031ce739fe739ce7f837bd828739ce729ce739ca7a18c502800,0xc206720108db32d74a1a82a08c609ce1f90c1b84c4f90c030bff300825aea6fffff882201d4660003b00426080210841bd8025deca1a042504c00f802088621,0x3200000001aa6a8320000132ccb5318a000000f80008800000000000000440000340000000001101c070001100011000110001100000003ff3185b]) (hintWords 1024 51 [0x26b18e6a9a5029926899e6698e6295e01750c5316413150195901996463fd039926398a5c9866097e0074d815754350a289324b90d0697a449763e95645414ff,0x2749be6c0a0630a0280a8630a02818c1918e739ba6b18c639da7518e0476183400ff9d0639ce6d9a8280a1039a67296a719c0639be6e9b60375c2f0646318e6c,0x27f0ae070a0990a0289f8630a0630a0630b4630a0630a02818e7b9da0676858158289f5000a27c9e0a09d4ff815d99c8309ee7a8c6799e25b06419064199dc19,0x1dea0e83825dd41a83416837702b0ac2b0ac2b4102b0ac2b0ac2b0ae470ae320acff0ad08a0a0876c2b0ac2b0ac2b0ae7b0ac2b0ac2ba042b0ac2b0ac2b0ae80,0x2873fc2da1a0f798ff0b42d0b46318c280b42d18cff839e56120d7902d8da873fe0c78c2d942867882da128097a81a167a9e68497a448d20b77e8497a448d20a,0x1918060a2a89a368c180601806006689a2c19a2a890642d0b42b0b68818c2d0b42d0a0630b61079c2d])) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7_5 := [[FR,GI,HD,KE,LT,MQ],[FR,HD,KE,LT,MD,MQ],[FR,GU,HD,KE,LT,MQ],[DE,FR,HD,JH,KE,LT,MQ],[EU,FR,HD,JH,KE,LT,MQ],[AN,FR,HD,JH,KE,LT,MQ],[AN,FR,HD,KE,LT,MQ],[FR,GC,HD,JH,KE,LT,MQ],[FR,HD,JH,KE,LG,LT,MQ],[FR,HD,KE,LG,LT,MQ],[AR,FR,HD,JH,KE,LT,MQ],[AR,FR,HD,KE,LT,MQ],[CB,FR,HD,JH,KE,LT,MQ],[AA,FR,HD,JH,KE,LT,MQ],[AA,FR,HD,JH,LT,MQ],[FR,HD,JG,JH,KE,LT,MQ],[BD,FR,HD,JH,KE,LT,MQ],[FR,HD,JH,LT,MP,MQ],[FR,HD,JH,KD,KE,LT,MQ],[FR,HD,JH,KE,LR,LT,MQ],[FR,HD,JH,KE,LR,MQ],[AG,FR,HD,JH,KE,LT,MQ],[AG,FR,HD,JH,KE,MQ],[FK,FR,HD,KE,LT,MQ],[FR,HA,HD,KE,LT,MQ],[DD,FR,HD,KE,LT,MQ],[FG,FR,HD,KE,LT,MQ],[FR,HD,HI,KE,LT,MQ],[FR,GV,HD,KE,LT,MQ],[AA,AW,FR,HD,LT,MQ],[AA,FR,HD,KE,LR,MQ],[AA,AG,FR,HD,KE,MQ],[EX,FR,HD,KE,LT,MQ],[FR,HD,HV,KE,LT,MQ],[FR,GJ,HD,KE,LT,MQ],[AM,FR,HD,KE,LT,MQ],[FR,HD,KE,LJ,LT,MQ],[AQ,FR,HD,KE,LT,MQ],[FR,HD,KE,LT,MO,MQ],[AX,FR,HD,KE,LT,MQ],[EW,FR,HD,KE,LT,MQ],[FR,HD,HX,KE,LT,MQ],[FR,GH,HD,KE,LT,MQ],[FR,HD,KE,LT,LY,MQ],[FR,HD,JM,KE,LT,MQ],[S,FR,HD,KE,LT,MQ],[FR,HD,KE,LT,MJ,MQ],[Z,FR,HD,KE,LT,MQ],[AC,FR,HD,KE,LT,MQ],[FF,FR,HD,KE,LT,MQ],[FR,HD,HJ,KE,LT,MQ],[FR,GS,HD,KE,LT,MQ],[FR,HD,KH,LT,MQ],[FR,HD,JK,KE,LT,MQ],[FR,HD,JK,LT,MQ],[BC,FR,HF,JH,LT,MQ,MX],[BC,FR,HF,LT,MQ,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_5 : LevelN true n33_T 7 n33_d7_5 :=
  levelStep_fast (nl := 443) (nx := n33_x6) (hintZip n33_h 4353 (hintWords 32 102 [0xe739ce039ce73c411044110016b0016458086310df2016b07e73ffc86318805e4995808631c8737c80010c6c90c6b907558cc01806020c64180608900388c04,0x3e13ef219cca104c00f8020886210822088221fcc00d4e31004e7c9ce701ce739c0739ce03180639ce73fce739ce0dec1439ce7394f439ce73d0c6a014002811,0x17459be649525a9bffffe20880c609ce1f90c1b84c4f90c0327ff300895aea31981f0067b00426080210841bd83e1dcf61f8434f83e0c84f3d802000661304c1,0x7538c6608c9718c6720e2318ea3a908b090242048b22c8121084093ff20c6318c840107f20d64593e1228848909427c8321be69fcc636cc6000d9fe7e0318db,0x601801518c6018c00f8c00180001801719c07180151807119c651801f1800000fff1fc6350c03c8fe318c751ffe318ff518c7508c839907f20c6020ea31ac66,0x3fffffff584812102459164090842048520be4a7d6427d6427c24f909f2128418c63190831909f20fe4190000000300fe3f8c000026a54c7ff8c030007f00013,0x134fa689fd3ff4fd3f4fe9ffffffffe94fc7e04c520ffffffd129a7fe65acc139c3fffe94f84f425fe127ffffffe5a529408484f93ff27c89a7c94fffff1d475,0x3fff8a9417ffff8854a043f25284f92942905ffd3fff97e5f996b304e70fc940dc3427ff4212a31d69fa7c09cff2907cc93d0e9bffffffff4ffcdf3a4c9ffd34,0x3e1250842909f20c8325294a0be2f8a82a1445150a22945f2884511445294a5294a529442288a5100b9164a015ca711ca617fe511846288e2294402c45128054,0x2812286419c8b0848127c243848b22c9f0908109094a106318c831908319024090c12048120c8322c240908122c8b204842103f253e44906318c6420c6459164,0x16409084593c126c84c9084093ff2129f20c6318c8418c8418c873857b0ac8b21fe1dad7b09ce1252841a9635286738d4120c641a86a09c9b090e70dee7204e4,0x2a384e73a8215282a5294b09961fac8b22d665fd645816432d6b32d665ffeb59bfffad608ac84098eb5982bf9161b8564cad6b32ccb18ccb09024204805909f,0x36420164279642188421c84c909e21004210c4f7884ffc8318c63210632106320767384e709c27384c1f07e7f84e609bde350e1384e139c21a502657bca31ce1,0x3ff37c21584e1084c10ec210843b092e109000087790842100439092e1080240843bd843bd87e10d3e1d983ff847b1843f082215ac845908431024f0484f1c84,0x215afe4386e1393de3d0f43a863398df099660acc1304c6084cbc873f584c1c86e6b8426d87eb5fc26307eb0982b0ffe1fd56b37c35ffcc15fc21fac3ff87ff,0x3ff598c65ae9f5feab59bebfffff5afff5fffff98df32cc7b98c65f8c631cc7afcff31d6159be1318c73ace706720398e736e873d286a529451be73ffff88220,0x2e6b9ceabdc00001473aae635c000001f0000039ce7000003000a0000000000000000440739ce00440001800028000280001ce7599665ad795e56b39d66fafeb,0x2e939d201453110127f1cc2308c238ae617845388e7108c23084036459f005429c47394571184615c47388c5f78a651ceab885711542888058a802380e000000,0x201803119c271802a180711806a1802a1802738cfe3984611ae238a974892249c47489261192237fdef99473aae215c4948802ca722024a23a4e2a26e2324c2,0xc9a053b4cd2739d21fa429a50e74abfb57e6139c2a08671501314826a5254999c27084611a8230a8600000139c23084630006000ce738c2a18c6018c0300060,0x41388e70fc41094402e439d803409c270943f098260942738945da8a509ce150425508aa50a210162a004e13843b0ce81086810273bca413a24e13a4a1fa4c1,0x3e1caf2159bc136c21585615856709c26f78c139c2657bca304e70a94a57c3f09fe1f87e1f87e109cfe09ce7084e7a04ea09c273ffe709c2708761984210945b,0x3ebffd7ffffe639ceb39cc73ace739d4739ce73acebc9d6b31d6759d6759d6739d7739ceb39ce15857f084c10fd6bf84c60ac215ff6b59be1dffe60ac215ffff,0x1af735ee00001352a7731ae000000f80009800000000018000001f000000000000260380e000220380c0000a0003e00000002d6b59bebdafeb3197f52d66,0x2e215c4528a2201625008def18461185715c09c8b2900be9388e9f8ae9308e9b892248be9127e249846488c649bfef7cdfad2b710af110131480424a44000000,0x30001119c07180111807118071180111800000cdef18461185715cc2f0a85114a2288c235c4201b22cf802a14e2394a2b944715cd715c46308c5f78a6294a5,0x9f24004cd3f0013e4993ef03c007c11044118813148011044118a6290000000003c806619860000139ce633186018003f80001806088c6300c6018003d0000,0x451145e1085e103c007c1104411108111023110019167c0153c711fde178461185910002002228c40207bc00273eca400f24fe3a7fe018c0378de31b29327de,0x139f2739c0739ce701ce7380c6018e739cfe39ce73f8e0f781439ce7394e739cfe31bc0f000a044e739ce03c4e739cf10441104400f780230802f0bc000bc0,0x22b02e2b02e2002e2002c0000001f0021f1bc1007c10f820f7801dec3e087c0f001f044208c431084110440006427f0020007c1304e1c84bef067ef040088631,0xc95800907d6bf82208816212e220262900a224c52202d605e56b02ccb32c0b582739cd6632c0002d7f000000000b00220580000017a001605800b880eb3800b,0x32bcac0ba14eb394abbaf2b32eeb000402ad7f0441102c425c4408c45158011881605ac0b5ad62589604e5794817f49c474fc57499794dd604ad2012449124c2,0x16009ce10ac2b304e1386e1304270840b582813aceb28427385610ac0a5ad40884eb3ac0109ce7005610ae208800b5816b5ac4b12c005ac02288a25984612c0b,0x2b0043b5dc2b304260840bc84eb0040009c39098370816b0077b0ac215fc259ce650826b5fc01002200ac215c420046200c41101d7909d6009ce1,0x1200441104411046298a400003200000001b6a357600001b52b7531aa000000f80008800000000000000440000340000003801101c0700011000110001100011,0x191676716f6711f7917c461185b10002002228c4023a73bca400d837bd80fbca4e9dec06300c6da4c9fecdb36c09da4000013b4ed3bda4c9a036007c1188131,0x7b58cc01806120c641806000724c84e4304e438724000860ec860ec801c49118080dec0230802d8b6000b6016f62dec4210840d801f0441104442044408c440,0x320028e7554c6a8000003e00000739ce0000008800000000d0000000000440739ce00440004400044000440001ce70056100481010c12076402d600ef6120424,0xfb38006300c73d009cef290028939ce92d3e9318c9a5009da40049ce74d1264d0e7483e007c1139c110441188131480118a62901f20380000000651cf550000,0xe088220882203ece01184011c5407c022ec0229c473884210be0f8322c9760150a711ce517c461184511ce201400f822738222102220462288be5003458c402,0x160218c721cf721ce402d60a1cf4f90c631a84f90c6318a41d563300671822400e230122400e2301060180fe38006300d739ef707bc0a1cf4b98d707c00f8227,0x3f0643f0843ffffff0ffe1debe10ef61c84a5084210f9f67000c6018e7f837b050e7a7cc6a03e007c1139c1104411044075ac00598865808631c873fc805e499,0x1f67d8f83e0f83e16fdbffffed667fec83df0efffd677ffeb20f7c3bfff61f87e1f87e108421f87e1f87ff0]) (hintWords 1024 51 [0x2753fe980c05415054151eb0c297180601dc54a5a957a830a52930c114a4860180632825c1806018060a386318e910646318c190646306690a3e8e18c6318c63,0x2423fe3e0ae2f0c612a90317b5870c5440c6a30c42b0ad37a8aa1a829f0ac2b8de9ea769ca6c2b0ae6097e3790a9a845ec581454f9380c6950c693a6a992822c,0x2aca6eaf0c8320caab90a5541c6318e5d41905ab8de37aad18c63ab261aae137b9464fd39a5a949790841eaaaa6a8a9e380aea60aea50ac2b41c2b41282a1a7c,0xaf184af1846018060180ab18060180a0180a01846198eaea84601806018060180602acaf184af1846098aa9180ab18063a96b1ac0a13aeada786018060280a0,0x7e1f87e1f8b22c87e2c87e0c87e1f87e1f87e1f8b21f8b21f8320c8320c8320c832ac432995033fe46855f1851f07bc6128461992a218060180602ac60180ab,0x3c0e0a0ae4a0064a09a2673b81906419066b8066b799c9e06419066b6ad4190668806419a22b42741906419066b318c19064ff402879f6167ccec7c856ac87e,0x1d8760f03e0f2b105c761d83e0f8761d83c0f0380e0380e0380e0380e03e0f8760f03cac03e0f03c])) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7 : List (List Nat) := ((n33_d7_0 ++ (n33_d7_1 ++ n33_d7_2)) ++ (n33_d7_3 ++ (n33_d7_4 ++ n33_d7_5)))
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := (LevelN_append (LevelN_append n33_l7_0 (LevelN_append n33_l7_1 n33_l7_2)) (LevelN_append n33_l7_3 (LevelN_append n33_l7_4 n33_l7_5)))
def n33_x7 := toC16 n33_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len7 : 377 = n33_d7.length := by decide +kernel
def n33_d8_0 := [[FR,HD,KE,LT,MQ],[FR,HF,JH,KE,LT,MQ,MX],[AA,FR,HF,KE,LT,MQ,MX],[EU,FR,HF,KE,LT,MQ,MX],[FR,HF,KE,LT,MF,MQ,MX],[Q,FR,HF,KE,LT,MQ,MX],[ED,FR,HF,KE,LT,MQ,MX],[EV,FL,HF,KE,LT,MQ,MX],[EV,FL,HF,KE,LT,MX],[EV,FR,HD,KE,LT,MQ],[EV,FR,HF,JH,KE,LT,MQ,MX],[EV,FR,HF,JH,LT,MQ,MX],[AW,EV,FR,HF,LT,MQ,MX],[FR,HF,KE,LT,LV,MQ,MX],[FR,HF,KE,KO,LT,MQ,MX],[AL,FR,HD,KE,LT,MQ],[AL,FR,HF,JH,LT,MQ,MX],[R,FE,HF,KE,LT,MQ,MX],[DY,FR,HF,KE,LT,MQ,MX],[FE,FR,HD,KE,LT,MQ],[FE,FR,HF,JH,KE,LT,MQ,MX],[FE,FR,HF,JH,KE,MQ,MX],[AA,FE,FR,HF,KE,MQ,MX],[FR,HF,JS,KE,LT,MQ,MX],[R,FL,HF,KE,LT,MQ,MX],[R,FL,HF,KE,LT,MX],[R,FR,HD,KE,LT,MQ],[R,FR,HF,JH,KE,LT,MQ,MX],[R,FR,HF,JH,KE,MQ,MX],[R,AA,FR,HF,KE,MQ,MX],[DP,FR,KE,LT,MQ,MX],[DX,FR,HF,KE,LT,MQ,MX],[FR,HF,KE,LT,MG,MQ,MX],[EB,FR,HF,KE,LT,MQ,MX],[FL,FR,HD,KE,LT,MQ],[FL,FR,HF,JH,KE,LT,MQ,MX],[DP,FL,FR,KE,LT,MX],[FL,FR,HF,KE,KV,LT,MX],[DX,FL,FR,HF,KE,LT,MX],[FL,FR,HF,KE,LT,MG,MX],[EB,FL,FR,HF,KE,LT,MX],[FL,FR,HD,KE,LT],[FL,FR,HF,JH,KE,LT,MX],[FL,FR,HF,KE,LT,MP,MX],[AA,FL,FR,HF,KE,LT,MX],[AW,FL,FR,HF,KE,LT,MX],[D,FR,HD,KE,LT],[D,FR,HF,JH,KE,LT,MX],[D,FR,HF,KE,LT,MP,MX],[D,AA,FR,HF,KE,LT,MX],[D,AW,FR,HF,KE,LT,MX],[FR,GD,HF,KE,LT,MQ,MX],[U,FR,HF,KE,LT,MQ,MX],[FR,GF,HF,KE,LT,MQ,MX],[FR,GG,HD,KE,LT,MQ,MX],[FR,GG,HD,KE,LT,MQ],[FR,HF,KE,LT,LX,MQ,MX],[FR,HF,JJ,KE,LT,MQ,MX],[AP,FR,HD,KE,LT,MQ],[X,FR,GQ,KE,LT,MQ,MX],[AB,FR,HF,KE,LT,MQ,MX],[FR,GP,HF,KE,LT,MQ,MX],[Y,FR,HF,KE,LT,MQ,MX],[FR,GQ,HD,KE,LT,MQ,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l8_0 : LevelN true n33_T 8 n33_d8_0 :=
  levelStep_fast (nl := 377) (nx := n33_x7) (hintZip n33_h 6652 (hintWords 32 102 [0x3eefff18771cc73dd0939d2b4b0eb3b126fdbf6ff8dfb1bf7b7f097dadfcbf2437ed449ae6e3ffffeffbfeffbfffffffffffff7bfffad6b5fd6b5ad5efad6b5a,0x24d6c9ae6f7f07cbf07c9107cbf07c9ef87df2b39f2b39f2435f2fb5f2e7f8c7c3f063e1c6421284a1f97e12641f27b21fffe5fffe48e7e5fe224c641ef961d8,0x1cd417e897fe8923889238897d10ea24572256722484379fe31f0fc1ef8719084a1284a127fe0f83e5675beeffed6771cc73dd0939d26fdbd6f78deb1af7b7b0,0x3ffb751d4751d423ffea3ef7bdef43def7bd0fea3e8ea3a8e7f88fc3f04439084a1284a1284a12fbbff77ffffbb8e43bee849ce937ed4351c6a10d436126b64d,0x1cf962cf73e487b7e8fa1effbdeffbdeffbdef43def7bfef7fdef7bdef7fffffa3ff43d8f7bdefd3f4f7bdef7bfefb5ad6b7ff6b23ff459ef7bdf67bdef7d9f6,0x21cff10fffdefe71ff97e5c9724f7c9ef959d6fbbffb59dc721cf73e4e749bf6a10d471bf4210d7b5f26b64d7351ffbfef97feffbe48e3e48e3e4f7bfef97ecf,0x3f0fc3f0443f087e1fffffffffff47fe887ffffc3f087fa8fa11f423e88211d443b0823a8fa0bffc3ff2c108fc3ff4410887e0c83e1f817f685be58211f83fa8,0x3fffffe847f9fe211fffffc63388421084210842108471086211c421084211c4711cfa11c42388e211cfa39f4711c47108473e84239f47d1ffc3ff823f0ffe10,0x35fffffad7fffd7d8cfffe8ffd1f47d1f623ec47fe8d7d1f47d1ffa3ff46b5ffa3e847d1f423fc423fc423ffffd08ff3fc4219c6711cff3fc4718ce33fcfffff,0x1d2749b20672006720fde77ffc19c83f39fff7bff40d001ffe81304c1aadc17d5f40d03e0f83e0f83f3f83f3f835aaffff07fff05ee0fffff67d9ffb3ecfff5f,0x252749d2ffdbce7e5f9725c97ff297ff2fcbf2e4b9264a5273bff749ce949ce935bfe35ad97e4d93648937526cbf2fcb92e4bf094bef94a52fca4f94b5292252,0x39fe7fbffffffe73fffcbf2e4b92fffff77feefffff771df775df939d26fdbffb7fc6fffffb7ff6ffff97dbffb64d737ff97e5cfcbfc97fef93ffd97e4f96bff,0x1ad4351fffffdff7ffffff8c6318fff18fffffc77b8effbf67fffffd9fff7fdff7fdfffffffffffffff7fdfdfe3f8fb19ffb3ecffffffffff67d9ffb3ffff7ff,0x3f07b5107c1f07be0f441ef841b06c1b06fdec6bdaf6bfed7b20d7c1edb5ad6b7ff6b23ff45a0f6bdb6841ef836106b50d437a86f51f6bdaf6a1ad7bda8835ad,0x10d422106c1b06c1ac835906fdaf6b1bf6e3f8fffffc611ffa21ffc2cdc7edfc35b0835a86a1bf437e86a10d443ed435ed435ad6b5a86a3e8fa1edfc1edfc1ed,0xce41735cdfb833907e73fdcc6b83400681304c17d5ee6b8340d03e0b83e0b83f7b83f7b82f737ef707ef706ae0fa3e8fc3f04221f443fffb7fffb508fb7ff,0x3ffff61d87ff0ffe1f6fdbf6fdac64318c631ffe31fffff0ef60dc61adfb7edffdbffb7ff6fe1f6b7ed6b7edfb60d837f0fb60d7fe0f6fe1dfb5b06c3ff68339,0x3b2437f2fb5f2421087c1f07c1f087e1f8220883e10fc2dfb7ffffdac8421107be1f842c8822084410883d1084210441107bdef7bdef7bdef841ef7bdff43dff,0x388ec3f04439084a1284a12ec250ecbeeffddffffeee390eeba1273a4dfb50def1bd4350d8490d6a24d735058765f8764887e5f8225d83e4f87e48448aeecace,0x21f8425f9411087e1044a1f73a0f8033900339057ea57fe0ce41f52bffad7e0d001a0695f06b4a5014050140f83e0f83e0d695f55c1757c1f57c1f57c1af839f,0x3f0fb21d6b20cec1bf6b21fff60dfc3f0fffff87e1f87e1f843b06f610fc3f0443f084210ffffffc3ff843ff877adfc3f06c3f04411d87e1f87e0c8720d6f650,0x1b06c1b06ffad8360d6fdbf6b7bd87ffffc1b06c3edfc1bf6fdbf6fdbdeb7fffffffffffffffed841adffdadfb7edffdbffb7ed6fdbf6fdbffb5adfb7ff87e0c,0x3edff1bfffd0d7b512435a897e486fda8935cd47ffffc1b06c1b06fedffdbfffd3ffffdb0835bf6fdbdfb7bf6b5ad6fdbfec3b067e1f641bf8320dec3b07bdf0,0x3e8fa3e8423ff4211fe7f887ffff7f388fcbf2e7e5fe4bef93df22fff2ffcb2473f2ff11267df27bff27be5f77feeffff4771c873dd6939d2b48aeb38b26fda8,0x3ffffd1ffa11ffffe847d1f4211ffffffffffffffffffd08fa3e8423fffffffffd08421084211f423e8fa1084210842108423e8fa11f47fe8423fffa3ff47d08,0x2f5f9ff4f9ff4f9f5f07fffffffffffffffffafebfffff5fffffffffffffd1ffa3fffffe8fa3e8ffd1afa3fffff5afffffffffffffe8fffe8ffd0847d0847fff,0x21ffffe8fa3fffbd9ce3dad93e0f83e4fffdf6739f081f2700339057e73ffe0ce41439e9fad69a06800fff40d695a3fc0a0280af834a07c1f3fc1f3eb47fd6e7,0x3ff6fffffb7ed6fdbf6b7ed6b7edffdff7b3effb1ed63decfbdbfffecfb3ffffbfeffbfeffffff7bdaf7bfffffd1ffa1ff7bed6ffed67bed6b5addefffd835bf,0x1bf7b5ed7b5ed7b7ef6b5ef7bd8f7bdef7b5ef63ded7bdefebdef6bdff7bdedffffffb7edffdbffb68dfb7edfb5ef6fedffdbfffd3ffffdbffb5b4b35bf6ffed,0x3e8fa11a423e8fa3e8fa3e8f97e52ffff2fd1fd7d1f2fcbf630a8ffd1ffffff6fdbf6fdb6b5ad6ffed6fffff6ffed6fdbfeb7bf6fffdfb5ad6b7edfbdaf6bdaf,0x1df77e4e749bf6a1bfe35886a1a8921ad449ae6a19ffc99f2cbe8673f2fb3889318f93d9f9211263ad2638b2437f2fb512fa3e82ffe547fe867d8547fe867d9f,0x2d6b7ff6b23ff459ef7bdf67bdef7d98cb7d1f423a84751f7bdef7a1ef7bde87fd1f47d1f473fc47ffffa39c47e5f9219c933889319267e5f77feefffff771c8,0x11f47e0fefd104221f8320c87e05fda16f961f47d1f83fff443e8fa1effbdeffbdeffbdef7fd0f7bdef7bdef7bd0f7bdef67d9f47fe863def7bfef63def7bed6,0x1ffffff07fffffc1af83e8fa3f0fc11d443bf4421f87e1f8219083210fffffffffffa3ff443ff87e10ffd1f423e847d10fa11ffa21f8411f47d05ffe1ff961f,0x24c4311ffb11247e8c761cc6739f07f3fcfc1f07f3fcfc0699bff07f3fcfc1f9cfff31bff07ffa07f408fc1a88351047e08fc1a883ff07fff07fff07cd705cdf,0x19feb3ec67fedffd8d6758c2ffe54219ffb7fffa10d6319dffffffb3ff67cbf2b7fcff1bffffffe7ffcffd1f47fff47e8cfffec635b063fef643ff9321f8325f,0x10c621886218c63188431086310c623ec417ff2b3ec2b3ecffd1f47fe8d7d1afa3ff47fe8ffd1f47d0c4311afa3e5f94bfffcbf2fcbf630a8ffd1fd7fecfb19f,0x18c67ffffb19f6319f6319feb18c67fec6318c6318c67d88423fffffffffffffffff6318c67d8c6319f47d1ffa3ff4699ffa11fffd88433e847fec423e8fa18c,0x3ffffffffffff6b18d6a1a86fd1f6a18d435bf621ad4350c6218c4310c431086310d6310c623ec4319f6b1856b19d6b19f6a10d633ed630ad4375f637edfa18d,0x3fffffffef7fdf97bdfffbf633ff47d1ffffe8febfffa11fffd1fffd08efd1ffa3e8fa3ff47fe8effbdea3fd42188623ff47fe8efd1ffffec6b1ac6359f6ffff,0x3ff47508ef50862188ffd1ffa3ff417fffffe5fa108ffd8c633ff2ffffffcbffa3e8fff5fffd08ef7bdfffbdf97bfeffa847d9f67d8cefd9fff58cfb3fdfffff,0x3ffffffffffffd7f5ad6b5ad6bfad7f5ad6bfffffffffffffffffd7f5dff7ecfb3ec6758cffffffffffffffdeffec67fe8fa3fffa11ffa11ffa3ff47d1f47fe8,0x3adfffffffffffffbdfb58c6fda5fffe56b7edfb7ffff7edff7edfb5bfffdbf6ffe86ebff6a1adfb7fffb3ff67d8ceb19f6b3ec6fda867fe86ffecffd9ffffff,0x3ecefffd6318cef7bdd33ec47ffffb10ceffffff58c6318cef7bd6318c6318c47d9f4318cfb3ec6318c6318c633ec677fdfb1ac6b19d6f58c2ffedffcad6319d,0x3ec6358c6ffecffd9dff4bdeb7fdeb58cfffad2f7adff7ad4375ffb7edfa3ed433adff50d67fec67fecff7fd677ec6318c6318c67fac67fffffffffffec67d9f,0x3ec633ec6318cfb18cfb18cfa18cfb35f6310c4318c6310cff7fd6358deb18cff5bfffffffffffefffd6b18d6f5bd6fffdffdbdef5ad6fdadeb7bffb3ff6759f,0x35fffffffffffffffafebbfefd8c633ac6318c67ffffffffffffdefd8c633bfeffbfeffbd6318c67d9f677fdfb18c6318c6318c6318c6318c6318c67d8cfb18c,0x3ffffffdefdbffb7ed2ffff2b5bf6fdbfeb7fd6fdadfb7ed437ed435bf6fffcff3ffe7fbc6ff9cfb7ed473fc437fcff3ffffffffffffffffffeb5ad6b5ad6b5a,0x3fffffffffffdfffbf633fdef7bffa3fffa3fdfffbf633fdef7bfffffffa3fffa3fffffff633fffffec633bfeffedfb7ffeb7bff97ff6ffe56ffffef5bffffff,0x1ad6f5bd2f7adff7adfffffeb4bdeb7fdeb50dfb7ed437fcff3fde77fc6f38dff3fceffbf6a39fe21bfffffffffffeffbfefd9f67fff67d9fff7ffffffffffff,0x3ff67fff67fffffd9fffd9fffd88ffd9ffa19ffffffffffffb19fffffffb18cfb11fffd0cff7fdfb7edeffffff5bfffffffffffefffd6ffed6f5bd6f7edef5ad,0x3ff2c91cfcbfc44b1885ad2c15cdfb44d2f1a52b6cd849ad935cd17e486fda8977fdfb3ecff7fffb3fffffffffffffffbdffd8cff7fdff7bdeffec67ffdff7ff,0x1a26f78def5af6be4d6c9ae68bff7cbff7c91c7cbfc7c9ef7e1f2b3dc86be5f6be5cff04287e1687210942509425094258763eef9702771c2709d0939d22fff2,0x318fa39f97f88950af93ca5960b2c7dcdfb44d2f1a52b4ad2c9ad935cd17e486fda8973fc10bff13f9c7fe5f9725c90a42959d6fbbffb09dc709c270a4e749bf,0x3ffc17f8c7eec17fffc7c5ff945ffffe5114a5294a5294bf10be229445fe318c17fcff042ffc54e7297fcaff9725c90a42961d8fbbffc09dc709c270a5775dd2,0xb42eb17be0a529758c6318d60a2fffff288a2fffff28a94a52ffc7effc7c5f17c5f17f181144511445117ec13302fe318ffff8fe3f8ffff8fff05fe31ffe31f,0x1ce7bdd6839ce777bdeb3bfff59f83dcf722107bdfd83a10775ceed3f4fdf17c5f17c7cbf2d0b42ff17c5f1fc7f18c7f18c7f18c7f18c62f7fe318fe0baf975a,0x3ffffd90fffff87e10ffe08ffca8863ffc7d9f63ddf83ddf83ddf83dc883e0f83df07b20f7c20e83a0e8398e7b9eefb99073e0eb3ad677ff6b3bee659cf73dd6,0x2f736af736af737fff67ff0ffe0c643ec843f0fc3f0fb2106421fffe0fffe0867e1ffa20c641f064190fc31fc7ffffe30cffd90ffe1f843f6863f6fe21ffffec,0x21d843b0ef61f1084f13c4f13def14202fd9e2789e237bc6318c635cd737bc6a1685fdcd735cdaf7b462d4b5b98d7294a5f9ae6f9ae6fdee6fdee6bdcdfbdcdf,0x24d7345f87e4c83e4887e5f8225f83e4f87e5ffc8aeb4acefc90dfcbed4485ff88507c1f07c20280a1f87e10842c280bf0b42d07da1084202ffc5def7bdec1ef,0x3e217fe2294a529616b40b08145ff8bf0f9505d17e54439fe0850fc3f0e43f0943f284a12fc250fcbeeffddfffc4ee384e13a1273a4dfb44dff1bffb7ed849ad,0x3ef13fff17c4c1305f117e247fe2ffd0217fe2b0a16fc2d0b420280a1f87e10840a22885f2945f17c50f8bff80a1015ac2fa0a5fc3ff29510a161f8320c8161f,0xa511445b16c510bff1585fb5856fdbe210842f8be2b0bff17c42ffca2f8be2ffc5ff88421085ff88a5294a5fdadf2884517fe2f8b1ff8ac27d848ffc5ffa05f,0x3e2c08a217c5f1585fb584511445fbc4f2d8421085f2d85ff945ffd85f2945fb145fb7c58c7fe2b8ae228bef17c5ffd84511445f97e5114a5294bfb5be5108a2,0xa2fffff28ac2a7edf28adfb7f02]) (hintWords 1024 51 [0x3505c1705011038350d436044160d41705c350581405035414160d4160c0300d034044330380e0642a0bc190bc19419050642f0bc194110340901400ff06419,0x1605c350d10b0501405c17050170503f05c3f05c140510a42417050140fc3f420360383f0d43e0d43b0ec3541c3d0ec3b0f0350d4170d4330d4350e03541817,0x3e164140cd0f1583c1583e0f10e15c5615814050330f03c1583c1543e0cc330f03e05c170f814050140cc0e0f03c038350d4350d4350d50d05c354328405c35,0x5a0f45c0cd0c420330d03b168390e414050331705c0cc1405014050330ec5a0ec5c169100f43b0ec140505a0ec5a0ec390d80e04414050330f83e15c1405014,0x1224852047d1e451100642f0bc194390d425074751c46d1a465180cc5c170181705c45c33459151685c169140605a0cc5a1685aa283d0605c0cc3344d124443b,0x30188330d4620cc33458330cc621886218862038330c00e188350d4360d8330cc33038300cc11044350d41104411044350d5220d515044350d50f4280e49123,0x6d1b4761b4761b46d0d06d1b46d1b46d044111b4751d46d0cc11044110446d0380e0446d044110d4620d4350cc6218862188350d411044110c0300d5231b030,0x3c0f03c0f0330cc0e0501405c17050110452505c140500e1d46d1d46d058161b4751d46d490161b4751d46d1b46d1b4341b46d45c341b46d1b46d1b4161b416,0x620cc620cc62188621887a03862188110d862188110cc114ad2a4a4190bd264952849c140503e0f8140583e05c170f816050140500e0443c0f83c4981605014,0x1074c5304bd2e4b0350d47c1f0354b47d1f07c0d417050140380e0383e05c340f03e0f12c05c3c0447b1887b188621887b18816058621ed2b058621ec7b18862,0x3e18862038110443c0f0340d0620f83e1887b1ec3e0f8140f03c4d83e0f03c0f03c0f034188620383e0d411038110f1384dd364d5344cd324b0190a82f0652d,0x802008020080200800e0340380e1ec621ec621ec7b0f83e1887b0c03c0c03e0f1371b0300c0621ec7b1883c0f0621883418834188621880e0d030038621883e,0x42108420e8420d4350d4170d435050142143505c170d41405085044300c0354e86c0c0350d0344e4340d00e03881200812007c1f0174e07d1f0802048120080,0x42108141084220843208340501420836108420d0360ec400ec431013b0f43b0ec14050401084210040208820ec3610842108420e442108421080e1083410842,0x404fc181184010842100400d04011ab50f41810d3e0cc424f4420d0344f03b1004310843108424e434108344304210042100420e4420e442050141083610836,0x8552417500360d062188620380e05c350d4565314b529495213f4ed2c51c190bc2f0653a435465154450d2c10843108430d04310c460d142108425054010043,0x300c0175286c0c0621ec7b1888521462188340d062504340d062188620380e1886205c17188622154d0d0340d0341881705c7b1887b1ec8505c1705c1705014,0x14e2348c03c140503b0ec3b0380e2048020480214852008152c1720081204802148520080201420d880200800d00e0447b1887b18885214621ec7b1ec171887b,0xe0380e0d4330d435248350d552244910d5512489124433244350d03505c3503c14051500380e050140f433050140f4140503353c0e0380f0380e0380e2348d,0x140f03c0f0930380e0cc0f0d8360380e0380e0f81705c3e03c0f050140cd500f03c0e83303836038140501705c1403c1705c140515454c17050140380e0380e,0x195755c56d5a0642f064194ed1056419065550641954c19065510654e560190641955d560641906419050140f83e0503e2501424c3c24c3e0f1552509324c14,0x14050a30c0305786c0c0301685a168a30d0340d8620d862188331880e0d00e0c00eb20350583518862548115416057d4f0642f0bc190642f0bc19578190bc2f,0xe039120380e1d83d0cc3d0cd620380e0393c0380e0391103c0f03c0f03c0f03c8d235612348c0ec3b0ec0e0380f03c6c170620cc6228c7b28c7b1705c05014,0x9116833168910d09144c34171681680e038391705c1705c1705c59d66595641685a1685a169631705a1685a1685a1685a1680e0380e0d0a90380e0380e03839,0x4210842108401180e0380e03839108421080e1080e4f442108421080e038330380e03c0f03c4303c4203c0f03c400d8331705c2496a2445a2445c1696924891,0xf03c0f0cc0f0cc5c0cc5c0cc330cc335a0330cc5a0ec5a0ec330e4330380e0383303842170421084210843118421096c108422e4402e4431016b2e8b91185a,0x16d0656b0656906563065615c0195bd6e0642f0cc330f4940cc930ec930f43b5b49424c930ec330ec930380e0393e0cc33038930380e0cc0e0380f03c0f03c0f,0x5c0d141500340c0340c033459150cc0e605800c00e16834b6c6c1b05c0cd6a591685fd7e588300c05a0c0a30d17d5f17b5e9795e1775d9755d1735c93f45171,0x4216840168431017b1705a1685a10842168421080e1080e10982108421084210842108421d85c1b06c1705c17030168301705a5e86c0c03016830168301685a,0x5a60c0e03842108421f0401f0431017c1f47c118421094210842108330cc330cc43108420cc330cc400d85c108301680e1080e430420cc42170421704210842,0x18f6398d6318b6298962187619856102f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2f1705c1685a1685a1697d1705a1685a1685c17034159170d05a168761705c0c05a,0x761d8761b0ce338ce1d8761d83033430338cd6306c0c030334301d87633430334cd338340d0340cc330380e334341b0ce28c3628c360d80e038303343028c34,0x18d338cd334cd1d87633c7633ccd1d8cf33c761d80e1d8cf038cf1d8cf33c761d8761d8761d80e1d8cf038cf1d87633ccf1d8761d8761d8761d8ce1b0761d876,0x7d1f0c933ccf1d87633cce1d87633c303340e038360d83633c36340360380e1d8cf338761d8cf3387633ccf1d8cf1d8761d8761d87633c761d8cd340cd344d0,0x761d8301d8761d876334761d8cd1d8761d80e038761d8761d8761d8761d8761d8761d8761d8761d876038760387633ccf1d8761d8761d8cf1f0d01f0d13418e,0x170d414038350d4356403505c170d414050350380e338ce1d8761d8761d8761d8cd334cd334cd63cce334cd334cd1d876338ce1d8760d076334cd338761d8ce,0x160d4190d4190d4170d4170d43505c35044110583505835058350d4350d4350d4350d4350d4353fc160d414050160d40e038350d4350d4350d59105c3505c35,0x3c1d87605c170501164c171d8761d80e18c8c18c63648190bc1964590058ff18c160d4160d4160d4160d4350d4350d4350d4350d4350d435058170d4170d4ff,0x350d4160f835058760d4350d4350583505c3505814050760443c0d435650161d8760f03c0d4350f03c058350d4161b0761d86c0d01705c340d435038340383c,0x3c0f00e6600e0d43505c1705c1705c1705c3565c17658351f47d1f41705c110501405c170581705c0e0383e0f8360d8170f83e05c11654190bf0d64cff06076,0x170f03c05c3c0f01705c170f03c0f03c05c1705c3c050140f0170f03c05f1305c170f00e0383c0f83e0f86318d010f03c05c170f00f0503a0519905c170f83e,0x630f8630f83e0f83e0f8d218c630f83ec501605c1605d01064630643ec3c1705c160583e0f83e0f81705c3c0f03c18c630f01705d9b])) n33_cfg n33_l7 n33_len7 rfl (by decide +kernel)
def n33_d8_1 := [[FR,GQ,HD,KE,LT,MQ],[FR,GQ,HF,JH,KE,LT,MQ,MX],[X,FR,HF,JQ,KE,LT,MQ,MX],[FR,HF,JI,KE,LT,MQ,MX],[V,FR,HF,KE,LT,MQ,MX],[FR,GR,HF,KE,LT,MQ,MX],[X,FR,HD,KE,LT,MQ,MX],[X,FR,HD,KE,LT,MQ],[X,FR,HF,JH,KE,LT,MQ,MX],[I,FR,HF,KE,LT,MQ,MX],[FR,HF,KE,LT,ML,MQ,MX],[L,FR,HF,KE,LT,MQ,MX],[FR,HC,HD,KE,LT,MQ],[FR,HC,HF,JH,KE,LT,MQ,MX],[CI,FR,HD,HF,KE,LT,MQ,MX],[CI,FR,HF,KE,LT,MQ,MX],[FR,HF,KE,LT,MM,MQ,MX],[DA,FR,HF,KE,LT,MQ,MX],[FR,HD,HF,JH,KE,LT,MQ,MX],[FR,GF,HD,HF,KE,LT,MQ],[CI,FR,HD,HF,KE,LT,MQ],[FR,GP,HD,HF,KE,LT,MQ],[FR,HD,HF,KE,LT,MM,MQ],[V,FR,HD,HF,KE,LT,MQ],[DA,FR,HD,HF,KE,LT,MQ],[FR,HD,HF,JH,KE,LT,MQ],[AA,FR,HD,HF,KE,LT,MQ],[EM,FR,HD,KE,LT,MQ],[BS,FR,HD,KE,LT,MQ],[FR,GF,HD,KE,LT,MQ],[FR,HD,KE,LK,LT,MQ],[AO,FR,HD,KE,LT,MQ],[CI,FR,HD,KE,LT,MQ],[FR,GP,HD,KE,LT,MQ],[FR,HD,KE,LT,MM,MQ],[V,FR,HD,KE,LT,MQ],[DA,FR,HD,KE,LT,MQ],[FR,HB,HD,KE,LT,MQ],[DE,FR,HD,KE,LT,MQ],[FR,HD,JH,KE,LT,MQ],[FR,HD,KE,LT,MP,MQ],[AA,FR,HD,KE,LT,MQ],[AW,FR,HD,KE,LT,MQ],[FR,HD,KD,KE,LT,MQ],[BA,FR,HD,KE,LT,MQ],[FR,HD,KE,LR,LT,MQ],[AG,FR,HD,KE,LT,MQ],[A,FR,HF,JH,KE,LT,MQ],[A,AA,FR,HF,KE,LT,MQ],[EU,FR,HF,JH,KE,LT,MQ,MX],[AN,FR,HF,JH,KE,LT,MQ,MX],[AN,FR,HF,KE,LT,MQ,MX],[FR,GD,HF,JH,KE,LT,MQ,MX],[AS,FR,HF,JH,KE,LT,MQ,MX],[AS,FR,HF,KE,LT,MQ,MX],[AA,FR,HF,JH,KE,LT,MQ,MX],[AA,FR,HF,JH,LT,MQ,MX],[FR,HF,JG,JH,KE,LT,MQ,MX],[BD,FR,HF,JH,KE,LT,MQ,MX],[FR,HF,JH,LT,MP,MQ,MX],[FR,HF,JH,KD,KE,LT,MQ,MX],[FR,HF,JH,KE,LR,LT,MQ,MX],[FR,HF,JH,KE,LR,MQ,MX],[AG,FR,HF,JH,KE,LT,MQ,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l8_1 : LevelN true n33_T 8 n33_d8_1 :=
  levelStep_fast (nl := 377) (nx := n33_x7) (hintZip n33_h 6051 (hintWords 32 102 [0x21f8431283e1ffda10fc3fd836cd85bf6fe3f8fe2d6ffcbf2fe96fd8bfc60bfb7cbfb7cb8c5bf6be2f6f97f6f97f6f94baf975a2dada2e31a294a5d1756d5b45,0x1c21084210bbd177e217c5ff8bfce09ce788427c84c10842fb5a2b43f084210143f0fc3f084210ffffffba10740b015a1f87e1f8321c839d69421f8425694190,0x24c13e4f17e4f7cbeeffddfffc4ee384e1385693ace95a45759c5937ed137fc6ffed7b7f2fb5bf97e486fda8935cd1085f13c4210842f8be2789e21085f109ee,0x3a2ef7bdef5ef7bfa21745de8bef121ef17def13defffde278bec789e2b3c487bc5f7bc5cff042ffc4fe73fffcbff973f2ff2427c9e297fff933ff9239f97f88,0x102b7de27bec2b0982608a27bc42ffc5d2ffa52fdefff44228add17c48b7fa810bff109ef7bc4f7bde210842f8be2789f615842ffec2b0ac27bc4f788421085d,0x3e2fefe2ffcff15c5717c45f8be2fffe2f88aaf88aaf885ff8856fbec27fdff1084217c5f13c5fb0ac217cb61585617de27bc4210856163f615845b0916f8bf6,0x15a3ec5ffef6511c5ff9cff11f67de05f17c4510b62988e2fdac228b62f97e2f9fe21084250bff528a25176a295473a9421144550bfff8bff38bfff8bff38bfb,0x3bdfffff7b39c7b9d284258fbe10fb5af3ecfbc6f73c1cff9ef65fd0ff397f8c155adab5351cea5615351545fefe7fefe7c60fffdcf7c7cff2fcff2fcfa568fa,0x4dff1ac4350d449ad935cd133ff933ff9239f97f889304f93c5f9211263ad2638b2437f2fb5127ffff13de217fe2fffff109efffffffc1ce87c5f177afff7bf,0x2cf7bdefb3def7becfb3196fa3e847508ea3ef7bdef43def7bfe8fa3e8fa39fe085ff891ce219f97ff24725c4498290bf2fbbff77fff13b8e1384e149ce937ed,0x20847e0ffa208443f064190fc0bfb42df2c108fc3ff443e8fa1effbdeffbdeffbdef43def7bdef7bd0f7bdecfb3e86310c7bdef7fdef7bdf6b5ad6ffed645ac8,0xf82208822088220883e0d0340f83e8fa0bf87cb04221f4421f87e0c822108429fa7fffa50a8ffd10ffe1f840bf47d08fa11f4411f87e1047d1f417ff83fff,0x54ffd8e741ef87e4c87e0c97e4c4305ffb1121739f67fffffd1f437ed603ff000c601a66ffc1fffc142ccbf318bff83fff83fff83e6b82e6f83fff83fff801a,0x12248922c09292c92948929114a24a44d4b4584a70975d29b25c248922489224fd29c25374a7e94b12912449ffd8c1598217fe247fe810996c63f4c3b9c75856,0x1b26b9a2c6309fc9974da48e7e5fe225f13e4f17e582cbf8fbbf265ddf921bf97da8909291092916122724a970a984bbe94e12e48922489224fc49497e97393c,0x2dd4a7bdef7bdefdef4bd287bdef7f7bdef529ef129109291539cfe2ff95d3f9725c9605217e587612efff09771c2709c295f0ebbb126a5a26ff8dffdb46fe4d,0x128a7d3f2a13f4a7ef4fde97a71f7a5e9fbde943def7a53f7bdef7bdef7fd29ffffffb1ef4bd3f7bdef7d9364a7ffb25364d9f64bd2f4fdf64bd2f7a5f67a6c9,0x21684129fc3f0fc210851344a7f4a25254953f2ffe92c1304fca9494bff97ff85ad02c21f2a525c6289fa5f64d928a7d3fa21252c29062590fa7ffa26c97fd3f,0x2d6c61dffe31f76298a7fffffef7fe3e92d058c24bf139cce71907be1f9521f8625f924b417fe92c85ffd3ffa7ff4fe3e5f97f4c628dfb7e54a4a5b7d3649616,0x58f8be52bbe5fba85b3ac52bb0577f1f75ee2294a5294a5295c2138a2c3b0e28845288ae294a52ba9ffd2dfb7e9fbbaeefe056b08a2a7d2efa7e513bffffc42,0x3e212522f8beef8beef8aceb0beec15dfc7dd8b61d7bdddfc7dd7ba7e22b8a2fba94a504e1384e13b0e28b0e28b0e28b0e28b0ebbaeec38a2288a2288aeb8af8,0xbf2fca2114a228be529745294a2a7e9f1384ec09c2fbb0ef8b0ef8b0ef8b0ef8b0efdf0ebbbf8c39224892248af815d25763e92ffe5ffcb42fdc213be2c3b0e,0x125b7edf17c5f1585fffca2ffca2a7ca2a7ca2f88a2f88a2288a22fec2b16c21084528bff294a2ffca5f8a85ffc5715c4517ca515ac2294a5297f6b7ca2114a2,0x2d639ed64eed64ced8b593f3d9383d93fb59364fcf639d3fb5ad64d2d64d2c9da4b6a26c9b1ec5b27e92dbe957f6afccaab26c9fa9473a95f54d4ab25499d949,0x2d63d84210856f8945da8a551cea5084550ad6528a211542fdac2fdac2b58fffd857162f61585fb5845b08aab08aab0ac9fdac9fd8f63dad63ff7b9ded64dd3f,0x3ffa17e9fa6852a525fd3e9a53e9297f4a5d37ffd3f2d138b5138b513ffd136b27f42a4a5fa4f63d85b14c4715ad6d8ad628ad6388e7b0ac228ac2288a2d8ac5,0x3ffb5bff762f7fb8aeffcbffbbf8c3b0efe29ffd2dfb7fffffff6b7fe9a17e9a1689fd0bfa27f42ffe9a7fe9a7d25496c5b5925fa7e92d2892ffe5ffff6b7cbf,0x3f6ffeff762eebfeceb5effffddfffdd7bfed6761dfc61dfc61dffe1dffe1d775dd87631677ff87631677ff877e9fa7ed6ffdd7c5ddf7169ff95d8fe3fffffff,0x1d6b59d775dd874f7b9d8e7b3af775bf657f6afcd5639fea75eee52ace53a7654d53fdacefdacebdcf8b3bf6b3b163bb16b3bf63b8b6b3a96b3beab38aab3bf6,0xce4159d7e0ce4142ccbf2d4a0d001a0140501405068bf06b45f83e0f83e0fcfe0fcfe0fd6e0bd7e0d68baf82c7b1ff6bbaeeb5ef73d9d676ed674ed671ce7,0x285f96f7f94a52e8bf2e8bf283390033905675f833907cb32fcb52e81a003ffd00bf068a0280a0d68ba2fc1f07c1f07c1f2fc1f2fc1f2dc172fc1ad175f00339,0x2e637bc6fffffbfef7bdcd7fdcdff7be6fd7f5d5ee6b9bf7b98d7fd7f5a7e9fbfeffbd2fff97e5a1685ffef7bfeffffcbfffcbfa7cbfa7cbfffef7b97ff2ffe5,0xc6318d735cdef1a85a16ffbdcd7b9bfef7cc5a96b731ae5294bf35cdf35cdfbdcdfbdcd7b9bf7bfef736af731bde35cdf35cdf35cdfbdcdfb98c635cd737ef7,0x3e5f97e5294ba2ffff2ebfa2fcbfffff7fdfffbfefffffffffffffdff7bdfffffffffffffffff7bffffffffffffffffffffffffffffffdef7fff5fd7fff37bc6,0x3ffa7e9f3fff4fd3f457f6afcf4af9f47fa9473a95354d5354e9fa7fffffff4a7fe5f97f4f97ffa7cbf2ffffffcbffffff2fff4ffee5bffe5ffca5ffcbff9685,0x27bd97ffa7cff2fcbf2abfb57e6a39d4a9aa6a2a8bfdfcffdfcfff9fffffee7fdffff9fff2fd5a3e95f3fcffdfcffd9f67dffe79ef73bffe7b9ffff9cff9ef73,0x110441107c1f0681f053f4fffffffe94ffe9fa7ff4fd3f4fd3f4fffffffff4a7fffffe9ffd3f4ffff4fffffa7e97fde9fffff4fd35fd53ff3ecfb9ef73f9cff,0x2208822088220883ff07fff07fff07cd705cdf07ffff83e0d03e007fe0018c034cdff83ffffff42ccbf318bff83fff83fff83e6b82e6f83fff83e007c1104411,0x2fffffffffff7bdfffffffffffffffff7fdfffffffffffffffffffffffffffffdefffebfffebfffffffffc1fffc003180699bffffffff83f39ffe637c1f003e0,0xff568fa57cf73fcd73fcc7f1cd7f9cc631af735cd73fef737bc6fdee7b9ff7a1cf4b98d737fdef9b57b9ee7fdd473aae635d55557fffffffbffffbfef7ffff7,0x3f5f9ae6f9ae6fdef7b9bf7b9bf7b9bf7b9b57b9be7d9ffbbeef3fdef73fff3dee7439e9fbde8afed5f9abe73fd4abde6a9aa7fdfcffdfcf7b9fffffe9f3fe9f,0x3fef83ff303de07e73ffcc6ffc1ff7fdf003e007c11044110441f07c1a07c1104406f78c6f9ae637ef7b9af737bc6ffffffdcd735cdff7be6fd7f5bdcc6fdff5,0x1104400f781fb9ae6b80d735c1ef03f39fee635c1f003e0882208822088220fdc1fbdc1fbdc17b9bf7b83f7b83e0b8340b801ef02e0f9bf731a66fdee0ffbe0,0x3e7fffe6b9ff7f9be7fffe7fffe7f83e7d03e7f83fbfff7ff83ffd80c601bfb37ff707cd737c00dec1fdefff07f7fdfc1f31be0f801f0441107c1f0681f04411,0x2dffbb1fffdc577fe5ffdd873b1fffffffffeeffddf77fffffddfc7f1fffffffefe7f8006300df39ffff837fd82873d3e63501f003e089ce08822088220ffc1f,0x2ceb3bffb38bfb3bffffedfffddffbbf6fdbffffecefffffb3bf6fdbffffdd8fbbffb3adffffff77fff77fffb59cec3b0efbbee739d6761d6761dffffffffff6,0x1ad6b652449bf937f2fcb92e4bf097652fca4e93a4d95bf6ffedf77dd6fffffb39d6759df759ce73bffffffffdbffffddffbbee75bf6b3bf6b3bfffe2ceb3ace,0x10dfb7ed6b7fffffedffdad6ffed6b7f06c9bf937f26b5126b7edfb78d637ef6b5906cbed6b5f26fdad6b9bf94b909425284bf2fcb92e4a12949ceffdd273a4d,0x3fffffff42108ff7bf6ffed6a1a8435086fd0847da86a11f6b5a86b50d415a847da8421a8421a847daf43da847da86fdaf695a8459a84210dffdbf6b7adfb7ed,0x25673a52735bfe425094a12fcbf2e4b9284a5273bff748b27624efcbf2e4b92c425694ad293a4d6b5ad949ad949ad92108477fdfa10847dbf6a1a86fdbf6ffff,0x3e2fb8a243be2fb902fb9e27b982c398e639eec15c877c5f72054fbb0e77dc277ddf77dc2739ce77e8e74252c49ce2c9dffd3f873be573beea3b8e639ee849ce,0x1ad935b2935b284a1284a126424e93a4d93642ffc42fd856fdbe2709c2709c2709d87604ef9702709c2c384e28b0e73b0e17fe2294a5297f6b7dc21384e708ae,0x2ce7ba1273a4dfb7adef1bdeb5ef6f6126b64d737b0942507cbf093df0ffdf2749d2eb64d7cb9084a1284a12fc24f84bf2fcb92e4bf0939dffba4e74a4e749ad,0x3909425284bf2fc91c94bfc9425297e5f9725f84bf297e5273bff749ce949ce935ad6b6526b6526b65cff3ef87e0f7c39f87e5f9725c93ff0b3adf77ff6b3b8e,0x18f7c21d7c1ef7f610ef61dfffbc83390ff25c9738ce7f9fe7f92e23926739cfffffff3ffe719ffff9c47f9cff1929418fe7190e7e5c87e1c97f9ce39cce35ac,0x24e77fee939d2939d26b5ad6ca4d6ca4d6cbecfb20f83e1f7be0f7c1f07c1f07be1f87e0c87e1f7fe0f642dfb7ffffdaccffd8f841f07be10ffe1dfffacefffd,0x208843f097e104425087fffffe1ffc1df7421ffc3ec87ff06fdb087e08fc39c94b9294992fcbf284bf094bef94bf297e5f9239297f929325293e52fca5f94912,0x3ffffffffffffe73f06321c84390ffe1ffffffff38cfc3fffb21cfc21fe43ff87fffffe1f833f08721f87e0f8420c843f084210fc25f8425f87e084421ffc210,0x3f6b3df6b5ad6eb3ef7fffffa3e8fffef8439cfc9f0fc1f2ffdf6739fd6b5fcff3ec8320c67e1c8720ce321c6419063210fc3f0673f0fff90643f0fb3f0833f0,0xffbffc8719f8318c7bf8f7fffffa3ff43d8f7dadf]) (hintWords 1024 51 [0xe038360f03c6803c0f0350d43c0f0360f8d40d83c0f19f0f83c0f03e0d411044300c0330ec63230632319f18c636799d670190a82f06710641030581840463,0x3e0f83e0d83e0f80e038360d8360d90305c17051a468c11038350d4350f8160d435058360d8160d4110d41605014044160583568816684351b06c0cc3e05833,0x1705c1705c1705c1705c1705c1705f1e05c17058170581705d0305c1905c6305c1705f1a05c1705c160581705c1705c3e0f83e0f83e0d8330f9a50f81705014,0x340d4110d414050146a80e0383c0d8360f0170d83c0d83c0f03c6a4170f03c0f03c0f03c0f0350d43c0f1a96a1a7698190bc2f0671b68191404160610305c17,0xe0cc0f0380e0380e0f8170f814050360cdaa0f03c0380e038360d81705c1405c176b9ad05c0e0380e0380e0380e0d4350d4350d4166b016058356ac1623035,0x62188621880e03834064196c4190642f065b006419ca019065ad06419c90190bc19064180641906419064360f83e0f8360f8d60f03e0f1af0d83c0f03c0f00e,0x170d8360d8366dd0205c16038da0d4166d900058250942509411050146d5b405816044170380e058160d41605c62188d936414051b10d435c9411c8db36c834,0x350d4356d8116d1b96e0350d416058300c0300c03b0ec340d03e374633710405c3c05cdb0b8630b82e0b817050146d0160581705c0e038360d81705c1405c17,0x1a667195648160946309425094250941918c63065bc6ec186e8160583b0ec160646306416058160583c0f0a737816058160646318c19058350d43e05c170f835,0x1918dc2705a518c19391c00581869d9d39017394e50ece40f03c18c630f0630f0630f03c0f0e338c3c230190bc630643c6fd9b0f03c0f03c6f863369bd275b0,0x3b0c0300ec300c0300c03c0f0db18cdb3703c0f02e0b9a80f19e0f02e36c2e36c3c36c2e18c2e0b83c0f0db36c2e0b82e064630643c36dbb060160583b0ec17,0x7c1f07c06463721910eca70f0a70f0a00f01929c6318ca00643c281b16a43c67c3c71dc6641c529ca10f03c6f5bb711c3058300c0300c0300c03c0c0300f030,0x63065db769d97610075dd6610635c95a4c91e75518751d37497156547724190bc2f065d1515d04c1cf46dc9739cd724190bc2f065cc50dcb4b9ca461c939c17,0x1ef3fdd7759ee7b4250951b7b1eb619740642f7a9e93fde80bc1979de6795e478de278500771855cc66199e01986618ddf18dde7746318dd7759dc064630bc2f,0x9d276042760380a01801ff7f89d275fd7f1fb7e9f97add77582561c9d0957556c25520254cc2547c2574825734197e02f2742f274197ddf67d5f47cdf27c5f0,0x1895dd45864638621718c6385a158506318e0e82a13849f9786110661018c2a0bc2f83c630650483a0d8320b761038298818d76571344a5208260881e064ba05,0x2e4c22d8b22b8aa2986a0a7ede3629780642f0bc1940a1a8a22789a2589223889da4060a885430642f0bc1986903881f487e1e8761c86d0486e1a84e127e9e2,0x190bc19066390649e8e2372789e8da358d23327a2a8a61b839fc7902e62c9e0b9795742e4d42e4a82e485d30b8190a89e0bc198c90183a318c1f08bd0286e2e,0x2420642f06419064198cc637f8630bc19064199041906640064198fc190bc190663e06419064198f419064190642f065fd064198f0190663b064198e8190bc19,0x24c908a12863d8d22b87214801ff795dd7c24b92a4992247762460c18c280305e95e0c14a524304dd360c12b48d220c2459103041e430c1d40c1ce064190bc19,0x24c8058e5f14b4e0190bc2f065059364c96df4969da9650d0bc1941a50962576357b95a55950a028253948a0280a09464d932500664f0a8a00bca00664e41a4d,0x26b9aa699a2670641994666066650642f0663685a0377819992630642f06419988193b65c8d62c876158098f5f45615924158560642f416619825f97a5d9724d,0x190642f066759d0199cc1906672064199c4190667006419064190642f064190a8199765394a6f06638860199ba6d0660477c2f064199b0190663785c2f06419,0x300c0300c0300c03c0c0300f00c030300ec300c03b05835058350f0350f8350d435058170d4160d4174141605835058350642a0641997a55950190be050bc19,0xc3c4ef18c0c030f20ecf13c4170d4f30d4353c8350d4354181705c353c43505c3505c3529c3c29c3c030f00300c0f00c030ef29c6318cf03bc0c0303c0f03c,0x14214300c2441b0300c0f6600340d0330c0350d0340440e0d0350d6430d4300d43543c0e3c8f239c0c0300c0300c3c8f23c47c3ccf11f0f43c4f23c87c3c40c,0xe0383c0f0f829c63718300c03c0c0350d0350d5c50d4350d4f70cc85214852143b3d83b3dcf69143d0ec3b3d83b21485604330d01704434038621887b1b0f7,0x620383528c11050350d4a30d4351d8360524e0d4350d8350d8350d4380d64d05c350d811044380d4350e24c0d4f83e03c0f03c71cf83e03c0f01705c1405011,0x361880e0d4351d8760d8350d47605076944351d8760d83e0f8769de760f03e0f25005c761d83c0f03e0f8761d83c0f0a33e8fc3eca729e4f3e8a729cf918862,0xa729c621883c0f0b3188b3188620d0620d06218862188622ccb3188b31883e0f8620f8350d8360443e0f836050140443c0f2520f83c0f03c0f03c0f036188b3,0x1705c6205c1705c1705014950172cc62188620380e05c350d4a3044761d862188620f83e0501428c14044110d8a70f0a70f83c94cfa])) n33_cfg n33_l7 n33_len7 rfl (by decide +kernel)
def n33_d8_2 := [[AG,FR,HF,JH,KE,MQ,MX],[FK,FR,HF,KE,LT,MQ,MX],[FG,FR,HF,KE,LT,MQ,MX],[FR,GW,HF,KE,LT,MQ,MX],[AA,AW,FR,HF,LT,MQ,MX],[AA,FR,HF,KE,LR,MQ,MX],[AA,AG,FR,HF,KE,MQ,MX],[EX,FR,HF,KE,LT,MQ,MX],[AM,FR,HF,KE,LT,MQ,MX],[FR,HF,KE,LT,MO,MQ,MX],[AX,FR,HF,KE,LT,MQ,MX],[EW,FR,HF,KE,LT,MQ,MX],[FR,HF,KE,LT,LY,MQ,MX],[FR,HF,JM,KE,LT,MQ,MX],[S,FR,HF,KE,LT,MQ,MX],[AC,FR,HF,KE,LT,MQ,MX],[FF,FR,HF,KE,LT,MQ,MX],[FR,HF,KH,LT,MQ,MX],[FR,HF,JK,KE,LT,MQ,MX],[FR,HF,JK,LT,MQ,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l8_2 : LevelN true n33_T 8 n33_d8_2 :=
  levelStep_fast (nl := 377) (nx := n33_x7) (hintZip n33_h 2204 (hintWords 32 102 [0x1fcff3ece339c6719ce539fe73fcff38f7f3f6ffedfffe9fe73fc6339ca5b9ffffffff38cff3fffff9cfff9ffffec7b1ec67d9c63fec6339f6318f63fff7fd8f,0x3ef7f7ffc5b1fb7ff8c2108475efefd8cff5084210842108fa10843def7a10843108ea108423a8423a84210842108423e87bdef423e842188423a8423a8421ef,0x108441ef836106b50d435086a10d7bded875ad6a1ad4351d6a21d6a2086a2086a21f6be0f6a21d6a1bf6a1bd6a21d6a20f7b508421fd7f5e87a19f67d08423ec,0x1df859c5821df87dc8859cf83dd6859cc731d873dee17fa2e97fd2960f7c1d083ba2775c2fc10efb910421087c1f07c1f08360d8360dec1b0eb7f6ffedffffe8,0x1f0efffdfc3f0fc3f07fe1f87e1f87e107c1f07bff07bdf083e0fec1f07bfff7c05ff88507c1f07c20e83a0e83a0e83aceb09df2d84e1384e789ee859ce761d6,0x29fe73f06321c8439ffffffff38cfc3fffb21c8439fffff0e4390ff3f0e33f067e10e4390e439f67d8f83e0f83e16fdbffffed667fec83df0efffd677ffeb20f,0x39c67f9fff3ffffdef7bd8f7bf8f7b1efe3def7f5ef7bdefe3f8fe3f9f7f38c7f1fc7f1fc7f1ef7f3ef7bf9cff3ec8320f7be1c8721c873f083210fdbffb7fff,0x108423e8423e8421084210c42108423e8423e84210842108423e87a1e8423e87a18842308422c842108473fcfb38ce739ce5ad6b5bffb5bfce7f8c673ffffffd,0x1a86a3ed423ed4210dd21084350847daf43da847da86fda86fda847da84210d42108effbf4210867d9f4210867fecfff18c631ffe30842118ef71f633e842108,0x3e8fa11f423a8fbdef7bd0ffbdef7bfe8fa3e8fa108423ffffd084218d635086fd0d6358dfffffffffffa10847ffffb58c6b50d421a8437e8421a86a3ed6b50d,0x3f02fff0b7ff0423f0ffd10fa3e87bfef7bfef7bfef7bd0f7bdef7bdef43def7b3ecfa18c431ef7bdff7bdef7fdf6b5ad6ffed647fe8b3def7becf7bdeffb19f,0x108fa3e8fc3f04221f4421f87e1f67e0887e10fc3ffffffffffe8ffd10ffe1f843ff47d08fa11f47e08ffe1f8411f47d05ffe1fffe0847e0ffa208443f0641f0,0x39fe711c6719cc6318c7ff8c239c46318c718ce210842108e73e8421084238847d1c42108fa11cfa11c473484711c4239f43f8f4239fe239fe239f4239f42388,0x1ef84390e4390e320f83e1f832107c216b5ad6ffed647388b41fc7f2d083df0e421cfa3e84779cea3f07f1fc4420f7bd10e421cfa3e8e2388fffff473886719c,0x10883e1f8321f863f8fffffc611ce221ffc390872d0c7edfc43e8fa11fe73e88211f44390873f0423ff443e8fa388e21fcfc1fcfc1fcfc1fc441f07c1ef87110,0x1084210842108fa108fa10842348421087a11f43d0f4211f4211f4211f4211f4210842388e23f0fc108871108721c87f9f8719083210ffff0ffff0473f07f110,0x24887e5f83e4c83e4f87e484498eb498efc90dfcbed44908423bfefd0847d0867d9f4210867facfffffffffffffe84211fef7ff633e84210842108fa108fa108,0x1ef7a11f4211f4211f4211f4210f7bf9fe23f0fc110e4212849109411264250fcbeeffddffffeee390efba1273a4dfb50dff1ac4350d849ad935cd4321f9321f,0x108421fd7f5ff43d0867d9f42108675efff7f6ffedffffe84211d7bfb6633ff4210842108423e84210f7bde842108fa108423e8423e842108d21084210847d0f,0x3ed437fc6b10d7b51f921bf6a25f921bf6a24d7351f47d0ffbfeffbd0cfb3e86310cfbdfffe2d8fdbffc611ffa2cf7dbec67fe8fa11f423e8fbde8fa3e8fa3e8,0x11f47d1cff10ffffefe710cffe4cfd248e324ce224c63e4f7fe4cffe4cf9648e7e5fe224c63e4f7fe4f7cbeeffddfffe8ee390e7bad6931cc75256931cc7164d,0x3e8fa1ff7fdff7a19f6510c6218f7fff6ffedfffe88fd9167bed66329f47d08fa11f47def47d1f]) (hintWords 1024 51 [0xe04411044110441105e5605811045820380e1886205c14050a729c17954fa29c62188b3188b3188620d062188622cc62188b32cc622cc62188111d83418862,0xb420014050760d8761d83c0f83c970171d8760f83e1d8760f03c0e0380e0380e0380e0380e0769dc3805c36720170501405c360380e0ec3b05e590f43b0ec0e,0x11045830cc1605c33038802025e05c80200b4200b420080200802d0b4200b420014044802003839ce705e5d3f4e7200802d0802d0802003620036200802d080,0x171d8761d8760380e1d80e0380e0380e03833338ce0cc140eccd0ecce336620f43b0eccd0eccd0ec0f0380e0380e0380e0380e0581604411044110441197c16,0x8c0f08c0f83c998d72308c1d8760f03c1d8760380e1d80f0380e0380e0380e1d87605c761d8141d876050761d8761d80e0380e1d87605c17050761d8761da65,0x3c0f03c0380e0cc0f0380e0380e0380e05c17050119a8170380e0380e03816058160581499c1603c0e0380e0380e0380e038761d83e0f8761d8761d8761d876,0xe038360d8140d0340d8340d83b0ec3b0ec3b9b03d0ec3b0d8360ec3b03c0e0380e0380e0380e0383e0f836044160f81705c3e05814050110f03e0f26b0583c,0xe038fe03c0e0380e0380e050170d0340ec3b05e700f43b0ec3b0380f0380e0380e0380e0380e0d4360d4362308c0d66f35c8c230360d4360d8360501405036,0xe28c0f0380e0380e038350d43505c3505c3528c3505c35050140448c230359d0d7230350d00e0380e038761d81705c760441104411044179cc161d87604411,0x360d81705c3605ca32308c05e7535c8c0d80e])) n33_cfg n33_l7 n33_len7 rfl (by decide +kernel)
def n33_d8 : List (List Nat) := (n33_d8_0 ++ (n33_d8_1 ++ n33_d8_2))
theorem n33_l8 : LevelN true n33_T 8 n33_d8 := (LevelN_append n33_l8_0 (LevelN_append n33_l8_1 n33_l8_2))
def n33_x8 := toC16 n33_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len8 : 148 = n33_d8.length := by decide +kernel
def n33_d9 := [[EV,FR,HF,KE,LT,MQ,MX],[AL,FR,HF,KE,LT,MQ,MX],[FE,FR,HF,KE,LT,MQ,MX],[R,FR,HF,KE,LT,MQ,MX],[FL,FR,HF,KE,LT,MQ,MX],[FL,FR,HF,KE,LT,MX],[D,FR,HF,KE,LT,MX],[FR,GG,HF,KE,LT,MQ,MX],[AP,FR,HF,KE,LT,MQ,MX],[FR,GQ,HF,KE,LT,MQ,MX],[X,FR,HF,KE,LT,MQ,MX],[FR,HC,HF,KE,LT,MQ,MX],[FR,HD,HF,KE,LT,MQ,MX],[FR,HD,HF,KE,LT,MQ],[FR,HD,KE,LT,MQ],[A,FR,HF,KE,LT,MQ],[FR,HF,JH,KE,LT,MQ,MX],[FR,HF,KE,LT,MP,MQ,MX],[AA,FR,HF,KE,LT,MQ,MX],[AW,FR,HF,KE,LT,MQ,MX],[FR,HF,KD,KE,LT,MQ,MX],[BA,FR,HF,KE,LT,MQ,MX],[FR,HF,KE,LR,LT,MQ,MX],[AG,FR,HF,KE,LT,MQ,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l9 : LevelN true n33_T 9 n33_d9 :=
  levelStep_fast (nl := 148) (nx := n33_x8) (hintZip n33_h 2467 (hintWords 32 102 [0x11ffffe8ffd1fffffffeb1afe3ffd691ffa31fc6b1ffe3e8fa348d211ffe91f47d1affd1fd7fe8c23fffa3fffa3e8fa3e8fa3fffa3fffa35afebf84631a47fe8,0x11f67d9ffe318c63ffc611ffa318c63ec67fe8fa11a42348fa3e8febff67d184611fffd1fffd1f47d1f47d1fffd1fffd1ffb31ffa31ffa35f47d1f47ffffa3ff,0x3fafffffd691ffa3fdeebfffeba8ea11a42348d77e8d6bbd4751d4751fefd1fefd1f47d1f47d1ad77fdfa3fdfa35dc231dd235f47d1f47ffffa3ff433ecfa3ff,0x1167bed6fda9d4751a46908fff48d6bba7fd1d4751d4751fffdffffdff47dff47dfad3ffffbffffbf56c3f16d3f5f47d1f477fdfa3ff47ffffa3ff47ffdefffa,0x348ffd1afa35f47fe8fa3e8ffffffa3fffffe8ffd1fffd1fffd1f67d1f67d1fd7fff46b1fffd1afa3e8fa1ff7fdff7a3fffd11ffa3ff7bfffd5b5fb7ffaa23ff,0x35fd6b5ad7ffffffffffffffffffd7f5afebfafffe8fffe8ffffffa3fffffe867d9ffa3fffffe867d9fd7f5fffffad7d1afebff47fffd7d8cd7d1f47d1ffe91f,0x3ffffffffff5ad6b5ffeb5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5fffffffffffffffad6b5afebfffffffffffffff5ad6b5ffeb5ad6b5ad6b5ad6b5afeb5ad6b5a,0x29ffe3f8fe3f8fe3f8c6318c7ff8c6318c6318c631ffff1fc63f8c63f8fe3f8c63f8c63f8c63f8c631fffcbff94baf975a2d0bac7ff8c6318d6318c6358fffff,0x18c6319f67f18c631ffe30cffd98c631fc7fecfffffffd9afff4c2fcbffb19fc6318fffecfffecfb3ecfb3ecfffecfffecffd98fff5ffb35ffb0bff94bff969f,0x2dfd5b45b7ffa2d8b62e2dfb6b16b62d8fdbe5fdbe5fdbe5fdbe5c62dfb7f1fb7cbafd8a5294baf975a2dada2e31a2dac5d1756d5b45fb3ecfffff67fec67d9f,0x2dffe8b6fd8bac5b0ffdad8b63bfe97baff75febdfdee3bfedba5fffeffffeffffeffffefc61ffffdffc7dfafdb5dd3f5dd3cbff96d4b16dfb7f1fc171fc7f16,0x11ffff1fc1705c3198fffe8fffe8ffd1fffd1fffd1f67d1f67d1afffe8fa11a423e8fa3e8fa3e8fa3e8fa348d23e8fffe57fdff7fdffc7fe5c7fffc3dffd5b5f,0x318c7fff2ffff2fe9f2fe9f2ffffc7f1f2ffffd175fd7f452ebe5d68b42e8b8c6b45d6358d1745d1745d17e8fa0bff951ffa19f6150c6219f67f58d171ffe8bf,0x3fafeb5ad6b5ad6b5ad631ad6b58d635ad6b5af97fffffe5f97fffffe5a7e9fc63ffc63ffc7f1fc531fd6b18fff5fd7f18d63e5d63e5d63e5d63e5d63f8fe3f8,0x3ffc63ffd7f5afebfffffffffffffffffffffffffffffffafff5ffebfafebfafebfaffffffe3f8fe3f8feb1fd6b1fd6b1fd6b1fd6b1fc6b1fc7fffffffffff18,0x3f8fe3f8fe3ffc631ffe31ffffffffffffffffffffffffffffffaffffafffffc63ffffff8fe3f8fe3f8d6358d6358c631ad6b5ad6b5ad6b18d6b18d7ffffffff,0x3f67bedf633fdff7ecfffff66bff7fdffff5efefd8cff6ddc7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8fff1fffff8,0x3ff7ffff7ffff7ffeffffffb61f8b7dffee9faefdff67d9f7ffff7ffff7fd9f7fd8ffbfeffbd9ffbd9f67d8c633ff67d9f7ffffc5b1fb7ff8c33ff663ff7fdf8,0x19ffffff663ff663ff67fff66bff67ffffbfefffdff7fffffffffffffffffefffff6ffedfffe96fdbf67bed6fff1dff7fdfffbfff7ef7ffbdffffdb77ffffdff,0x11f47d1a47d1f47d1f67d9ffffecffd8cfb3ecfb3ec67ffffb3ffc6318c7ff8c33ff66318c7d8cffffffb3ffffd9fffffffb19ffe318c7fff67fff67d9f67d9f,0x11f4691f47d1f47ffffa3ff433ecffd1f67fec67d9ffffe8fffe8ffd1fffd1fffd1ffb3f8fff1ffffe8ffd18fe3f86331f47ff8ffd1f47d08fa11f47d1f47d1f,0x11f47d1ffffe8ffd0cfb3fffb3ecfa19f67f18c631ffe308ffd18c631f633ff47d08fa11f47d1f47d1f47d1f47fff47fff47fe8fffe8fffe8ffd98ffd18ffd1f,0x3ff47fffffffffa3fffa3ff47fff67d9f4318867fecfffe8fb3ecfa3ffffffffffe8ffd1ffffff47ff8ffd1f633ff47d08fa11f47d1f47d1f4691f47d1f47d1f,0x10c6219f7bffffdbffb7fffa23f6459efb598ca7d1f423e847d1f7bd1f47d1f47d1fffdffffdfffa3ff7ffff67dffffd9f7fedf7e2df7fd1f7e91f7fd1f47fff,0x7d1f43fefffffffbfe867d94]) (hintWords 1024 51 [0x1105811058140510b044330450a4241642018050140cc110443d05907418330cc34044110443b0603d058160581803c390e40f41433411030cd020d03b04411,0x14050110450f0450e058140501104416058330cc11044110441604411058110440f044390450d044114301104411044110441104411050140cc160581805014,0x140503d06014050340f43406014050344551444c3b0f43b44818050140ec3b0d03b44018058160600f0e83903d1104411409100501405816058160501404411,0x110440f4740f03c0f03c0f03c0f0501405c170503405c17050140d11c46d1a05d190601405034461174401805c16058170600f0e43903d160d0110443441110,0x390500f0cd220ec3d0ed210600f0501403c3b0cc3b0ec0e0380f0e40f03c0e45c0e0380e4180e039b10600f03c0f0601603c0f03c0f03d2003c0f47c0f03d1e,0x18060180612c4ad2a4a5280611841db70600f0601803d2703d2603d2503d2403d2303c0f0e4180500f0601403c330f4330600f0e4140e41403c3d0600f0e414,0x13504411044110593403c3903d334c811044110581618c1104418060180601806018061314c12f4b92d0601806018060390e4390e4390e4390e4390601806018,0x11044110441605816058761d8340d0110441604411058110440f04439045cc044114dc110441104411044110441104416058160586323011044110441104536,0x390d80f75941044114cd3a18c6318c8c34863231404fd3e4e9d1058164f00f0e83903dcf044114c93a18c761d81605816058761d8110441104539058761d811,0x14903c0f770110440f03c0f0380e03c0e0380e0380e0380f03c3605c3605c170d83605c170d8360cd4705d46514364e8170d8330cdd805c160581750c0f0d839,0x160593503c630e43918c0f5414353d3c5394d044114d016058160581618c0f03c3d0cc0f03c3d0cd4c52cd703c0f03c0f03cd703c0f0580f03c0f03dde03c0f,0x8c0bc8c565580bd4b5193f4e5362302f0bc8c55d565555454d520602f0601606016231d906016060167486323018059c9058632315106016058160bcd75153e,0x1805818058180581805816058ff060160596d0bc2f5b16b0bc2f5a9695a167599650bc2f59163589615815f5795d5712d0bd28485194490e4215b5688c0bc2f,0x1ec5615128d4c51d40044115d5744c9730c0160586c0c12e28c304a5220c11b46830451130c10f04411429090c1725c430409700c030230f53d48c3d48c5bd6e,0x167517f5f8a328d7d5f011058110581128ca328c115ec11045775d97a0441182608058160581671a0703d790e8a30e4a303d7804411045015dd768096e05966,0x1105811044390440f05c171d8114041104411044110457a0441105d67058761d8110441104411044170592f1d8764a81104411600110441128c16059e076c16,0x115dd7680d6f05d687b5590d8330441105c334c0364ac3347115044110cc33858170581605dc703c360e4390d80f04411401775d9824cd81410761d81105811,0x560d0110450b0441604411058110440f04439045000441104411044110441161811044110443605c360cc1705d850d9840d81105c11058110d8110cd8304411,0x8c1d87603c0e0383903c0e0380e0380f61c0f0380e1d87605816058161d876044113f81160c1104411044115a4161d8760441105816058164c4761d92c15834,0x11044110458a044111d8760cc16058d71d876058160440f03c110cd7b35c7603c161d80f044116247603d881d80f0e40f2308c0596a35c8c230761d8332300f,0xe0380e1d87605816058161d8760441103c1104411044115ac161d876044110380e0e40f0380e0380e0380e05811044160441103c11630110458b0441104411,0xf0583603c0f03c3a03c360f4d7610365f57c0458e0440f2303b2303d0ed6c35c8c230360d83b0d8362300f230360d80f0ec8c0380e0e40f0380e03d8d03c0e,0x16d35c8c0d80e0383903c0e0380e0380e35c1703c1605c0f03c0f0e40f6499103c116401103c0f2300f03d8f03c0f0d8360d83d0d8d703c0f0d80f0e43635c36,0xd83605c1703c3a0d80f03c176157f5f88c23017])) n33_cfg n33_l8 n33_len8 rfl (by decide +kernel)
def n33_x9 := toC16 n33_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len9 : 24 = n33_d9.length := by decide +kernel
def n33_d10 := [[FR,HF,KE,LT,MQ,MX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l10 : LevelN true n33_T 10 n33_d10 :=
  levelStep_fast (nl := 24) (nx := n33_x9) (hintWords 512 56 [0x8ac7c30188f450723989c4a231087c98210e0c0421b248642c20390842821090842021070841820180806021051c84209030840821010840020ff080402010,0xe43018914843018904587239]) n33_cfg n33_l9 n33_len9 rfl (by decide +kernel)
def n33_x10 := toC16 n33_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len10 : 1 = n33_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 11 :=
  lowSearch n33_B n33_l10 (by decide +kernel)

def raw : Nat := 2180935105374122144
def wit : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n33_T) (V := 13) (p0 := 34) (p1 := 51) (p2 := 59) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n33_B n33_L h hlt
end PEqualNP.Outside.V_meta_128105__k13
theorem PEqualNP.Outside.V_meta_128105__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2180935105374122144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2180935105374122144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128105__k13.upper, PEqualNP.Outside.V_meta_128105__k13.lower⟩
