import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127877__k13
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

def A : Nat := 0xf0f0
def B : Nat := 0xcccccccc
def C : Nat := 0xf000f000
def D : Nat := 0xf0f0f0f0
def E : Nat := 0xfafafafa
def F : Nat := 0xfcfcfcfc
def G : Nat := 0xff00ff00
def H : Nat := 0xffffaaaa
def I : Nat := 0xfffff0f0
def J : Nat := 0xa0a0000aaaa
def K : Nat := 0xa0aaaaaaaaa
def L : Nat := 0xc0c0000cccc
def M : Nat := 0xf0000000f00
def N : Nat := 0xf0f00000000
def O : Nat := 0xaaaa0000aaaa
def P : Nat := 0xc0c00000c0c0
def Q : Nat := 0xcccc0000cccc
def R : Nat := 0xf0f000000000
def S : Nat := 0xf0f00000f0f0
def T : Nat := 0xfafa0000aaaa
def U : Nat := 0xfafa0000fafa
def V : Nat := 0xff000000ff00
def X : Nat := 0xffff00000000
def Y : Nat := 0xffff0000aaaa
def Z : Nat := 0xffff0000f0f0
def AA : Nat := 0xc000ccccccccc
def AB : Nat := 0xaa00aa00aa00aa
def AC : Nat := 0xcc00cc00cc00cc
def AD : Nat := 0xcc00cccccccccc
def AE : Nat := 0xcc0ccc00cccccc
def AF : Nat := 0xcc0ccccccccccc
def AG : Nat := 0xf000f000f0f0f0
def AH : Nat := 0xf000f0f0f0a0f0
def AI : Nat := 0xf000f0f0f0f0f0
def AJ : Nat := 0xff00f000ff00f0
def AK : Nat := 0xff0aaaffffaaaa
def AL : Nat := 0x300030033003300
def AM : Nat := 0x500050055005500
def AN : Nat := 0x8080808aaaaaaaa
def AO : Nat := 0xa0a0a0a0a0a0a0a
def AP : Nat := 0xa0a0a0aaaaaaaaa
def AQ : Nat := 0xa0a0a0afafafafa
def AR : Nat := 0xaaa0aaa0aaa0aaa
def AS : Nat := 0xafa0afa0aaa0aaa
def AT : Nat := 0xc000c000c000c00
def AU : Nat := 0xc000c00cc00cc00
def AV : Nat := 0xc000c00cccccccc
def AW : Nat := 0xc000c00ff00ff00
def AX : Nat := 0xc0c0808ffffaaaa
def AY : Nat := 0xc0c0c0c0c0c0c0c
def AZ : Nat := 0xc0c0c0ccccccccc
def BA : Nat := 0xc0c0c0cfcfcfcfc
def BB : Nat := 0xcae0cae0cae0cae
def BC : Nat := 0xccc0ccc0ccc0ccc
def BD : Nat := 0xccc0ccccccccccc
def BE : Nat := 0xe000e00ee00ee00
def BF : Nat := 0xe0e0e0e0e0e0e0e
def BG : Nat := 0xe0e0e0eeeeeeeee
def BH : Nat := 0xeee0eee0eee0eee
def BI : Nat := 0xf000000ff00f000
def BJ : Nat := 0xf000f0000000000
def BK : Nat := 0xf000f000f000f00
def BL : Nat := 0xf000f00cc00cc00
def BM : Nat := 0xf000f00cf00cf00
def BN : Nat := 0xf000f00cfcccfcc
def BO : Nat := 0xf000f00ff00ff00
def BP : Nat := 0xf000f00fff0fff0
def BQ : Nat := 0xf005000ff00f000
def BR : Nat := 0xf0f00005f5f0000
def BS : Nat := 0xf0f0000ffff0000
def BT : Nat := 0xf0f0000fffff0f0
def BU : Nat := 0xf0f0a0a0f0f0a0a
def BV : Nat := 0xf0f0a0affffaaaa
def BW : Nat := 0xf0f0c0c0f0f0c0c
def BX : Nat := 0xf0f0c0cffffcccc
def BY : Nat := 0xf0f0f0f00000000
def BZ : Nat := 0xf0f0f0f0a0a0a0a
def CA : Nat := 0xf0f0f0f0c0c0c0c
def CB : Nat := 0xf0f0f0f0f0f0000
def CC : Nat := 0xf0f0f0fcccccccc
def CD : Nat := 0xf0f0f0ff0f0f0f0
def CE : Nat := 0xf0f5050fffff0f0
def CF : Nat := 0xfff00f0ffffa0f0
def CG : Nat := 0xfff0fff00000000
def CH : Nat := 0x10f010f010f010f0
def CI : Nat := 0x2020202020202020
def CJ : Nat := 0x2222222222222222
def CK : Nat := 0x22aa22aa22aa22aa
def CL : Nat := 0x2a2a2a2a2a2a2a2a
def CM : Nat := 0x2aaa2aaa2aaa2aaa
def CN : Nat := 0x3000300030003000
def CO : Nat := 0x3030303000000000
def CP : Nat := 0x3030303030303030
def CQ : Nat := 0x30303030f0f0b0b0
def CR : Nat := 0x30f030f000000000
def CS : Nat := 0x30f030f000f000f0
def CT : Nat := 0x30f030f030f030f0
def CU : Nat := 0x30f030f0f0f0f0f0
def CV : Nat := 0x3232323232323232
def CW : Nat := 0x32fa3afa22aa2aaa
def CX : Nat := 0x33003000ff00f000
def CY : Nat := 0x3300330033003300
def CZ : Nat := 0x3333303033330000
def DA : Nat := 0x3333333300000000
def DB : Nat := 0x33ff2aaa33ff2aaa
def DC : Nat := 0x33ff33ff00000000
def DD : Nat := 0x35003500f500f500
def DE : Nat := 0x3cf03cf0cc00cc00
def DF : Nat := 0x3f003000ff00f000
def DG : Nat := 0x3f003f003f003f00
def DH : Nat := 0x3f003f00ff00ff00
def DI : Nat := 0x3f3f2a2affffaaaa
def DJ : Nat := 0x3f3f3030ffffb0b0
def DK : Nat := 0x3f3f3030fffff0f0
def DL : Nat := 0x3f3f3f3f00000000
def DM : Nat := 0x3fff3fff00000000
def DN : Nat := 0x40f040f040f040f0
def DO : Nat := 0x4444444444444444
def DP : Nat := 0x44cc44cc44cc44cc
def DQ : Nat := 0x4c4c4c4c4c4c4c4c
def DR : Nat := 0x5000500050005000
def DS : Nat := 0x5050505000000000
def DT : Nat := 0x5050505050505050
def DU : Nat := 0x50f050f000f000f0
def DV : Nat := 0x50f050f050f050f0
def DW : Nat := 0x5454545454545454
def DX : Nat := 0x5500550055005500
def DY : Nat := 0x5544554455445544
def DZ : Nat := 0x5555555500000000
def EA : Nat := 0x7070707070707070
def EB : Nat := 0x8080808080808080
def EC : Nat := 0x8888888888888888
def ED : Nat := 0x88aa88aa88aa88aa
def EE : Nat := 0x8a8a8a8a8a8a8a8a
def EF : Nat := 0xa000a000a000a000
def EG : Nat := 0xa0a0a0a0a0a0a0a0
def EH : Nat := 0xa0a0a0a0f0f0f0f0
def EI : Nat := 0xa0aaa0aaa0aaa0aa
def EJ : Nat := 0xa0f0a0f0a0f0a0f0
def EK : Nat := 0xa2a2a2a2a2a2a2a2
def EL : Nat := 0xa8a8a8a8a8a8a8a8
def EM : Nat := 0xaa00aa00aa00aa00
def EN : Nat := 0xaa00aa00ff00ff00
def EO : Nat := 0xaa88aa88aa88aa88
def EP : Nat := 0xaaaaaaaaaaaaaaaa
def EQ : Nat := 0xaaaaaaaafafafafa
def ER : Nat := 0xaaaafafaaaaaaaaa
def ES : Nat := 0xaaffaaff00000000
def ET : Nat := 0xaf00af00af00af00
def EU : Nat := 0xaf00af00ff00ff00
def EV : Nat := 0xafafafaf00000000
def EW : Nat := 0xb0b0b0b0b0b0b0b0
def EX : Nat := 0xb300b300b300b300
def EY : Nat := 0xbabababaaaaaaaaa
def EZ : Nat := 0xbb00bb00bb00bb00
def FA : Nat := 0xbbbbbababbbbaaaa
def FB : Nat := 0xbbbbbbbb00000000
def FC : Nat := 0xbbbbbbbbaaaaaaaa
def FD : Nat := 0xc000c00000000000
def FE : Nat := 0xc000c000c000c000
def FF : Nat := 0xc000c000cc00cc00
def FG : Nat := 0xc000c000cccccccc
def FH : Nat := 0xc000c000f000f000
def FI : Nat := 0xc000c000f0f0f0f0
def FJ : Nat := 0xc000c000ff00ff00
def FK : Nat := 0xc0c0c0c000000000
def FL : Nat := 0xc0c0c0c0c0c0c0c0
def FM : Nat := 0xc0c0c0c0c0c0f0f0
def FN : Nat := 0xc0c0c0c0cccccccc
def FO : Nat := 0xc0c0c0c0f0f0f0f0
def FP : Nat := 0xc0c0c4c400004444
def FQ : Nat := 0xc0c0c4c4c0c0c4c4
def FR : Nat := 0xc0ccc0cc00cc00cc
def FS : Nat := 0xc0ccc0ccc0ccc0cc
def FT : Nat := 0xc0cccccc00cc0ccc
def FU : Nat := 0xc0f0c0f0c0f0c0f0
def FV : Nat := 0xc4c4c4c4c4c4c4c4
def FW : Nat := 0xcacecace0ace0ace
def FX : Nat := 0xcc00c000cc00c000
def FY : Nat := 0xcc00cc0000000000
def FZ : Nat := 0xcc00cc00cc00cc00
def GA : Nat := 0xcc00cc00ff00ff00
def GB : Nat := 0xcc00cf00cc00ff00
def GC : Nat := 0xcc0ccc0c0c0c0c0c
def GD : Nat := 0xcc44cc44cc44cc44
def GE : Nat := 0xcccc0000cccccccc
def GF : Nat := 0xcccc0c0ccccc0c0c
def GG : Nat := 0xcccc0c0ccccccccc
def GH : Nat := 0xccccc0c0cccc0000
def GI : Nat := 0xccccc0c0ccccc0c0
def GJ : Nat := 0xcccccccc00000000
def GK : Nat := 0xcccccccc00004444
def GM : Nat := 0xcccccccccccccccc
def GN : Nat := 0xcececececececece
def GO : Nat := 0xcf00cf00cf00cf00
def GP : Nat := 0xcf00cf00ff00ff00
def GQ : Nat := 0xcf0fca0affffeaaa
def GR : Nat := 0xcf0fcf0f00000000
def GS : Nat := 0xcf0fcf0fcc00cc00
def GT : Nat := 0xcfc0cfc00f000f00
def GU : Nat := 0xcfcccfcccfcccfcc
def GV : Nat := 0xcfcfceceffffeeee
def GW : Nat := 0xd0d0d0d0d0d0d0d0
def GX : Nat := 0xdcdcdcdcdcdcdcdc
def GY : Nat := 0xe000e000e000e000
def GZ : Nat := 0xe0e0e0e0e0e0e0e0
def HA : Nat := 0xeaaaeaaaeaaaeaaa
def HB : Nat := 0xeaeaeaeaaaaaaaaa
def HC : Nat := 0xeaeaeaeaeaeaeaea
def HD : Nat := 0xecececececececec
def HE : Nat := 0xee00ee00ee00ee00
def HF : Nat := 0xeeaaeaaaeeaaeaaa
def HG : Nat := 0xeeaaeeaaeeaaeeaa
def HH : Nat := 0xeecceecceecceecc
def HI : Nat := 0xeeeeeaeaeeeeaaaa
def HJ : Nat := 0xeeeeeeeeeeeeeeee
def HK : Nat := 0xf000f00000000000
def HL : Nat := 0xf000f00000005000
def HM : Nat := 0xf000f00030003000
def HN : Nat := 0xf000f000a000a000
def HO : Nat := 0xf000f000c000c000
def HP : Nat := 0xf000f000f000f000
def HQ : Nat := 0xf000f000ff00ff00
def HR : Nat := 0xf000f50000005500
def HS : Nat := 0xf030f03030303030
def HT : Nat := 0xf030f030f030f030
def HU : Nat := 0xf0f00000f0f0f0f0
def HV : Nat := 0xf0f0a0a000000000
def HW : Nat := 0xf0f0a0a0f0f0a0a0
def HX : Nat := 0xf0f0c0c0f0f0c0c0
def HY : Nat := 0xf0f0f0f000000000
def HZ : Nat := 0xf0f0f0f000005050
def IA : Nat := 0xf0f0f0f000f000f0
def IB : Nat := 0xf0f0f0f030303030
def IC : Nat := 0xf0f0f0f0a0a0a0a0
def ID : Nat := 0xf0f0f0f0a0f0a0f0
def IE : Nat := 0xf0f0f0f0c0c0c0c0
def IF : Nat := 0xf0f0f0f0f0f00000
def IG : Nat := 0xf0f0f0f0f0f0f0f0
def IH : Nat := 0xf0f0f0f0fcfcfcfc
def II : Nat := 0xf0f0f0f0fff0fff0
def IJ : Nat := 0xf0f0f3f300000000
def IK : Nat := 0xf0f0f4f4f0f0f4f4
def IL : Nat := 0xf0f0f5f500000000
def IM : Nat := 0xf0f0fafa0000aaaa
def IN : Nat := 0xf0f0fffff0f0f0f0
def IO : Nat := 0xf0fff0ff00000000
def IP : Nat := 0xf1f1f1f100000000
def IQ : Nat := 0xf222f222f222f222
def IR : Nat := 0xf2f2f2f2f2f2f2f2
def IS : Nat := 0xf300f00033003000
def IT : Nat := 0xf300f30033003300
def IU : Nat := 0xf300f300f300f300
def IV : Nat := 0xf3f0f3f000000000
def IW : Nat := 0xf3f0f3f033003300
def IX : Nat := 0xf3f0f3f0f3f0f3f0
def IY : Nat := 0xf3f3f3f300000000
def IZ : Nat := 0xf3f3f3f3f0f0f0f0
def JA : Nat := 0xf3fff3ff00000000
def JB : Nat := 0xf3fffafa33ff2aaa
def JC : Nat := 0xf400f40044004400
def JD : Nat := 0xf4f4f4f400000000
def JE : Nat := 0xf4f4f4f444444444
def JF : Nat := 0xf4f4f4f4f4f4f4f4
def JG : Nat := 0xf500f500f500f500
def JH : Nat := 0xf5f0f5f000000000
def JI : Nat := 0xf5f0f5f055005500
def JJ : Nat := 0xf5f0f5f0f5f0f5f0
def JK : Nat := 0xf5f5f5f5f0f0f0f0
def JL : Nat := 0xfa00fa00aa00aa00
def JM : Nat := 0xfa00fa00fa00fa00
def JN : Nat := 0xfaaafaaaaaaaaaaa
def JO : Nat := 0xfaaafaaafaaafaaa
def JP : Nat := 0xfaf0faf0faf0faf0
def JQ : Nat := 0xfafafafa00000000
def JR : Nat := 0xfafafafaaaaaaaaa
def JS : Nat := 0xfafafafafafafafa
def JT : Nat := 0xfbf0fbf0bb00bb00
def JU : Nat := 0xfbfbfbfbaaaaaaaa
def JV : Nat := 0xfc00fc00cc00cc00
def JW : Nat := 0xfc00fc00fc00fc00
def JX : Nat := 0xfcccfcccfcccfccc
def JY : Nat := 0xfcf0f0f0cc00c000
def JZ : Nat := 0xfcf0fcf000000000
def KA : Nat := 0xfcf0fcf0cc00cc00
def KB : Nat := 0xfcf0fcf0fcf0fcf0
def KC : Nat := 0xfcfcfcfc00000000
def KD : Nat := 0xfcfcfcfccccccccc
def KE : Nat := 0xfcfcfcfcfcfcfcfc
def KF : Nat := 0xfef0fef0ee00ee00
def KG : Nat := 0xff00a000ff00a000
def KH : Nat := 0xff00f00000000000
def KI : Nat := 0xff00f000ff000000
def KJ : Nat := 0xff00f000ff00f000
def KK : Nat := 0xff00f000ff00ff00
def KL : Nat := 0xff00f400ff00f400
def KM : Nat := 0xff00ff0000000000
def KN : Nat := 0xff00ff000f000f00
def KO : Nat := 0xff00ff0033003300
def KP : Nat := 0xff00ff00aa00aa00
def KQ : Nat := 0xff00ff00cc00cc00
def KR : Nat := 0xff00ff00f000f000
def KS : Nat := 0xff00ff00ff000f00
def KT : Nat := 0xff00ff00ff00ff00
def KU : Nat := 0xff0ffa0afffffaaa
def KV : Nat := 0xffaafaaaffaaaaaa
def KW : Nat := 0xffaaffaaffaaffaa
def KX : Nat := 0xffccffccffccffcc
def KY : Nat := 0xfff0f0f0ff00a000
def KZ : Nat := 0xfff0fff00f000f00
def LA : Nat := 0xfff0fff0f0f0f0f0
def LB : Nat := 0xfff0fff0ff00ff00
def LC : Nat := 0xfff3fff3cc00cc00
def LD : Nat := 0xffff0000ffff0000
def LE : Nat := 0xffff0000ffffcccc
def LF : Nat := 0xffff0000fffff0f0
def LG : Nat := 0xffff0a0affffaaaa
def LH : Nat := 0xffff0c0cffff0c0c
def LI : Nat := 0xffff0f0f00000000
def LJ : Nat := 0xffff0f0fffff0000
def LK : Nat := 0xffff3030ffff0000
def LL : Nat := 0xffff3030ffffb0b0
def LM : Nat := 0xffff30f0ffff0000
def LN : Nat := 0xffff4444ffff4444
def LO : Nat := 0xffff5050ffff0000
def LP : Nat := 0xffff5050ffff5050
def LQ : Nat := 0xffff5555ffff0000
def LR : Nat := 0xffffa0a0ffffa0a0
def LS : Nat := 0xffffaaaa00000000
def LT : Nat := 0xffffaaaaffffaaaa
def LU : Nat := 0xffffc000ffff0000
def LV : Nat := 0xffffc000ffffc000
def LW : Nat := 0xffffc0c0ffff0000
def LX : Nat := 0xffffc0c0ffffc0c0
def LY : Nat := 0xffffc4c4ffff4444
def LZ : Nat := 0xffffccccffffcccc
def MA : Nat := 0xfffff000ffff0000
def MB : Nat := 0xfffff000fffff000
def MC : Nat := 0xfffff0f000000000
def MD : Nat := 0xfffff0f0ffff0000
def ME : Nat := 0xfffff0f0ffffa0a0
def MF : Nat := 0xfffff0f0fffff0f0
def MG : Nat := 0xfffff4f4fffff4f4
def MH : Nat := 0xfffffafaaaaaaaaa
def MI : Nat := 0xfffffafaffffaaaa
def MJ : Nat := 0xffffffff00000000
def MK : Nat := 0xffffffff0c0c0c0c
def ML : Nat := 0xffffffff0f000f00
def MM : Nat := 0xffffffff0f0f0a0a
def MN : Nat := 0xffffffffaaaaaaaa
def MO : Nat := 0xffffffffcccccccc
def MP : Nat := 0xfffffffff0f0f0f0
def MQ : Nat := 0xffffffffffff0000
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
def n0_d1 := [[EK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[EG,EP,GM],[AO,EP,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [1]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[EP,GM,IG]]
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
def n1_T : Nat := 0x6a6a6a6a6a6a6a6a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,32,64]
def n1_QM : List Nat := [1,4,16,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[EP,FL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[EP,FL,GM],[EP,FL],[AY,EP,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [0]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 3 = n1_d2.length := by decide +kernel
def n1_d3 := [[EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 3) (nx := n1_x2) (hintWords 8 170 [0x5458]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x6aea6aea6aea6aea
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n2_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0,1,2,3,4]
def n2_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0x3e3e3e3e3e3e3e3e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,16,32]
def n3_QM : List Nat := [1,64,0x80]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 7 5 3 8 0x1249 0x7fff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d1 := [[GM,IR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1 : LevelN true n3_T 1 n3_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 1 = n3_d1.length := by decide +kernel
def n3_d2 := [[GM,HJ,IG],[AO,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 1) (nx := n3_x1) (hintWords 2 512 [1]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3 := [[EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 256 [0x6c]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)
def n4_T : Nat := 0x3eee3eee3eee3eee
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s0 : SliceProp true n4_R n4_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n4_B n3_B n3_L (by decide +kernel)
def n4_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n4_s0
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n4_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := [0,1,2]
def n4_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l4 : LevelN true n4_T 4 n4_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n4_cfg (LevelN_nil true n4_T 3) rfl rfl (by decide +kernel)
def n4_x4 := toC16 n4_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len4 : 1 = n4_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 5 :=
  lowSearch n4_B n4_l4 (by decide +kernel)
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
def n5_d2 := [[EP,GM,IG]]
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
def n6_T : Nat := 0x9898989898989898
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,16,0x80]
def n6_QM : List Nat := [1,2,4,32,64]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 31 3 5 32 0x421 0x7fff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d1 := [[CV,EP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1 : LevelN true n6_T 1 n6_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2 := [[EP,GM,JS],[CP,EP,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 512 [0]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3 := [[EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 256 [0x6c]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
def n7_T : Nat := 0x3dec3dec3dec3dec
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n7_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s1 : SliceProp true n7_R n7_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n7_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s2 : SliceProp true n7_R n7_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n7_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s3 : SliceProp true n7_R n7_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n7_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s4 : SliceProp true n7_R n7_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[1,2,0],true)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n7_s0
  · exact n7_s1
  · exact n7_s2
  · exact n7_s3
  · exact n7_s4
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(3,[(1,0,1)]),(4,[(1,0,2)]),(3,[(2,0,1)]),(4,[(3,0,2)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(1,[(0,1,2)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def n7_QM : List Nat := [1,2,16,0x200,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 13 13 63 10 6 64 0x41041041041041 0xfffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0,1,2,4,3,6,8,5,7,9,10,11,12]
def n7_d3 := [[BH,GM,IG,KT],[GM,IG,IQ,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 2 = n7_d3.length := by decide +kernel
def n7_d4 := [[CP,GM,HJ,IG,KT],[CY,GM,HJ,IG,KT],[GM,HJ,HP,IG,KT],[CJ,CP,GM,IG,KT],[CJ,CY,GM,IG,KT],[CJ,GM,HP,IG,KT],[DG,EP,GM,IG,KT],[CN,EP,GM,IG,KT],[EP,GM,GO,IG,KT],[CP,EP,GM,HP,KT],[CT,EP,GM,IG,KT],[EP,FU,GM,IG,KT],[CY,EP,GM,HP,IG],[GM,HP,IG,JO,KT],[AR,GM,HP,IG,KT],[EP,GM,IG,JX,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4 : LevelN true n7_T 4 n7_d4 :=
  levelStep_fast (nl := 2) (nx := n7_x3) (hintWords 16 128 [0x122100121ed2]) n7_cfg n7_l3 n7_len3 rfl (by decide +kernel)
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 16 = n7_d4.length := by decide +kernel
def n7_d5 := [[GM,HJ,IG,KT],[CJ,GM,IG,KT],[EP,FL,GM,IG,KT],[CP,EP,GM,IG,KT],[EP,FZ,GM,IG,KT],[CY,EP,GM,IG,KT],[EP,GM,HP,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l5 : LevelN true n7_T 5 n7_d5 :=
  levelStep_fast (nl := 16) (nx := n7_x4) (hintWords 32 102 [0x1004401007618060836a42500018c22104001826020060001290000100440100e844a204020038021084210842110425319e21084210842138060340500421,0x642108321324b0e80e018c5ac41d845a1064f264802022e003031d0840884100080202e01800052800]) n7_cfg n7_l4 n7_len4 rfl (by decide +kernel)
def n7_x5 := toC16 n7_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len5 : 7 = n7_d5.length := by decide +kernel
def n7_d6 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l6 : LevelN true n7_T 6 n7_d6 :=
  levelStep_fast (nl := 7) (nx := n7_x5) (hintWords 32 102 [0x6424e44246031bc41104411044e0b441]) n7_cfg n7_l5 n7_len5 rfl (by decide +kernel)
def n7_x6 := toC16 n7_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len6 : 1 = n7_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 7 :=
  lowSearch n7_B n7_l6 (by decide +kernel)
def n8_T : Nat := 0x8780878087808780
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n8_B n6_B n6_L (by decide +kernel)
def n8_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n8_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,1,2]
def n8_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)
def n9_T : Nat := 0x3dddf8883dddf888
def n9_R : List Nat := [0,1,2,3,4]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x55555555,5,[4,2,3,1],false) :=
  mkSlice (w := 0) n9_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n9_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xcccccccc,5,[0,4,2,3],false) :=
  mkSlice (w := 2) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s3 : SliceProp true n9_R n9_T (0xf0f0f0f0,7,[0,3,1,4],false) :=
  mkSlice (w := 4) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s4 : SliceProp true n9_R n9_T (0xffff0000,5,[2,3,1,0],true) :=
  mkSlice (w := 16) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0x55555555,5,[4,2,3,1],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[0,4,2,3],false),(0xf0f0f0f0,7,[0,3,1,4],false),(0xffff0000,5,[2,3,1,0],true)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
  · exact n9_s3
  · exact n9_s4
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(4,[]),(1,[]),(3,[(0,1,2)]),(3,[(3,1,2)]),(3,[(0,2,3)]),(3,[(0,1,3)]),(3,[(3,1,3)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[3,7,11,12,13,14,15,16,18,19,20,22,23,24,26,27,28,29],[0,1,2,4,5,6,8,9,10,17,21,25,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000]
def n9_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x20000,0x200000,0x2000000,0x40000000,0x80000000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 10 10 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [2,0,4,1,3,5,6,7,8,9]
def n9_d7 := [[EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l7 : LevelN true n9_T 7 n9_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x933823322222222221317161512124040404040404040]) n9_cfg (LevelN_nil true n9_T 6) rfl rfl (by decide +kernel)
def n9_x7 := toC16 n9_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len7 : 1 = n9_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 8 :=
  lowSearch n9_B n9_l7 (by decide +kernel)
def n10_T : Nat := 0x2828282828282828
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,32]
def n10_QM : List Nat := [1,2,4,16,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 63 2 6 64 65 0xfff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d1 := [[EC,EG],[AO,CJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1 : LevelN true n10_T 1 n10_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 2 = n10_d1.length := by decide +kernel
def n10_d2 := [[EC,EP,IG],[AO,EP,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 2) (nx := n10_x1) (hintWords 2 512 [2]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3 := [[EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 256 [0x6c]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0x28a828a828a828a8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n11_B n0_B n0_L (by decide +kernel)
def n11_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,32,0x80,0x800,0x2000]
def n11_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0,1,2,3,4]
def n11_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0x2e2e2e2e2e2e2e2e
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,32]
def n12_QM : List Nat := [1,16,64,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 15 4 4 16 0x1111 0xffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d2 := [[EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 1) rfl rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 1 = n12_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 3 :=
  lowSearch n12_B n12_l2 (by decide +kernel)
def n13_T : Nat := 0x2eee2eee2eee2eee
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n13_B n12_B n12_L (by decide +kernel)
def n13_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n13_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [0]
def n13_d3 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x2c2c2c2c2c2c2c2c
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32]
def n14_QM : List Nat := [1,2,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[GM,GZ],[GX,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2 := [[GM,HJ,IG],[CJ,GM,IG],[EG,GM,IG],[DT,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 512 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3 := [[EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 256 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x2cec2cec2cec2cec
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n15_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n15_B n12_B n12_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n15_s0
  · exact n15_s1
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n15_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [1,0,2,3]
def n15_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x5e50]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)
def n16_T : Nat := 0xeac8eac8eac8eac8
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n16_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := []
def n16_d3 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0x2ce02ce02ce02ce0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n17_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s2 : SliceProp true n17_R n17_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n17_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s3 : SliceProp true n17_R n17_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n17_B n14_B n14_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n17_s0
  · exact n17_s1
  · exact n17_s2
  · exact n17_s3
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n17_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [1,2,5,0,3,7,6,4]
def n17_d3 := [[EP,FL,FZ,IG],[EP,GM,GO,IG],[CP,EP,FZ,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x175]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 3 = n17_d3.length := by decide +kernel
def n17_d4 := [[EP,FL,GM,IG,KT],[CP,EP,GM,IG,KT],[EP,FZ,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 3) (nx := n17_x3) (hintWords 16 128 [0xa811575755575a91238432]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 3 = n17_d4.length := by decide +kernel
def n17_d5 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5 : LevelN true n17_T 5 n17_d5 :=
  levelStep_fast (nl := 3) (nx := n17_x4) (hintWords 16 128 [0x1011111a190081111220032232222]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 1 = n17_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 :=
  lowSearch n17_B n17_l5 (by decide +kernel)
def n18_T : Nat := 0x2ce0ece02ce0ece0
def n18_R : List Nat := [0,1,2,3,4]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,14,30)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n18_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xaaaaaaaa,5,[2,1,3,4],false) :=
  mkSlice (w := 1) n18_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0x44444444,4,[2,3,4],false) :=
  mkSlice (w := 2) n18_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n18_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s4 : SliceProp true n18_R n18_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n18_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s5 : SliceProp true n18_R n18_T (0xffff,4,[1,2,0,3],false) :=
  mkSlice (w := 0) n18_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s6 : SliceProp true n18_R n18_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[2,1,3,4],false),(0x44444444,4,[2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,4,[1,2,0,3],false),(0xffff0000,6,[0,1,2,3],false)]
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
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(5,[]),(1,[]),(2,[]),(4,[]),(6,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[5,6,7,10,11,13,14,15,21,22,23,26,27,29],[0,1,2,3,4,8,9,12,16,17,18,19,20,24,25,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x20000000]
def n18_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x2000000,0x10000000,0x40000000,0x80000000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 7 7 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,5,1,2,4,6,3]
def n18_d6 := [[EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l6 : LevelN true n18_T 6 n18_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x56da8ec7234d5248adb6584c4020006090000c0]) n18_cfg (LevelN_nil true n18_T 5) rfl rfl (by decide +kernel)
def n18_x6 := toC16 n18_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len6 : 1 = n18_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 7 :=
  lowSearch n18_B n18_l6 (by decide +kernel)
def n19_T : Nat := 0xeac8eac0eac8eac0
def n19_R : List Nat := [0,1,2,3,4]
def n19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n19_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := []
def n19_d4 := [[EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0x2ee02ee02ee02ee
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n20_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d3 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x99b899b899b899b8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n21_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n21_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n21_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n21_B n5_B n5_L (by decide +kernel)
def n21_Z : List SliceD := [(0x3333,3,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[3,1,0],true),(0xff,3,[0,2,1],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(1,[(1,0,2)]),(2,[(3,0,2)]),(2,[]),(2,[(1,0,1),(0,2,3)]),(1,[(1,1,2),(3,0,3)]),(2,[(1,0,1)]),(1,[(1,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def n21_QM : List Nat := [1,2,4,64,0x200,0x400,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,2,1,5,6,7,8,9,3,4]
def n21_d3 := [[EO,GM,IG,KT],[DY,GM,IG,KT],[EO,GM,IG,KX],[DY,GM,IG,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 4 = n21_d3.length := by decide +kernel
def n21_d4 := [[EP,GM,HJ,IG,KT],[CJ,EP,GM,IG,KT],[EP,GM,IG,KT,KW],[AB,EP,GM,IG,KT],[EP,GM,IG,KT,KX],[EP,GM,IG,KX],[CY,EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 4) (nx := n21_x3) (hintWords 16 128 [0x1101981000dc25981ba43]) n21_cfg n21_l3 n21_len3 rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 7 = n21_d4.length := by decide +kernel
def n21_d5 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5 : LevelN true n21_T 5 n21_d5 :=
  levelStep_fast (nl := 7) (nx := n21_x4) (hintWords 32 102 [0x22114418040f70042014400b5811084202d40]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)
def n22_T : Nat := 0x9998999899989998
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n22_B n6_B n6_L (by decide +kernel)
def n22_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,16,0x80,0x100,0x800,0x1000,0x8000]
def n22_QM : List Nat := [1,2,4,32,64,0x200,0x400,0x2000,0x4000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,3,4]
def n22_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x88b888b888b888b8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n23_B n12_B n12_L (by decide +kernel)
def n23_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n23_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0]
def n23_d3 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3 : LevelN true n23_T 3 n23_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)
def n24_T : Nat := 0x98f098f098f098f0
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n24_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n24_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n24_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n24_B n6_B n6_L (by decide +kernel)
def n24_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[3,0,1],true),(0xff00,4,[0,1,2],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [16,32,64,0x80,0x800,0x1000,0x8000]
def n24_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x2000,0x4000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2,3]
def n24_d4 := [[EC,EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
def n24_d5 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 1) (nx := n24_x4) (hintWords 8 170 [0x820134c10402cb28c]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)
def n25_T : Nat := 0xaaacaaacaaacaaac
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n25_B n5_B n5_L (by decide +kernel)
def n25_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def n25_QM : List Nat := [1,2,16,64,0x100,0x400,0x1000,0x4000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0]
def n25_d3 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3 : LevelN true n25_T 3 n25_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)
def n26_T : Nat := 0xffe0ffe0ffe0ffe
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n26_B n3_B n3_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n26_QM : List Nat := [1,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1,2,3,4]
def n26_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)
def n27_T : Nat := 0x1a1a1a1a1a1a1a1a
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,16]
def n27_QM : List Nat := [1,4,32,64,0x80]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 31 3 5 32 0x421 0x7fff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := []
def n27_d1 := [[EP,EW],[HC,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1 : LevelN true n27_T 1 n27_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 2 = n27_d1.length := by decide +kernel
def n27_d2 := [[EP,HJ,IG],[DO,EP,IG],[EP,FL,IG],[CP,EP,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2 : LevelN true n27_T 2 n27_d2 :=
  levelStep_fast (nl := 2) (nx := n27_x1) (hintWords 2 512 [2]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 4 = n27_d2.length := by decide +kernel
def n27_d3 := [[EP,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3 : LevelN true n27_T 3 n27_d3 :=
  levelStep_fast (nl := 4) (nx := n27_x2) (hintWords 4 256 [0xe4]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)
def n28_T : Nat := 0x1ab81ab81ab81ab8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n28_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n28_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s3 : SliceProp true n28_R n28_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n28_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s4 : SliceProp true n28_R n28_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n28_B n27_B n27_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
  · exact n28_s3
  · exact n28_s4
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[]),(4,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(4,[(1,0,1)]),(1,[(0,1,2)]),(4,[(3,0,1)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(4,[(3,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,16,32,0x80,0x200,0x800,0x1000]
def n28_QM : List Nat := [1,2,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,4,3,9,5,7,8,13,10,11,12,6]
def n28_d3 := [[DV,EP,HH,IG],[EM,EO,HH,IG],[EL,EM,GM,IG],[EE,EM,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3 : LevelN true n28_T 3 n28_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [10]) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 4 = n28_d3.length := by decide +kernel
def n28_d4 := [[CI,EP,GM,IG,KT],[EP,GM,GW,IG,KT],[CJ,CP,EP,IG,KT],[EG,EP,HD,IG,KT],[EP,GM,HD,IG,KT],[EP,HD,IG,KT],[DQ,EG,EP,IG,KT],[EG,EP,GM,KE,KT],[CP,EG,EP,GM,KT],[EP,GM,GN,IG,KT],[AO,CP,EP,GM,KT],[EP,GM,HH,IG,KT],[EP,HH,IG,KT],[DV,EP,GM,IG,KT],[EM,EP,GM,HH,IG],[EM,EP,HH,IG],[DP,EM,EP,IG],[EM,EP,GM,IG,JP],[DV,EM,EP,GM,IG],[EM,EP,GM,IG,KE],[CP,EM,EP,GM,IG],[AB,EP,GM,IG,KE],[AB,CP,EP,GM,IG],[EL,EP,GM,IG,KT],[EP,GM,HP,KE,KT],[EE,EP,GM,IG,KT],[CP,EP,GM,HP,KT],[BK,CP,EP,GM,KT],[ED,EP,GM,IG,KT],[EP,FU,GM,IG,KT],[AR,EP,GM,IG,KT],[EP,GM,IG,JX,KT],[EI,EP,GM,IG,KT],[EP,GM,GU,IG,KT],[EP,GU,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 4) (nx := n28_x3) (hintWords 32 102 [0x4268001004011b4918153108605701604a56a024ef70120380243a52040100380e80208708ca529845]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 35 = n28_d4.length := by decide +kernel
def n28_d5 := [[CJ,EP,GM,IG,KT],[EG,EP,GM,IG,KT],[AO,EP,GM,IG,KT],[EM,EP,GM,IG,KT],[EM,EP,GM,IG],[AB,EP,GM,IG],[EP,GM,IG,KE,KT],[CP,EP,GM,IG,KT],[CY,EP,GM,IG,KT],[EP,GM,HP,IG,KT],[BK,EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 35) (nx := n28_x4) (hintZip n28_h 262 (hintWords 16 128 [0x33131e5e51111111151e0e0e50ee0131033003300301011500e2204400ee0010e211212202322242e212ee11122103301144eeeee422e41111140330e22e1114,0x3002224422ee22e2122002223003ee04e0300e103003003000e22030e010ee992424eeeee403304422e11e23202e22242224ee122e2e66ecec11111111333333,0x222e2]) (hintWords 64 85 [0xa70beea26b6caeaa689226164273a68e19559238a181f79d71b69961759550e4d24503ce])) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 11 = n28_d5.length := by decide +kernel
def n28_d6 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6 : LevelN true n28_T 6 n28_d6 :=
  levelStep_fast (nl := 11) (nx := n28_x5) (hintWords 32 102 [0x30425ec420ea3a0c33206510c02f0b823]) n28_cfg n28_l5 n28_len5 rfl (by decide +kernel)
def n28_x6 := toC16 n28_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len6 : 1 = n28_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 :=
  lowSearch n28_B n28_l6 (by decide +kernel)
def n29_T : Nat := 0xeefaeefaeefaeefa
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n29_QM : List Nat := [1,4,0x100,0x1000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := []
def n29_d3 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)
def n30_T : Nat := 0xbfa0bfa0bfa0bfa
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n30_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n30_B n12_B n12_L (by decide +kernel)
def n30_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n30_s0
  · exact n30_s1
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x800]
def n30_QM : List Nat := [1,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,1,2,3]
def n30_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)
def n31_T : Nat := 0xbfafbea0bfafbea
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x55555555,7,[2,1,3,4],false) :=
  mkSlice (w := 0) n31_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n31_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n31_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n31_B n30_B n30_L (by decide +kernel)
def n31_Z : List SliceD := [(0x55555555,7,[2,1,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(0,[(2,0,1)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,5,6,7,8,9,11,12,13,14,15,17,19,20,21,22,23,24,25,27],[0,2,4,10,16,18,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000]
def n31_QM : List Nat := [1,4,16,0x400,0x10000,0x40000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 14 14 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [1,0,3,2,10,4,5,6,7,8,9,11,12,13]
def n31_d7 := [[EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7 : LevelN true n31_T 7 n31_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xd33c2b33aa2928703060504020133111111221101110]) n31_cfg (LevelN_nil true n31_T 6) rfl rfl (by decide +kernel)
def n31_x7 := toC16 n31_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len7 : 1 = n31_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 8 :=
  lowSearch n31_B n31_l7 (by decide +kernel)
def n32_T : Nat := 0x88f088f088f088f0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n5_B n5_L (by decide +kernel)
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
def n32_d3 := [[EP,GM,IG,KT]]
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
def n33_T : Nat := 0x1aba1aba1aba1aba
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n33_B n5_B n5_L (by decide +kernel)
def n33_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n33_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [3,0,1,2]
def n33_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0xa8a8afa0a8a8afa0
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaaaaaa,4,[2,1,3,4],false) :=
  mkSlice (w := 1) n34_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n34_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xcccccccc,4,[0,3,2,4],false) :=
  mkSlice (w := 2) n34_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n34_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s4 : SliceProp true n34_R n34_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n34_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s5 : SliceProp true n34_R n34_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n34_B n5_B n5_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaaaaaa,4,[2,1,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,3,2,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0x3333,3,[0,3,2],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
  · exact n34_s3
  · exact n34_s4
  · exact n34_s5
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n34_QM : List Nat := [1,2,4,8,16,64,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [3,0,1,2,4,5]
def n34_d5 := [[EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5 : LevelN true n34_T 5 n34_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xb1b6ca440]) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 :=
  lowSearch n34_B n34_l5 (by decide +kernel)
def n35_T : Nat := 0x3cec3cec3cec3cec
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n35_B n3_B n3_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n35_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,2,1,4,3,5]
def n35_d3 := [[EP,GM,HT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4 := [[EP,FZ,GM,IG,KT],[EP,GM,IG,KT,KX],[AC,EP,GM,IG,KT],[CY,EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 8 170 [0x22e4410c8]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 4 = n35_d4.length := by decide +kernel
def n35_d5 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 4) (nx := n35_x4) (hintWords 16 128 [0x22222298762222010000000020010000]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0xaa20aa20aa20aa2
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n36_B n6_B n6_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,32,0x80,0x200,0x800]
def n36_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,1,2,3,4]
def n36_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)
def n37_T : Nat := 0x2ce42ce42ce42ce4
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n37_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n37_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n37_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n37_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n37_B n14_B n14_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,4,[2,3,0],true),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,1,0],false),(0xff00,4,[0,1,2],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(4,[]),(1,[(3,0,2)]),(4,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2)]),(1,[(3,1,2)]),(4,[(2,0,1)]),(1,[(1,1,2)]),(4,[(1,0,1)]),(0,[(2,1,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,32,64,0x80,0x400,0x800,0x2000]
def n37_QM : List Nat := [1,2,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,1,3,4,2,7,5,9,6,10,12,11,13,8]
def n37_d3 := [[DQ,EP,FZ,IG],[EP,FV,FZ,IG],[CK,FZ,GD,IG],[CK,CT,GM,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [12]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 4 = n37_d3.length := by decide +kernel
def n37_d4 := [[EB,EP,GM,IG,KT],[EA,EP,GM,IG,KT],[EC,EG,GM,IG,KT],[DQ,EP,GM,IG,KT],[EG,EP,FL,GM,KT],[AY,EG,EP,GM,KT],[EG,EP,FZ,GM,IG],[AC,EG,EP,GM,IG],[EG,EP,GM,HP,KT],[BK,EG,EP,GM,KT],[EP,FV,GM,IG,KT],[AO,EP,FL,GM,KT],[AO,EP,FZ,GM,IG],[AC,AO,EP,GM,IG],[AO,EP,GM,HP,KT],[DP,EP,GM,IG,KT],[DV,EP,GM,IG,KT],[FL,GM,HC,IG,KT],[CL,EP,GM,IG,KT],[CL,FL,GM,IG,KT],[CL,GM,IG,KT],[EK,EP,GM,IG,KT],[CK,EP,GM,IG,KT],[CK,GM,IG,KT],[CT,EP,GM,IG,KT],[FZ,GM,HG,IG],[CK,EP,FZ,GM,IG],[CK,FZ,GM,IG],[EP,FZ,GM,IG,KB],[CT,EP,FZ,GM,IG],[AR,EP,GM,IG,KT],[BC,EP,GM,IG,KT],[EI,EP,GM,IG,KT],[EI,GM,IG,KT],[EP,FS,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 4) (nx := n37_x3) (hintWords 32 102 [0x118cc00062088120824073a4e409cec59c0b001404800a52549010a5414012bc227944621dc10b865]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 35 = n37_d4.length := by decide +kernel
def n37_d5 := [[EC,EP,GM,IG,KT],[EG,EP,GM,IG,KT],[AO,EP,GM,IG,KT],[EM,EP,GM,IG,KT],[EP,FL,GM,IG,KT],[AY,EP,GM,IG,KT],[EP,FZ,GM,IG,KT],[EP,FZ,GM,IG],[AC,EP,GM,IG],[EP,GM,HP,IG,KT],[BK,EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5 : LevelN true n37_T 5 n37_d5 :=
  levelStep_fast (nl := 35) (nx := n37_x4) (hintZip n37_h 262 (hintWords 16 128 [0x2e02322212e24211122103301122ee4eee4e4e3030000300e220e010302eee2e242266023222e21242eeeeee8842244e033044e11e22114e41110330e22e1411,0x2e0222e212ee22442220022230300e1030ee0e401111cece1111333313133331111e0e01315e5e5111110eee50033003010100e220100330510e0e4040112122,0x22230]) (hintWords 64 85 [0x5f0beeb5c5ac6d5aea694a689e69644e36528a181f39e75c6da6585d65544d24113903ce])) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 11 = n37_d5.length := by decide +kernel
def n37_d6 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 11) (nx := n37_x5) (hintWords 32 102 [0x30425c36206b40cc32110911404f1042e]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)
def n38_T : Nat := 0xaf0fa100af0fa10
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n38_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0x22222222,4,[3,2,4],false) :=
  mkSlice (w := 1) n38_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n38_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n38_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0x33330000,4,[0,2,3],false) :=
  mkSlice (w := 16) n38_B n14_B n14_L (by decide +kernel)
def n38_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0x22222222,4,[3,2,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true),(0x33330000,4,[0,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
  · exact n38_s4
  · exact n38_s5
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(3,[]),(5,[]),(1,[]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(2,[(0,2,3)]),(2,[(3,2,3)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[4,9,11,12,13,14,15,20,21,22,23,25,27],[0,1,2,3,5,6,7,8,10,16,17,18,19,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [16,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n38_QM : List Nat := [1,2,4,8,32,64,0x80,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 12 12 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [3,0,2,1,4,5,8,6,7,9,10,11]
def n38_d7 := [[EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7 : LevelN true n38_T 7 n38_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xb33a1931881716353233253223221153403040404010530240]) n38_cfg (LevelN_nil true n38_T 6) rfl rfl (by decide +kernel)
def n38_x7 := toC16 n38_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len7 : 1 = n38_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 8 :=
  lowSearch n38_B n38_l7 (by decide +kernel)
def n39_T : Nat := 0x6ac06ac06ac06ac0
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,4,[3,1,2],false) :=
  mkSlice (w := 1) n39_B n1_B n1_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,4,[3,1,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[6,7,9,11,13,14],[0,1,2,3,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000]
def n39_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3]
def n39_d4 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe5400]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)
def n40_T : Nat := 0x6ac86ac86ac86ac8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n40_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n40_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n40_B n1_B n1_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(3,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(3,[(0,1,2)]),(2,[(2,1,2)]),(0,[(0,1,2)]),(1,[(2,0,2)]),(3,[(2,1,2)]),(1,[(0,1,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[0,2]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000]
def n40_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,5,4,3,6,7,1,9,8,10,11,2,12,13]
def n40_d3 := [[EC,EM,FL,IG],[CL,EC,FL,KT],[EC,EM,FL],[EP,EX,GM,IG],[CK,EM,GM,IG],[CL,EM,GM,IG],[AR,EM,GM,IG],[CL,EM,FL,GM],[BB,EP,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3 : LevelN true n40_T 3 n40_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x66618760]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 9 = n40_d3.length := by decide +kernel
def n40_d4 := [[EB,EP,GM,IG,KT],[EA,EP,GM,IG,KT],[EC,EM,GM,IG,KT],[EC,EM,GM,IG],[CK,EP,GM,IG,KT],[EF,EP,GM,IG,KT],[CT,EP,GM,IG,KT],[EG,EP,FL,GM,KT],[CL,EP,GM,IG,KT],[DG,EP,GM,IG,KT],[EM,EP,FL,GM,IG],[AB,EP,FL,GM,IG],[EM,EP,GM,HP,IG],[EB,EP,FL,GM,KT],[CL,EP,FL,GM,KT],[EF,EM,EP,GM,IG],[DG,EP,FL,GM,KT],[EM,EP,FL,GM],[AB,EP,FL,GM],[AB,AY,EP,GM],[AR,EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 9) (nx := n40_x3) (hintWords 32 102 [0xa0141489894d92c124215a1080a046086070d43e3850820d54abc240ed5400126305d300c93083609034439e0e3e0e6300053dca3]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 21 = n40_d4.length := by decide +kernel
def n40_d5 := [[EC,EP,GM,IG,KT],[EG,EP,GM,IG,KT],[EM,EP,GM,IG,KT],[EM,EP,GM,IG],[AB,EP,GM,IG],[EP,GM,HP,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 21) (nx := n40_x4) (hintWords 64 85 [0x311c7c0014018519a1c51eabad005140000180010000b04113ac30e3005115000004000a451530009c30ce0040c39a50c00114000030009051633c410e000003,0x414410410414d344bc3dc3a0568a2808804cb8492e06400000000000051491491452cb1401401f51877d8006000000000000440cc619d]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 6 = n40_d5.length := by decide +kernel
def n40_d6 := [[EP,GM,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6 : LevelN true n40_T 6 n40_d6 :=
  levelStep_fast (nl := 6) (nx := n40_x5) (hintWords 32 102 [0x21493194751e083bd812282300100f00c0e]) n40_cfg n40_l5 n40_len5 rfl (by decide +kernel)
def n40_x6 := toC16 n40_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len6 : 1 = n40_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 7 :=
  lowSearch n40_B n40_l6 (by decide +kernel)
def n41_T : Nat := 0x3cccf0803cccf080
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n41_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n41_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xcccccccc,6,[0,4,2,3],false) :=
  mkSlice (w := 2) n41_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f0f0f0,6,[0,3,1,4],false) :=
  mkSlice (w := 4) n41_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0x55005500,4,[2,1,4],false) :=
  mkSlice (w := 8) n41_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s5 : SliceProp true n41_R n41_T (0x55550000,4,[1,2,3],false) :=
  mkSlice (w := 16) n41_B n1_B n1_L (by decide +kernel)
def n41_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0xcccccccc,6,[0,4,2,3],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0x55005500,4,[2,1,4],false),(0x55550000,4,[1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
  · exact n41_s5
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(3,[]),(1,[]),(1,[(0,2,3)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[7,12,13,14,15,18,19,22,23,26,27,28,29],[0,1,2,3,4,5,6,8,9,10,11,16,17,20,21,24,25,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [0x80,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def n41_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x800,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x40000000,0x80000000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [1,4,0,2,3,5,6]
def n41_d7 := [[EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7 : LevelN true n41_T 7 n41_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4d68dc9129096c9291249745615150904809048]) n41_cfg (LevelN_nil true n41_T 6) rfl rfl (by decide +kernel)
def n41_x7 := toC16 n41_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len7 : 1 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 8 :=
  lowSearch n41_B n41_l7 (by decide +kernel)
def n42_T : Nat := 0x3ff034f4ff00e444
def n42_R : List Nat := [0,1,2,3,4,5]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,5,13),(4,2,18),(5,4,36)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555555555555555,8,[4,3,2,5,1],false) :=
  mkSlice (w := 0) n42_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaaaaaaaaaaaaaa,7,[4,2,3,5,1],false) :=
  mkSlice (w := 1) n42_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0x3333333333333333,5,[2,3,4,5,0],false) :=
  mkSlice (w := 0) n42_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xf0f0f0f,4,[3,4,1,0],false) :=
  mkSlice (w := 0) n42_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xff00ff00ff00ff00,8,[4,0,2,1,5],false) :=
  mkSlice (w := 8) n42_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0x5555000055550000,5,[3,2,5,1],false) :=
  mkSlice (w := 16) n42_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s6 : SliceProp true n42_R n42_T (0xffffffff,6,[3,2,4,1,0],false) :=
  mkSlice (w := 0) n42_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s7 : SliceProp true n42_R n42_T (0x2222222222222222,4,[2,3,4,5],false) :=
  mkSlice (w := 1) n42_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s8 : SliceProp true n42_R n42_T (0x4444444444444444,5,[2,5,3,4],true) :=
  mkSlice (w := 2) n42_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s9 : SliceProp true n42_R n42_T (0x8888888888888888,6,[4,2,3,5],false) :=
  mkSlice (w := 3) n42_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s10 : SliceProp true n42_R n42_T (0x5050505,3,[3,1,4],false) :=
  mkSlice (w := 0) n42_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s11 : SliceProp true n42_R n42_T (0xa0a00000a0a0,4,[3,5,1],false) :=
  mkSlice (w := 5) n42_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s12 : SliceProp true n42_R n42_T (0x5500550055005500,5,[4,1,2,5],false) :=
  mkSlice (w := 8) n42_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s13 : SliceProp true n42_R n42_T (0xaa00aa00aa00aa00,4,[4,2,1,5],false) :=
  mkSlice (w := 9) n42_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s14 : SliceProp true n42_R n42_T (0x555500005555,5,[1,2,5,3],false) :=
  mkSlice (w := 0) n42_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s15 : SliceProp true n42_R n42_T (0xaaaa0000aaaa,5,[2,3,5,1],false) :=
  mkSlice (w := 1) n42_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s16 : SliceProp true n42_R n42_T (0xaaaa0000aaaa0000,5,[3,2,5,1],false) :=
  mkSlice (w := 17) n42_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s17 : SliceProp true n42_R n42_T (0xaaaaaaaa00000000,5,[4,2,3,1],false) :=
  mkSlice (w := 33) n42_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s18 : SliceProp true n42_R n42_T (0xc3c3c3c3c3c3c3c3,8,[4,0,1,3,5],false) :=
  mkEqSlice (src := 1) (dst := 2) n42_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s19 : SliceProp true n42_R n42_T (0xc0c0c0c,3,[0,4,3],true) :=
  mkSlice (w := 2) n42_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s20 : SliceProp true n42_R n42_T (0xc0c0c0c0c0c0c0c0,5,[3,5,0,4],true) :=
  mkSlice (w := 6) n42_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s21 : SliceProp true n42_R n42_T (0xcc00cc00cc00cc00,4,[5,2,0,4],true) :=
  mkSlice (w := 10) n42_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s22 : SliceProp true n42_R n42_T (0xcccc3333cccc3333,8,[0,2,3,1,5],false) :=
  mkEqSlice (src := 1) (dst := 4) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s23 : SliceProp true n42_R n42_T (0xcccc0000cccc,6,[3,5,0,2],true) :=
  mkSlice (w := 2) n42_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s24 : SliceProp true n42_R n42_T (0x4444000044440000,4,[3,2,5],false) :=
  mkSlice (w := 18) n42_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s25 : SliceProp true n42_R n42_T (0xcccccccc,4,[0,4,2,3],true) :=
  mkSlice (w := 2) n42_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s26 : SliceProp true n42_R n42_T (0xcccccccc00000000,6,[3,2,0,4],true) :=
  mkSlice (w := 34) n42_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s27 : SliceProp true n42_R n42_T (0xf000f000f000f000,5,[0,4,1,5],false) :=
  mkSlice (w := 12) n42_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s28 : SliceProp true n42_R n42_T (0x5050000050500000,4,[3,5,1],false) :=
  mkSlice (w := 20) n42_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s29 : SliceProp true n42_R n42_T (0xf0f0f0f0,4,[3,1,0,4],false) :=
  mkSlice (w := 4) n42_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s30 : SliceProp true n42_R n42_T (0xf0f0f0f00000000,4,[3,4,1,0],false) :=
  mkSlice (w := 32) n42_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s31 : SliceProp true n42_R n42_T (0xff000000ff00,7,[2,0,1,5],false) :=
  mkSlice (w := 8) n42_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s32 : SliceProp true n42_R n42_T (0xff00ff00,4,[4,2,1,0],false) :=
  mkSlice (w := 8) n42_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s33 : SliceProp true n42_R n42_T (0xff00ff0000000000,5,[4,0,2,1],false) :=
  mkSlice (w := 40) n42_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s34 : SliceProp true n42_R n42_T (0xffff,4,[2,3,1,0],false) :=
  mkSlice (w := 0) n42_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s35 : SliceProp true n42_R n42_T (0xffff00000000,5,[2,0,1,3],false) :=
  mkSlice (w := 32) n42_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s36 : SliceProp true n42_R n42_T (0x5555000000000000,4,[2,3,1],false) :=
  mkSlice (w := 48) n42_B n0_B n0_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555555555555555,8,[4,3,2,5,1],false),(0xaaaaaaaaaaaaaaaa,7,[4,2,3,5,1],false),(0x3333333333333333,5,[2,3,4,5,0],false),(0xf0f0f0f,4,[3,4,1,0],false),(0xff00ff00ff00ff00,8,[4,0,2,1,5],false),(0x5555000055550000,5,[3,2,5,1],false),(0xffffffff,6,[3,2,4,1,0],false),(0x2222222222222222,4,[2,3,4,5],false),(0x4444444444444444,5,[2,5,3,4],true),(0x8888888888888888,6,[4,2,3,5],false),(0x5050505,3,[3,1,4],false),(0xa0a00000a0a0,4,[3,5,1],false),(0x5500550055005500,5,[4,1,2,5],false),(0xaa00aa00aa00aa00,4,[4,2,1,5],false),(0x555500005555,5,[1,2,5,3],false),(0xaaaa0000aaaa,5,[2,3,5,1],false),(0xaaaa0000aaaa0000,5,[3,2,5,1],false),(0xaaaaaaaa00000000,5,[4,2,3,1],false),(0xc3c3c3c3c3c3c3c3,8,[4,0,1,3,5],false),(0xc0c0c0c,3,[0,4,3],true),(0xc0c0c0c0c0c0c0c0,5,[3,5,0,4],true),(0xcc00cc00cc00cc00,4,[5,2,0,4],true),(0xcccc3333cccc3333,8,[0,2,3,1,5],false),(0xcccc0000cccc,6,[3,5,0,2],true),(0x4444000044440000,4,[3,2,5],false),(0xcccccccc,4,[0,4,2,3],true),(0xcccccccc00000000,6,[3,2,0,4],true),(0xf000f000f000f000,5,[0,4,1,5],false),(0x5050000050500000,4,[3,5,1],false),(0xf0f0f0f0,4,[3,1,0,4],false),(0xf0f0f0f00000000,4,[3,4,1,0],false),(0xff000000ff00,7,[2,0,1,5],false),(0xff00ff00,4,[4,2,1,0],false),(0xff00ff0000000000,5,[4,0,2,1],false),(0xffff,4,[2,3,1,0],false),(0xffff00000000,5,[2,0,1,3],false),(0x5555000000000000,4,[2,3,1],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
  · exact n42_s6
  · exact n42_s7
  · exact n42_s8
  · exact n42_s9
  · exact n42_s10
  · exact n42_s11
  · exact n42_s12
  · exact n42_s13
  · exact n42_s14
  · exact n42_s15
  · exact n42_s16
  · exact n42_s17
  · exact n42_s18
  · exact n42_s19
  · exact n42_s20
  · exact n42_s21
  · exact n42_s22
  · exact n42_s23
  · exact n42_s24
  · exact n42_s25
  · exact n42_s26
  · exact n42_s27
  · exact n42_s28
  · exact n42_s29
  · exact n42_s30
  · exact n42_s31
  · exact n42_s32
  · exact n42_s33
  · exact n42_s34
  · exact n42_s35
  · exact n42_s36
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(34,[]),(3,[]),(2,[]),(29,[]),(13,[]),(5,[]),(10,[]),(30,[]),(21,[]),(20,[]),(17,[]),(15,[]),(12,[]),(23,[]),(8,[]),(14,[]),(27,[]),(4,[(0,2,4)]),(4,[(2,2,4)]),(33,[]),(0,[]),(4,[]),(31,[]),(11,[]),(4,[(0,2,3)]),(26,[]),(19,[]),(28,[]),(18,[]),(25,[]),(6,[]),(1,[]),(0,[(0,2,3)]),(36,[]),(32,[]),(31,[(0,0,3)]),(4,[(0,2,4),(1,0,5)]),(15,[(0,0,2)]),(4,[(0,2,4),(1,1,5)]),(16,[(0,1,2)]),(4,[(0,2,4),(2,3,5)]),(5,[(0,1,2)]),(8,[(0,0,1)]),(23,[(0,1,3)]),(35,[]),(31,[(2,0,3)]),(0,[(2,2,3)]),(11,[(0,0,2)]),(16,[(0,1,3)]),(15,[(0,0,3)]),(17,[(0,1,3)]),(4,[(3,1,3)]),(15,[(0,1,3)]),(17,[(0,2,3)]),(4,[(1,1,3)]),(16,[(0,0,3)]),(0,[(0,1,4),(0,2,3)]),(12,[(0,2,3)]),(4,[(1,1,3),(0,2,4)]),(16,[(0,0,3),(0,1,2)]),(16,[]),(15,[(0,0,1),(0,0,2)]),(15,[(0,0,1)]),(0,[(0,2,4),(0,2,3)]),(20,[(1,1,3)]),(15,[(2,0,1)]),(4,[(0,2,4),(1,1,3)]),(11,[(0,1,2)]),(16,[(0,1,2),(0,3,4)]),(24,[(0,1,2)]),(24,[]),(4,[(3,1,3),(0,2,4)]),(15,[(2,0,2)]),(8,[(2,0,1)]),(14,[(2,1,2)]),(5,[(2,1,2)]),(31,[(3,1,2)]),(22,[]),(9,[]),(0,[(0,2,4)]),(3,[(2,2,3)]),(30,[(2,2,3)]),(11,[(2,0,2)]),(4,[(0,2,3),(3,1,3)]),(0,[(0,2,4),(2,1,5)]),(11,[(2,1,2)]),(22,[(0,2,3)]),(1,[(0,2,4)]),(0,[(0,1,4)]),(36,[(0,1,2)]),(17,[(2,2,3)]),(0,[(0,2,3),(0,1,4)]),(12,[(2,2,3)]),(0,[(2,2,3),(0,1,4)]),(4,[(2,2,4),(3,1,3)]),(0,[(0,3,4)]),(15,[(0,2,3)]),(4,[(3,1,3),(0,3,4)]),(16,[(0,2,3)]),(0,[(0,3,4),(0,2,3)]),(16,[(0,2,3),(0,1,2)]),(0,[(0,1,2)]),(0,[(0,1,2),(0,2,3)]),(4,[(0,2,4),(3,1,3)]),(8,[(0,0,1),(1,3,4)]),(9,[(0,1,3)]),(17,[(1,0,1)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(2,1,5)]),(16,[(2,1,2)]),(33,[(3,1,3)]),(0,[(0,1,3)]),(4,[(3,1,2)]),(23,[(3,2,3)]),(4,[(3,1,2),(1,0,5)]),(9,[(2,1,3)]),(9,[(0,1,3),(1,0,4)]),(12,[(0,2,3),(1,0,4)]),(4,[(1,0,1)]),(20,[(1,2,3)]),(27,[(1,0,1)]),(14,[(0,1,2)]),(29,[(1,2,3)]),(31,[(0,0,3),(2,1,4)]),(14,[(0,1,2),(0,1,3)]),(34,[(0,0,1)]),(31,[(0,0,3),(2,0,3)]),(15,[(0,0,2),(0,0,1)]),(17,[(1,0,1),(0,2,4)]),(14,[(0,1,3)]),(4,[(1,0,1),(0,2,5)]),(31,[(0,0,1),(0,0,3)]),(28,[(0,1,2)]),(4,[(0,2,4),(1,0,1)]),(4,[(1,0,1),(0,2,4)]),(5,[(0,1,2),(0,3,4)]),(14,[(0,1,3),(0,1,2)]),(0,[(0,2,3),(2,0,5)]),(23,[(3,1,3)]),(4,[(2,2,4),(1,0,1)]),(31,[(0,0,2)]),(31,[(0,0,2),(0,3,4)]),(26,[(1,2,3)]),(31,[(0,0,2),(2,3,4)]),(4,[(0,2,3),(1,0,1)]),(20,[(1,2,3),(3,1,4)]),(31,[(0,0,3),(0,0,2)]),(31,[(0,0,2),(0,0,3)]),(31,[(2,0,3),(0,0,2)]),(33,[(1,0,1)]),(31,[(3,0,2)]),(31,[(3,0,2),(2,3,4)]),(23,[(0,1,3),(2,2,4)]),(31,[(0,2,3)]),(4,[(1,0,1),(0,3,4)]),(4,[(0,3,4),(1,0,1)]),(26,[(1,2,3),(1,1,3)]),(5,[(0,2,3)]),(5,[(0,2,3),(0,1,2)]),(31,[(0,2,3),(0,0,3)]),(31,[(2,2,3),(2,0,4)]),(31,[(2,2,3)]),(31,[(0,0,3),(2,2,3)]),(31,[(2,2,3),(0,0,3)]),(27,[(1,0,1),(3,3,4)]),(35,[(0,0,3)]),(31,[(0,0,3),(0,2,4)]),(31,[(0,0,3),(2,2,4)]),(31,[(0,0,3),(0,1,4)]),(20,[(1,1,2),(1,3,4)]),(27,[(1,0,1),(1,3,4)]),(31,[(0,0,3),(1,1,4)]),(35,[(1,0,1)]),(5,[(0,1,2),(3,3,4)]),(14,[(2,1,3),(0,1,2)]),(35,[(3,0,1)]),(31,[(2,0,3),(0,0,3)]),(5,[(0,1,2),(0,0,3)]),(5,[(0,0,3),(0,1,2)]),(14,[(0,1,2),(0,3,4)]),(5,[(3,1,2)]),(5,[(0,0,3)]),(20,[(1,2,3),(3,0,4)]),(23,[(0,2,3)]),(23,[(0,2,3),(0,1,3)]),(14,[(3,1,2)]),(31,[(0,0,1)]),(5,[(0,1,3)]),(31,[(3,0,1),(2,2,4)]),(31,[(3,0,1)]),(31,[(3,0,1),(2,3,4)]),(31,[(0,0,3),(3,0,1)]),(31,[(3,0,1),(0,0,3)]),(36,[(2,0,2)]),(36,[(0,0,2)]),(23,[(0,1,3),(1,2,4)]),(17,[(2,1,3)]),(26,[(1,2,3),(3,1,4)]),(23,[(3,1,3),(0,1,3)]),(23,[(0,1,3),(3,1,3)]),(31,[(0,0,3),(0,1,3)]),(31,[(0,0,3),(2,1,3)]),(31,[(2,1,3),(0,0,3)]),(0,[(0,2,3),(2,4,5)]),(28,[(2,1,2)]),(31,[(1,0,3)]),(4,[(1,0,1),(2,2,4)]),(20,[(2,2,3)]),(31,[(3,0,3)]),(23,[(0,1,2)]),(4,[(1,0,1),(0,4,5)]),(31,[(0,1,3)]),(31,[(2,1,3),(2,2,4)]),(31,[(2,1,3),(2,0,4)]),(31,[(2,1,3)]),(23,[(3,1,2)]),(4,[(3,0,1)]),(4,[(3,0,1),(0,2,3)]),(26,[(2,2,3)]),(33,[(3,0,1)]),(27,[(2,0,1)]),(4,[(0,3,4),(3,0,1)]),(4,[(3,0,1),(0,3,4)]),(4,[(3,0,1),(0,2,4)]),(4,[(2,2,4),(3,0,1)]),(4,[(3,0,1),(2,2,4)]),(31,[(3,0,3),(2,2,4)]),(0,[(0,2,3),(0,1,5)]),(0,[(0,2,3),(1,0,5)]),(33,[(1,0,2)]),(26,[(1,1,3)]),(26,[(3,1,3)]),(33,[(2,0,2)]),(0,[(3,2,3)]),(23,[(1,1,2)]),(4,[(3,1,4),(2,2,5)]),(26,[(0,0,2)]),(4,[(3,1,4)]),(23,[(2,1,2)]),(4,[(3,1,4),(1,0,5)]),(20,[(1,0,3)]),(20,[(1,0,2)]),(20,[(3,0,2)]),(4,[(2,2,3)]),(23,[(0,0,3)]),(28,[(0,0,2)]),(23,[(2,0,3)]),(9,[(3,1,2)]),(26,[(2,0,1)]),(9,[(3,1,3)]),(4,[(3,0,3),(0,2,3)]),(5,[(0,1,3),(0,1,2)]),(20,[(1,1,2)]),(20,[(3,1,2)]),(20,[(3,1,3)]),(18,[(2,2,3)]),(23,[(0,0,3),(0,1,3)]),(27,[(1,1,2)]),(31,[(0,0,2),(1,0,2)]),(31,[(1,0,2)]),(26,[(1,0,1)]),(23,[(2,0,1)]),(31,[(1,0,2),(0,3,4)]),(9,[(2,1,2)]),(31,[(2,0,2)]),(23,[(3,0,3)]),(31,[(2,0,2),(0,0,3)]),(31,[(2,0,3),(2,0,2)]),(4,[(0,3,4)]),(31,[(0,2,3),(2,0,4)]),(4,[(3,3,4)]),(9,[(3,2,3)]),(31,[(3,2,3)]),(31,[(3,2,3),(2,0,4)]),(23,[(3,0,1)]),(26,[(1,1,2)]),(26,[(3,1,2)]),(31,[(0,0,3),(1,2,4)]),(4,[(0,2,4),(1,3,5)]),(4,[(0,2,4),(2,1,5)]),(0,[(0,1,4),(2,2,3)]),(31,[(3,0,3),(1,2,4)]),(0,[(3,2,3),(0,1,4)]),(28,[(2,0,2)]),(4,[(1,0,3)]),(4,[(1,0,3),(0,2,4)]),(4,[(3,0,3),(0,3,4)]),(4,[(3,0,3)]),(4,[(3,0,3),(0,2,4)]),(26,[(1,1,3),(0,0,4)]),(26,[(2,1,3)]),(18,[(0,2,4)]),(33,[(1,1,2)]),(4,[(3,3,4),(1,1,5)]),(4,[(3,3,4),(2,2,5)]),(0,[(0,1,2),(2,4,5)]),(26,[(0,0,1)]),(0,[(0,2,3),(0,1,2)]),(27,[(1,0,3)]),(27,[(2,0,3)]),(23,[(0,1,3),(0,0,3)]),(27,[(1,1,3)]),(4,[(0,2,4),(2,0,5)]),(20,[(3,1,2),(1,3,4)]),(27,[(2,0,3),(1,1,4)]),(16,[(3,1,2)]),(4,[(3,0,2)]),(4,[(3,0,2),(0,2,4)]),(18,[(2,2,4)]),(17,[(2,0,1)]),(0,[(0,2,3),(0,1,3)]),(9,[(0,1,3),(1,0,1)]),(0,[(0,1,3),(2,4,5)]),(23,[(0,0,1)]),(31,[(2,0,3),(2,2,4)]),(4,[(3,0,4),(2,2,5)]),(4,[(3,0,4)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[2,6,10,13,14,15,24,25,26,27,28,29,30,31,34,36,37,38,39,42,44,45,52,53,54,55,56,57,58,59,60,61],[0,1,3,4,5,7,8,9,11,12,16,17,18,19,20,21,22,23,32,33,35,40,41,43,46,47,48,49,50,51,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,64,0x400,0x2000,0x4000,0x8000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x40000000000,0x100000000000,0x200000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n42_QM : List Nat := [1,2,8,16,32,0x80,0x100,0x200,0x800,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x100000000,0x200000000,0x800000000,0x10000000000,0x20000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x4000000000000000,0x8000000000000000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 318 318 4294967295 32 32 4294967296 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [2,4,10,7,24,6,1,30,11,42,35,27,28,8,3,0x7b,0,12,16,34,14,15,20,26,17,45,0x78,0x7a,9,40,13]
def n42_d3 := [[FP,HY,HZ,KJ],[GV,HY,KJ,KU],[CF,FP,HY,KT],[FP,HR,HY,KJ],[BV,FP,HY,KL],[FP,HL,HY,KJ],[GM,GQ,HY,KJ],[GM,HY,JB,KJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 8 = n42_d3.length := by decide +kernel
def n42_d4 := [[BO,DO,FZ,HY,LR],[DH,DO,HY,KT,LR],[DO,FR,HY,KT,LR],[CX,GM,HY,KJ,LT],[FP,HY,HZ,KT,MF],[BV,FP,HY,IG,KJ],[BV,GM,HY,HZ,KJ],[BV,GV,HY,KJ,MJ],[BV,FP,HY,KJ,MJ],[DB,GM,HY,KJ,MJ],[DI,GM,HY,KJ,KT],[DI,GM,HY,KJ],[DF,GM,HY,KT,LT],[DF,GM,HY,KJ,LT],[AZ,BV,GM,HY,KJ],[GM,HY,IS,KJ,LT],[AZ,FX,HY,KJ,LT],[BQ,GM,HY,KT,LT],[BQ,GM,HY,KJ,LT],[BI,GM,HY,KJ,MI],[DJ,FP,HY,KT,LT],[BT,FP,HY,KT,LT],[FP,HY,KJ,KT,LT],[FP,HY,KJ,LT],[GM,HL,HY,KJ,LT],[BT,BV,GV,HY,KT],[BV,GV,HY,KJ,KT],[BV,GV,HY,KJ],[BV,DJ,GM,HY,KT],[BV,FP,GM,HY,KJ],[FP,HR,HY,KT,MF],[BV,FP,HY,KT,MG],[BV,DJ,FP,HY,KT],[BT,BV,FP,HY,KT],[BV,FP,HY,KJ,KT],[BV,FP,HY,KJ,MF],[BV,FP,HY,KJ],[M,BV,FP,HY,KT],[AJ,BV,FP,HY,MF],[BV,GM,HL,HY,KJ],[BV,FX,GM,HY,KJ],[BI,BV,GM,HY,KJ],[GM,HY,JY,KJ,LT],[DB,FX,GM,HY,KJ],[DB,GM,HY,KJ],[BI,FX,GM,HY,LT],[FT,GM,HY,KJ,LT],[GM,HY,KJ,KY,LT],[BV,FP,HY,KT,LF],[BV,GV,HP,KT,MD],[BV,CQ,GM,KT,MD],[BV,CQ,FP,KT,MD],[BV,FP,HP,KT,MD],[AH,FP,HY,KT,LD],[BV,FP,HY,KT,LL],[BV,CQ,HY,KT,LY],[BV,FP,HY,KT,MB],[CW,GM,HY,KJ,LD],[BI,GM,HY,KJ,LG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 8) (nx := n42_x3) (hintWords 512 56 [0x579f4fa7aa19f51088491f67c7da09f4f47a3d508f541a024924923ecfd5cae491f4f47b441f512883ea21107d3d1e8f47b3d9ecfa88440aa7d3e9f1e89651,0x2a3e9e8f4883d1ec54895a1ed13453eac8547d151f68943]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 59 = n42_d4.length := by decide +kernel
def n42_d5_0 := [[BO,DO,EG,FZ,HY,LD],[DH,DO,EG,HY,KT,LD],[DO,EG,FR,HY,KT,LD],[BT,BV,EP,GM,HY,KT],[BV,EP,GM,HY,KJ],[BI,EP,GM,HY,KJ,LT],[CQ,EP,FP,HY,KT,LD],[EP,FP,HP,HY,KT,LD],[AX,FP,IG,IY,KT,LD],[GJ,GM,HY,KJ,LT],[CX,GM,IG,KJ,LT,MJ],[BV,GM,IG,KJ,MJ],[BV,FP,HY,IG,KT,MF],[BV,GM,HY,HZ,KT,MF],[BT,BV,GM,IG,KT],[BV,GM,HY,IG,KJ],[AZ,BV,GM,KT,MF,MJ],[AZ,GM,HY,KJ,LT,MJ],[BV,GV,HY,KT,MF,MJ],[BV,FP,HY,KT,MF,MJ],[BV,GM,HY,KJ,MJ],[FX,GM,HY,KJ,LT,MJ],[DI,GM,HY,KT,MF],[DK,GM,HY,KT,LT],[FK,GM,HY,KJ,LT],[AZ,BV,GM,HY,KT,MF],[AZ,BT,GM,HY,KT,LT],[AZ,GM,HY,KJ,LT],[CE,GM,HY,KT,LT],[GM,HV,HY,KJ,LT],[BT,GM,HY,KT,MI],[GM,HY,KJ,MI],[FP,HY,KT,LT,MF],[BT,BV,GM,HY,KT,LT],[BV,GM,HY,KJ,LT],[BV,GV,HY,KT,MF],[BV,FP,GM,HY,KT,MF],[BV,FP,HY,KT,MF],[BT,BV,GM,HY,KT],[BT,BV,GM,KT,MF],[BV,GM,HY,KJ,MF],[BV,GM,HY,KJ],[BT,GM,HY,KJ,LT],[FX,GM,HY,KJ,LT],[BI,GM,HY,KJ,LT],[GM,HY,KG,KJ,LT],[DB,FX,GM,IG,KJ,MJ],[DB,GM,IG,KJ,MJ],[AF,GM,IG,KJ,LT,MJ],[AK,GM,IG,KJ,MJ],[BV,GV,IG,KT,MD,MJ],[BV,FP,IG,KT,MD,MJ],[D,BV,FP,HY,KT,LD],[BV,GM,HY,KN,KT,LD],[BV,GM,HY,KT,LF],[GK,HP,HY,KT,LD,LT],[DI,GM,HP,HY,KT,LD],[BK,DI,GM,HY,KT,LD],[V,DI,GM,HY,IG,KT],[AZ,BV,GM,IG,KT,MD],[BV,GV,HY,IG,KT,MD],[BV,FP,HY,IG,KT,MD],[BV,GV,IG,KT,MD],[BV,FP,GM,IG,KT,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 59) (nx := n42_x4) (hintWords 512 56 [0x3d9f4f62a3dd04f6793d9ecf67b3da04f689442205480400a8502a140a8f62a150a0502a3d8a05428150a8547d3e9ecfc7e140a8fa2a141ecf602a04fe7c51,0x3da94f67b491ecf692a21ecf67d3d8aa8692259ec964b3d9ee887a258a85542a192c967aa11ecf67c3d9ed4a7b491ecf62a411ed0482a0a38f67b3da7d3e7b,0x3d9ecf67ba49ee907b3d9ecf47b3d9e9107b40a04f747151ec44223d9ecf67b529ec44923d9ed247b3e8a8f67b1551a8b46441ea8a7b3d9ed02813d9ecf6a5,0x3dd308c78a71ecf0783d9f4542a3ed34f279531e0f07b3dd30f67b44220f67b3d9e2927d3d9ec542a3d9ee967b3c9ecf67b3c1ecf67b44220f67b3d9e8f74a,0x150a8542a3e0aaa27b559ec542a150a954ab55118f646551ec542a151ecf62a3dab4f67b3d9ec547b3e0a8f7503d9e4f67b3d9ec8c783d9ecf67b151ee9e7b,0x151ec542a151ecfa2a151f4f67bab1f4f27d150aaaa463e9f4f0783e9f455533c1ecf47b15221107a442211088aaa22a8883d222a67a44549107a440a8542a,0x3d8aabf573dac0f67b3d9eac963b1586c04bafd7abb423d1e8f47aae1e91088491eab75a3d9e9249249565255825d5d249249248f47a572b9247a3e8a8547d,0x3d9ecf07b3c59cf6a53da494a92b31ee98923dd94faa53e8a8542ab156cfb59491f4f6a53d9ed247b3da4a887b3d9f4f62ab0a48f67b259ec964b3d9ec547b,0xb59f4542a3e9ecf679535b0f078531e48d66235acf2b3599e0f2783c538f16a3eda4542a15118fa783c1ed4d683d9e0f27b3d9ed4c7b151ec547b531ed4c7b,0x1130edc7a61840f4c2081ecf67b3da0904a85baded5475ba096d69031f4542a150a8fa2a15224543a5a224f76d3d8a8fa79231f48c783ed9ea2793da98f679,0x170152655cae66dbd329966a64f47a4c9e8f4c33d1e9847b3d9f88c894f9ed607b3d9ecf47b155b88c7b]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5_1 := [[BV,FP,IG,KT,MD],[CQ,FP,HY,KT,LD,LT],[FP,HP,HY,KT,LD,LT],[BV,GV,HP,HY,KT,LD],[BK,BV,GV,HY,KT,LD],[V,BV,GV,HY,IG,KT],[FP,HY,HZ,IG,KT,LD],[FP,HR,HY,IG,KT,LD],[BV,FP,HY,IK,KT,LD],[BV,CQ,FP,HY,KT,LD],[BV,FP,HY,IG,KT,LY],[BV,FP,HP,HY,KT,LD],[BK,BV,FP,HY,KT,LD],[V,BV,FP,HY,IG,KT],[GM,HY,IM,KN,KT,LD],[AZ,GM,IG,IM,KT,MD],[AZ,FZ,IG,JR,LB,LD],[DE,EP,GM,IG,KT,LD],[EP,GM,HY,KA,KT,LR],[AU,EP,GM,HY,KT,LR],[AZ,EP,FZ,HY,KT,LR],[BO,EP,FZ,GM,HY,LR],[BO,GM,HP,HY,MD,MI],[GM,HP,HY,KI,MI],[GM,HI,HP,HY,KT,MD],[AZ,EP,GM,KT,KZ,MD],[GM,GT,HY,KT,LD,LT],[O,GM,GT,HY,KT,LD],[AZ,GM,HY,JR,KJ,LD],[FX,GM,HY,JR,KJ,LD],[BI,GM,HY,JR,KJ,LD],[BT,GM,HY,KT,LG],[GM,HY,KJ,LG],[AP,BI,GM,HY,KJ,LD],[DF,EP,GM,HY,KT,LD],[DF,EP,GM,HY,KJ,LD],[EP,GM,HY,IS,KJ,LD],[AZ,EP,FX,HY,KJ,LD],[BI,EP,GM,HY,KJ,MD],[FX,GM,HF,HY,KJ,LD],[EP,GM,HY,JY,KJ,LD],[BI,EP,FX,GM,HY,LD],[EP,FT,GM,HY,KJ,LD],[BO,GM,HY,JR,KT,ME],[GM,HY,JR,KT,LB,ME],[DH,EP,GM,HY,KT,LR],[DD,EP,GM,HY,KT,LD],[DH,EP,GM,HY,JG,LD],[EP,FR,GM,HY,KT,LR],[EP,FW,GM,HY,KT,LD],[BO,EP,GM,HY,KT,ME],[BO,EP,GM,HY,JG,MD],[BO,EP,GM,HY,KS,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_1 : LevelN true n42_T 5 n42_d5_1 :=
  levelStep_fast (nl := 59) (nx := n42_x4) (hintWords 512 56 [0x100878223d58d0b633d226e576449eabb753d5c6eb743d5750a7aae5ce847a4292d24cd49226de463d225127a44214f488442210b72b8a150a7a3d1e9327a,0x151ec542a3dde0f7313d8a8542a154c26330231ec8d303d9ecf67b151ed607b3dd448c7e155dd00463d9f8387e0e1f8fc7e0e070f67e151f8307e3f1f0fd3e,0x5027e02b65ac087e155a0548023200502aa8d38094da5d2af02a150a8547c]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5 : List (List Nat) := (n42_d5_0 ++ n42_d5_1)
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := (LevelN_append n42_l5_0 n42_l5_1)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 117 = n42_d5.length := by decide +kernel
def n42_d6_0 := [[BG,EP,FZ,HY,IG,KT,LD],[BO,EP,FZ,HJ,HY,IG,LD],[EP,FZ,HJ,HY,IG,KT,MD],[EP,GM,GY,HY,KT,LD],[EP,GM,GZ,HY,KT,LB,LD],[BO,EP,GM,GZ,HY,KT,LD],[EP,GM,GZ,HY,KT,MD],[EP,GM,GY,HE,HY,KT,LD],[EP,GM,HY,IG,KF,KT,LD],[BE,EP,GM,HY,IG,KT,LD],[BO,EP,GM,HE,HY,IG,LD],[EP,GM,HE,HY,IG,KT,MD],[DH,EP,HJ,HY,IG,KT,LD],[EP,FR,HJ,HY,IG,KT,LD],[EP,EW,GM,HY,KT,LB,LD],[BO,EP,EW,GM,HY,KT,LD],[EP,GM,HY,IG,JT,KT,LD],[DH,DO,EP,IG,KT,LD,MJ],[DO,EP,FJ,IG,KT,LD,MJ],[BO,DO,EP,FZ,IG,LD,MJ],[EP,FZ,HY,IG,JE,KT,LD],[BO,DO,EP,FZ,HY,IG,LD],[DO,EP,FZ,HY,IG,KT,MD],[EP,GM,HP,HY,JE,KT,LD],[BO,DO,EP,GM,HP,HY,LD],[DO,EP,GM,HP,HY,KT,MD],[AI,DO,EP,GM,HY,KT,LD],[EP,GM,HY,IG,JC,KT,LD],[DH,DO,EP,HY,IG,KT,LD],[DO,EP,FR,HY,IG,KT,LD],[EJ,EP,GM,HY,KT,MD],[EP,GM,IG,JI,KT,MD,MJ],[EP,GM,HY,IG,JI,KT,MD],[BV,EP,GM,HY,KT,MF],[BT,EP,GM,HY,KT,LT],[EP,GM,HY,KJ,LT],[EP,FP,HY,IG,KT,LD,MJ],[EP,FP,HY,IG,KT,LD],[BV,FL,GM,IG,KT,LD,MJ],[AZ,FL,HY,IG,KT,LD,LT],[BV,FL,GM,HY,IG,KT,LD],[AX,GM,IG,IY,KT,LD],[GJ,GM,HY,KT,LT,MF],[GJ,GM,IG,KJ,LT,MJ],[B,BV,GM,HY,IG,KT,LD],[GM,IL,KT,LT,MF],[BV,GM,IG,KT,MF,MJ],[GM,HY,IG,KJ,LT,MJ],[BV,GM,HY,IG,KT,MF],[BT,GM,HY,IG,KT,LT],[GM,HY,IG,KJ,LT],[AZ,GM,HY,KT,LT,MF,MJ],[BV,GM,HY,KT,MF,MJ],[BV,GM,KT,MF,MJ],[GM,HY,KJ,LT,MJ],[FK,GM,HY,KT,LT,MF],[AZ,GM,HY,KT,LT,MF],[GM,HV,HY,KT,LT,MF],[GM,HY,KT,MF,MI],[BV,GM,HY,KT,LT,MF],[BV,GM,HY,KT,MF],[BT,GM,HY,KT,LT,MF],[BT,GM,HY,KT,LT],[GM,HY,KJ,LT,MF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_0 : LevelN true n42_T 6 n42_d6_0 :=
  levelStep_fast (nl := 117) (nx := n42_x5) (hintZip n42_h 1167 (hintWords 32 102 [0x3e31fc66480205802b07c081808bfabe3ffc7f082c0200631840000407083a20ffe0027e00007d0002039c0200800ffc00000004a40200003200001800b19fe7,0x129fa4c6ea7a97a7afea7a918369cff294a46febc694a7e9fa7e9dbc6f48fa9ea5e94f7a97f53d4807b4ed29dede63753b48020e801f00fa002c604a40000403,0xc63421fffd86fe8df37ffbfffffdffffdffffdeffbfff7bfeffbffe5fdff72825294fd294a53ffffe94a53afebfafebe94a7a94a7a94a7a94a7a94a7a94a7a9,0x1297bde97c92f4a5ff7fde97bd294a53ad6b4fd69f39bdff7bdef7ebff7bfef2bfeffbdef7bfef7cdeffbfef7bdfffbdef7bdfb7a5ff7fdef7bdff7b0c633dff,0x3ef225ef9cdfa7be6f7e9ef7a5e47fdff7bfff7bca57bfeffbdef7eb4fd3dfa7eb4f7bdeffbfef9bdeffbdef7bfefffdeffbd2f949ef94a497bd294bde94a529,0x897fdff7ea6fd253ad6b5ad6b4fd3f5a7eb4f7a5e47fdffffdef225effbfef7bf4f7e9fad3dfb7e5ef4bdef7bdeffbfef7bfefffdef9bdff7bfefdfdefdbd3f,0x1fffbfef7ffffffe4f9252f93df294a5294a52949ef7bdf39bdeffbfef7bdff7fdef9fdefffdefda5efdbd3ffffef7bfff79129269e94a5e4d69ffd69ffd7c8f,0x1ff7fdef7bfff7bdfafbdffdbde94bdff7fdef7e9e97cfe94cdff7cff3ffdf34a67ad3ff37cd2ffbfefd3e7fd7fefd2533d7f5f7ff4f7cdef9bdfffbe737be73,0x1294bdff4fd29fa53f7fdff7a5294a5ef4fffffbfff7bd2f7fdff7bdef4bfef7fd2ffbfef7bdffd3fffd6bfafebfffeb5afbf5a7e9efd6d29dfffffeb4f7bfef,0x3effbfeffbdfffffff7ffeffedefdeffbfed294fffbfff69dbd2fda5294fd3fda53b4fd2f4a52fda53b4a5e97ed3b7bffbfed29fff7bd6b7b4bd2f4a5294a529,0x35a7fd29fffeffa5ff7fdfa4a7fafebeffe9fb7a5fbcfdf97e7294bdfa7e52f7a7effbdff7ffe97bd297bfeffbf4f7e9fad3de97a5f97e5fa7ebfffbdfffffff,0x94a5e97a529fa5294a53f7fd2f4a5ff7fdfa4a5e97e9294a53ad6b4f]) (hintWords 512 56 [0x25d1932924924924854422089454292c6685a2110884444220884419a148942a19e4f2243c9188c46a09fe847ca089a813f3491a7c2b181487426208f87c30,0xa8d429f4e359acf279a69e4f2793cd3096793cd354aa552d312492a5d2924793cd2504a63cd254a7c52a9524923c9e68e9e4f20a907940d1d409f4fa74f26b,0x3e2a4f2461591ab2a8ac55c8ca8541e4f2a8235594e8844556a8a73ca04f28140892a4a63ca0503473cd4e9e6b359acd692492494a923e548f87c52a4a9c92,0x3fac4f3683cd94f2793e294f967b31f14b65b21f14a92492494a923e55d254b3e296c762b0a4ac07caf9f0f35e23575587cae2b156aa55aa88c465556d535a,0x3cda2cc793c9e56364afd716279231e56358])) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_d6_1 := [[GM,HY,KJ,LT],[D,GM,IG,KJ,LT],[BY,GM,KJ,LT,MJ],[GM,IG,KJ,LT,MC],[I,GM,IG,KJ,LT],[FX,GM,IG,KJ,LT,MJ],[GM,IG,KG,KJ,LT,MJ],[GM,IG,KH,KJ,LT,MJ],[AZ,GM,IG,KT,LT,MD,MJ],[AZ,BV,GM,IG,KT,LD,MJ],[BV,GM,IG,KT,MD,MJ],[FP,HY,IG,KT,LD,LT,MJ],[BV,GV,HY,IG,KT,LD,MJ],[BV,FP,HY,IG,KT,LD,MJ],[D,BV,GM,HY,IG,KT,LD],[D,BV,GM,HY,KT,LD],[D,BV,GM,IG,KT,LD],[GM,HY,KT,LF,LT],[GK,HY,IG,KT,LD,LT],[DI,GM,HY,IG,KT,LD],[AZ,GM,HY,IG,KT,LT,MD],[AZ,BV,GM,HY,IG,KT,LD],[BV,GM,HY,IG,KT,MD],[BV,GM,IG,KT,MD],[FP,HY,IG,KT,LD,LT],[BV,GV,HY,IG,KT,LD],[BV,FP,GM,HY,IG,KT,LD],[BV,FP,HY,IG,KT,LD],[BV,GM,HY,HZ,IG,KT,LD],[B,GM,HY,IG,IM,KT,LD],[AZ,GM,IG,IM,KT,LD,MJ],[GM,IG,IM,KT,MD,MJ],[D,GM,HY,IM,KT,LD],[O,AZ,GM,IG,KT,MD,MJ],[AZ,GM,HY,IG,IM,KT,LD],[GM,HY,IG,IM,KT,MD],[GM,IG,IM,KT,MD],[O,AZ,GM,HY,IG,KT,MD],[AN,FZ,GM,IG,IY,KT,LD],[EP,GM,IG,IY,KT,LC,LD],[EP,FE,GM,GO,HY,KT,LD],[EP,GM,GO,HP,HY,LD],[AP,GM,GO,HY,IG,KT,LD],[AZ,EP,GO,HY,IG,KT,LD],[BM,EP,GM,HY,IG,KT,LD],[BO,EP,GM,GO,HY,IG,LD],[EP,GM,GO,HY,IG,KT,MD],[EP,FZ,GM,HY,IG,KT,LV],[D,EP,FZ,GM,IG,KT,LV],[AA,EP,FZ,IG,JZ,KT,LD],[CU,EP,FZ,GM,HY,KT,LD],[EP,FI,FZ,GM,HY,KT,LD],[BO,DC,EP,FZ,GM,IG,LD],[GM,IG,JR,KA,KT,LD,MJ],[BO,FZ,GM,IG,JR,LD,MJ],[FZ,GM,IG,JR,KT,MD,MJ],[AP,GM,IG,KA,KT,LD,MJ],[AP,AU,GM,IG,KT,LD,MJ],[AP,AZ,FZ,IG,KT,LD,MJ],[AP,BO,FZ,GM,IG,LD,MJ],[EP,GM,IG,KA,KT,MD,MJ],[AU,EP,GM,IG,KT,MD,MJ],[AZ,BO,EP,FZ,IG,LD,MJ],[AZ,EP,FZ,IG,KT,MD,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_1 : LevelN true n42_T 6 n42_d6_1 :=
  levelStep_fast (nl := 117) (nx := n42_x5) (hintZip n42_h 889 (hintWords 32 102 [0x1fffbc9ff91fffbf5ffeb5ad6bf3d3f4ffbf4fd3f4fd3c9ff91ff7e9fa7eb5ffeb5ad6b4f7e9ff7fdff7fffa9bdff7ffe94ffff4fd3ffffffd253fd7f5fd7f5f,0x1fad7ca5295e5795fa7e8a52975ad6b4f7e9e5795ff7fffa9bdfa7e9effbfef994a57be73794a52e9fa7bff3d3caf2bca57e9fa7eb4f294a5d6b5ad3dfa7ffef,0xc6deffff98cf7be739bdfffbde52bdff7bdff7bdef7bdffd3e73f94a57ffef2fca5213f327bef23fe5ffffffebfffeb5ffebffd7f5a7ffeffffe5297ffd6b4f,0x3fffffef4a5e6327f3318d3318c3318c8ffde6f99ff41bfbdbdff67defffe5fdff70ffe5ffefffdfe5097cc6318d39998634ccc310cf348cf67cd3998db498c3,0x1e6f99fff98df318c6198dbd98dbdef7fdef7bfcffffff68dffe8ffd2f4bd294a5294a5efca7e97a52fcbde97bfeffbd294a52f7a7ffffdfffbd9f7fe7f78c7f,0x3fffff7fdffffdff7fffcc9498c94a52661184fb0c949bffffd84230c949bfbfed9bda77bfff7ffed8679be67b3e637cdf34d8637fe630cc6decc9fffffd7fe6,0x26634fe666d9f4a7ffdef7fdffffdeffbffffbffffbdef7fdff7bdeffbfefff333e4dfffbdeffbffffbdff7fffffbfffffdef7bdeffbfef7bfeffbdff7bdefff,0x9f1a463190664a4dffffe3ffc63210663186631063198df37cc334c6637fe6f98c630cc6998c3318df18c66198c631a7331863318c619a66198663188318cd3,0x3e0080000800100000ffc00003eb000001fc0018fe20ffe64a4c61a4df1fc6648d2931083]) (hintWords 512 56 [0x5b2d8f28140db5056c23a08f281408910281122056a8140ad56a8140ad56a245a930984c26130988140a044881409e6d767b0576b76a3c9e448463cda6b356,0x6392c964b2612c964b2592c9772635d2e64b25932e551b89118d50b8314883361a14f971b853ade8240892dc8241205056b41209047923a088e823c91ed353,0x2211300444292c664442dfc887c4c9f1327c3e1f2fd7dbe264f87c3e1f2f299bddeaaf79bcde2a977bb12d0a9f4f91089754292d1e44ba2c52cc84b2588c46,0x563115826132b1598d62637194b25e131763a562b137ebd92ee588c3e1b0b8422266c57d6326707614960b037cbd12d8c994ca6532992b264888522222bc88,0x789f8fcf680918578d1309958c4])) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_d6_2 := [[BO,EP,FZ,GM,IG,MD,MJ],[GM,HY,IG,JR,KA,KT,LD],[AU,GM,HY,IG,JR,KT,LD],[AZ,FZ,HY,IG,JR,KT,LD],[BO,FZ,GM,HY,IG,JR,LD],[FZ,GM,HY,IG,JR,KT,MD],[AP,GM,HY,IG,KA,KT,LD],[AP,AU,GM,HY,IG,KT,LD],[AP,FZ,HY,IG,KD,KT,LD],[AP,AZ,FZ,HY,IG,KT,LD],[AP,BO,FZ,GM,HY,IG,LD],[AP,FZ,GM,HY,IG,KT,MD],[DH,EP,FZ,GM,HY,IG,LD],[EP,FZ,GM,HY,IG,KT,LU],[EP,FD,GM,IG,KA,KT,LD],[AU,EP,GM,IG,KA,KT,LD],[AZ,EP,FZ,IG,KA,KT,LD],[BO,EP,FZ,GM,IG,KA,LD],[EG,EP,GM,HY,KA,KT,LD],[AO,EP,GM,HY,KA,KT,LD],[EP,FK,GM,IG,KA,KT,LD],[AZ,EP,GM,IG,KA,KT,LD],[EP,GM,HY,IG,KA,KT,MD],[AU,CR,EP,GM,IG,KT,LD],[AU,EG,EP,GM,HY,KT,LD],[AO,AU,EP,GM,HY,KT,LD],[AU,EP,GM,HY,IG,KT,MD],[EP,FZ,GM,HY,IG,KT,LM],[AZ,CR,EP,FZ,IG,KT,LD],[BO,CR,EP,FZ,GM,IG,LD],[EP,FZ,GM,HY,IG,KT,LW],[BO,EP,FZ,HY,IG,KD,LD],[EP,FZ,HY,IG,KD,KT,MD],[AZ,EG,EP,FZ,HY,KT,LD],[AO,AZ,EP,FZ,HY,KT,LD],[AZ,BO,EP,FZ,HY,IG,LD],[AZ,EP,FZ,HY,IG,KT,MD],[BO,EG,EP,FZ,GM,HY,LD],[AO,BO,EP,FZ,GM,HY,LD],[BO,EP,FZ,GM,HY,IG,MD],[FZ,GM,HY,IG,KT,MD,MI],[J,FZ,GM,HY,IG,KT,MD],[EP,GM,IG,IW,KT,MD],[EP,GJ,GM,HY,KJ,LD],[AP,GM,HY,IG,KQ,KT,LD],[BL,EP,GM,HY,IG,KT,LD],[BO,EP,GM,HY,IG,KQ,LD],[EP,GM,HY,IG,KQ,KT,MD],[BM,EP,GM,IG,IO,KT,LD],[B,BK,GM,HY,JR,KT,LD],[B,AP,BK,GM,HY,KT,LD],[B,BK,EP,GM,HY,KT,MD],[FC,GM,HP,HY,KT,LD],[EP,FH,GM,HY,KT,LD],[GM,HA,HP,HY,KT,LD],[EP,GM,HP,HY,KT,LV],[EP,GM,HP,HY,KZ,LD],[EP,GM,HP,HY,KN,LD],[GM,HP,HY,KT,MD,MI,MJ],[GM,HN,HY,JR,KT,LD],[AS,GM,HY,JR,KT,LD],[BO,GM,HP,HY,JR,LD],[GM,HP,HY,JR,KT,MD],[AP,BO,GM,HP,HY,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_2 : LevelN true n42_T 6 n42_d6_2 :=
  levelStep_fast (nl := 117) (nx := n42_x5) (hintZip n42_h 311 (hintWords 32 102 [0x3a1000032000300021ffc21f87e1f870108421107ffffe610ffe14fc263afff580073ffff5993fffc000ffe0f8000007e0f807fffce01ffe702be000000f8000,0x8000080000007f003e10018400400000032000c600000013f0000058d8000c1ff8000003bf000032000302be00001f580004840000fe000c6302be000000,0x3e050003f80631abe36100000c004840300003f800300c0002be05001ff8c9f18c6318c6358d3f0800318c7ff8c80000030001d480801800058fffffd3ff8400,10]) (hintWords 512 56 [0x561f8743e1d0e87c3e3f1f1586b359f8fe7e788f87cf23f406027e3f1f8fc7e911f8fd473f194ca80209048c4634ab08c7c9f64d51921809b238f136431f8e,0x1f8f87e])) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_d6_3 := [[AP,GM,HP,HY,KT,MD],[EP,EU,GM,HP,HY,LD],[EP,GM,HP,HY,KT,LO],[GM,HB,HP,HY,KT,LD],[DH,EP,GM,HP,HY,LD],[EP,GM,HP,HY,KT,LW],[EY,GM,HP,HY,KT,LD],[EP,GM,GP,HP,HY,LD],[EP,GM,HP,HY,KT,LK],[AM,BO,EP,GM,HP,HY,LD],[AU,BO,EP,GM,HP,HY,LD],[BO,EP,GM,HP,HY,MD],[GM,HP,HY,KT,MD,MI],[J,GM,HP,HY,KT,MD],[EP,GH,GM,HP,HY,KT,MD],[EP,GM,HP,HY,KI,MD],[GM,HY,JR,KT,KZ,LD],[AP,GM,HY,KT,KZ,LD],[AZ,EP,GM,HY,KT,KZ,LD],[EP,GM,HY,KT,KZ,MD],[AZ,BK,GM,HY,JR,KT,LD],[BK,GM,HY,JR,KT,MD],[AP,AZ,BK,GM,HY,KT,LD],[EP,GM,GT,HY,KT,LD],[AZ,BK,EP,GM,HY,KT,MD],[S,BT,EP,GM,HY,KT],[GM,HY,JR,KJ,LD,MJ],[AZ,EP,GM,HY,KJ,LD,MJ],[EP,FX,GM,HY,KJ,LD,MJ],[AZ,GM,HY,JR,KT,LD,MF],[BT,GM,HY,JR,KT,LD],[GM,HY,JR,KJ,LD],[GM,HY,KT,LG,MF],[AP,BT,GM,HY,KT,LD],[AP,GM,HY,KJ,LD],[DK,EP,GM,HY,KT,LD],[EP,FK,GM,HY,KJ,LD],[AZ,BT,EP,GM,HY,KT,LD],[AZ,EP,GM,HY,KJ,LD],[BT,EP,GM,HY,KT,MD],[BT,EP,GM,KT,MD],[EP,GM,HY,KJ,MD],[BT,EP,GM,HY,KJ,LD],[EP,FX,GM,HY,KJ,LD],[BI,EP,GM,HY,KJ,LD],[FX,GM,HF,IG,KJ,LD,MJ],[AF,EP,GM,IG,KJ,LD,MJ],[T,AZ,GM,IG,KT,LD,MJ],[BO,GM,IC,JR,KT,LD,MJ],[D,BO,GM,IG,JR,KT,LD],[D,GM,IG,JR,KT,MD],[GM,HY,JR,KT,ME,MJ],[GM,HY,JR,KN,KT,LD],[AZ,GM,IG,KT,LD,LG,MJ],[D,AP,BO,GM,IG,KT,LD],[D,AP,BS,GM,IG,KT],[AP,GM,HY,KN,KT,LD],[AZ,GM,IG,KT,MD,MI,MJ],[J,AZ,GM,IG,KT,MD,MJ],[BO,GM,IG,KT,MD,MI,MJ],[J,BO,GM,IG,KT,MD,MJ],[D,BO,EP,GM,IG,KT,MD],[BO,EP,GM,HY,KN,LD],[EP,GM,HY,KN,KT,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_3 : LevelN true n42_T 6 n42_d6_3 :=
  levelStep_fast (nl := 117) (nx := n42_x5) (hintZip n42_h 1077 (hintWords 32 102 [0x9080001b00018000fac001fc0018d5f0000057c000001d08000190001815f000000242000064000600015f000001900057d8000009080001b00318063,0x3fffb3e427fec67d294b084fcfe00007f0015f02800ffc1f57c0000009080001b0001800007c0057c0000400fac001fc001806357c000001d08000190001815f,0x21f8520084210a82c60c21231814802420c210842a0902a57ffffffff607e9fb3ff67fffffd9ffffe94fc1f1ffff60c631a58318d8318fe318c6318c6c67d9f,0x13d087e110821ffc219cc214fc3ffcffd0842148433f840000400c80001840007c210a401087e2087ff08461f8984204810a400184210a40120421507e163061,0x12f4a5ff7fde97bd294a53ffffefffdff4a7fdfa53f4f53fff7fd27c3df87e1f85294fd29fffffff7ffe87ff098df37421e982908001087e11843ff87ff0fd3f,0x21f84211fd29fffe14fc3f0fc3f4a7fffffe1ffc29fa53f4a53f4a529ea5294a52948429304000843f084c6f99214a5211a52f7a5294a5effa7e94a5294fdff,0x843908423ffc5f08841ffffffffff4a7ffc63e210429ffd3ff843ff8421113e10a7e10fc38084220ffffffc21ffc290a7a1f84213182131be6f843ff8001,0x3e1fa53ffffff0ffe14fd29fa529fa52948529ea4294a5264a4c64a4dffffe64a529325294a5294852130721c87e1c85214983f0fc21ffc2637cc90a429e8521,0x3e10e3ff10be9ffd3ffff1ff8b0217c44ffd294ffe2107ff08b1ffffffffffffa7e9effe908529087e94fd29084290849f087e1f8421104414853f4a7e927fe1,0x3eb004631fc0000401004c14801340c21084210a0206b4006b41de81ad03d2007403001ad02c63f84010040100000080dfffffff97ffc07e1c7ffffffffffd29,0x148019084210ce63084210843ff842008540098c6298c60a4000842108673184289cc01]) (hintWords 512 56 [0x3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1fb2a7e3f1f8fc7e3f4bb2c7e3f2b0fd953f2b0f87cca2b1566b12650fd171d0e8fd2d3f406027e3f29d4e7e3f1f8fc7e,0xcf1f33a7c3e4c66131981188d303f1f8fd5d3f201007e3f672567e3f3f656fdcda01019a7ed715b9a232994c7ea9d3cfc7e401f8fc7e7ee5d0b99cc1132f97,0x9691b472d96d665a4623668fc7ed1299008023560fc7e3f1fb427e3f558fc46229150155231148ba03f1f8f87e3f67e587e3f3fa58fe23119fc7ecf1f9619d,0x8091b4eb359e8cfd2d231f94da680c06d3012311b363c1e2008da54029ad07e53298fc7e3f6925c7e3f1065c4123118827eae9f8832e2091882b197118835c,0x7f3f92c964c545bb4a471f8f54da45369d4ca6b529a879fce1f8fca6d42990080])) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_d6_4 := [[GM,IG,KI,KT,MI,MJ],[AD,AO,EP,GM,HY,KT,LD],[AZ,GM,IG,JR,KT,LB,LD],[T,AZ,GM,HY,IG,KT,LD],[BO,GM,HY,IC,JR,KT,LD],[GM,HY,IC,JR,KT,MD],[GM,HY,IC,JR,KT,LB,LD],[GM,HY,JR,KT,ME],[AZ,GM,HY,IG,KT,LD,LG],[AP,GM,HY,IG,JV,KT,LD],[DH,EG,EP,GM,HY,KT,LD],[AO,DH,EP,GM,HY,KT,LD],[BO,EP,GM,HY,IG,JV,LD],[EP,GM,HY,IG,JV,KT,MD],[AO,EP,GM,HY,IT,KT,LD],[AZ,GM,HY,IG,KT,MD,MI],[J,AZ,GM,HY,IG,KT,MD],[AO,AZ,BS,EP,GM,HY,KT],[EP,FH,GM,GP,HY,LD],[AO,BD,EP,GM,HY,KT,LD],[BO,EP,GM,HY,ID,KT,LD],[EG,EP,FR,GM,HY,KT,LD],[AO,EP,FR,GM,HY,KT,LD],[BO,EG,EP,GM,HY,KT,MD],[AO,BO,EP,GM,HY,KT,MD],[BO,GM,HY,IG,KT,MD,MI],[J,BO,GM,HY,IG,KT,MD],[A,BO,EP,GM,HY,KT,MD],[GM,HY,IG,KI,KT,MI],[GM,HI,HY,IG,KT,MD],[FA,GM,HY,IG,KT,MD],[EP,FM,GM,HY,KT,MD],[EP,GB,GM,HY,IG,KT,MD],[EP,GM,HY,KS,KT,MD],[GM,HY,IG,KT,KV,MD],[AE,EP,GM,HY,IG,KT,MD],[AG,EP,GM,HY,KT,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_4 : LevelN true n42_T 6 n42_d6_4 :=
  levelStep_fast (nl := 117) (nx := n42_x5) (hintZip n42_h 294 (hintWords 32 102 [0x3ff203fdea53defd234a47f1fc7dff7e0f81291ad2beafebf8fbf5fc605ac1f20000f8d200752020020f81230000b1fc1f2017f39ca6318a5298a6618a5631ef,0xc627cc6f98c6ef4c6631864998c633ff63cc433d86318c661bff2006c1fcdfffd2627fff0fc800ffff0101f0000af801f58000f800100fe000c6307fff07fe1,0xc0000c60000148000180c64f4c6ef49f318c6f99290a4004ffff27d2918c634f420300c700001f80003180019c6031beb31d6731bab39fa6]) (hintWords 512 56 [0x1586e74ec9cce6209072c6ecaab36424562b3287c35ec4d7b0d7d035c3a3f4065b01c691af3add64ff5646130984c8ad4eaa7138134e3543a136a4758e])) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_d6 : List (List Nat) := ((n42_d6_0 ++ n42_d6_1) ++ (n42_d6_2 ++ (n42_d6_3 ++ n42_d6_4)))
theorem n42_l6 : LevelN true n42_T 6 n42_d6 := (LevelN_append (LevelN_append n42_l6_0 n42_l6_1) (LevelN_append n42_l6_2 (LevelN_append n42_l6_3 n42_l6_4)))
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 293 = n42_d6.length := by decide +kernel
def n42_d7_0 := [[EP,GM,IG,KT,MD,MJ],[GM,HY,IG,JR,KT,LD],[AZ,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KT,MD],[EP,FE,HJ,IG,KT,LD,MJ],[CT,EP,HJ,IG,KT,LD,MJ],[EP,FZ,HJ,HY,IG,KT,LD],[EP,GM,GY,IG,KT,LD,MJ],[EP,GM,GZ,HY,KT,LD],[EP,GM,IG,IP,KT,LD],[BF,EP,GM,HY,KT,LD],[EP,GM,GY,HE,IG,KT,LD,MJ],[CH,EP,GM,IG,KT,LD,MJ],[EP,GM,HE,HY,IG,KT,LD],[EP,GM,HJ,HP,HY,KT,LD],[EP,FK,HJ,HY,IG,KT,LD],[BG,EP,GM,HY,IG,KT,LD],[BO,EP,GM,HJ,HY,IG,KT,LD],[EP,GM,HJ,HY,IG,KT,MD],[EP,GM,HY,JF,KT,LD,MJ],[EP,GM,HY,JF,KT,LD],[EP,GM,IG,JD,KT,LD],[EP,EW,GM,HY,KT,LD,MJ],[EP,EW,GM,HY,KT,LD],[DN,EP,GM,IG,KT,LD,MJ],[EP,EZ,GM,HY,IG,KT,LD,MJ],[EP,EZ,GM,HY,IG,KT,LD],[D,EP,EZ,GM,IG,KT,LD],[DO,EP,FE,IG,KT,LD,MJ],[DG,DO,EP,IG,KT,LD,MJ],[DO,EP,FK,IG,KT,LD,MJ],[DL,DO,EP,IG,KT,LD,MJ],[CT,DO,EP,FZ,IG,KT,LD,MJ],[CT,DO,EP,IG,KT,LD,MJ],[DO,EP,FY,IG,KT,LD,MJ],[DC,DO,EP,FZ,IG,KT,LD,MJ],[DC,DO,EP,IG,KT,LD,MJ],[DO,EP,FZ,HY,IG,KT,LD,MJ],[DO,EP,FZ,HY,IG,KT,LD],[D,DO,EP,FZ,IG,KT,LD],[DO,EP,GJ,HY,IG,KT,LD],[DO,EP,GM,HK,IG,KT,LD,MJ],[CG,DO,EP,GM,IG,KT,LD,MJ],[DO,EP,GM,HP,HY,KT,LD,MJ],[DO,EP,GM,HP,HY,KT,LD],[EP,GM,HY,IG,JE,KT,LD,MJ],[BO,DO,EP,GM,IG,KT,LD,MJ],[DO,EP,GM,HY,IG,KT,MD,MJ],[DO,EP,GM,HY,IG,KM,KT,LD],[EP,GM,HY,IG,JE,KT,LD],[DO,EP,FK,HY,IG,KT,LD],[DO,EP,GM,HK,HY,IG,KT,LD],[BO,DO,EP,GM,HY,IG,KT,LD],[DO,EP,GM,HY,IG,KT,MD],[AI,DO,EP,GM,IG,KT,LD,MJ],[AQ,EP,GM,HY,IG,KT,LD],[DT,EP,GM,HP,HY,KT,LD],[BO,DT,EP,GM,IG,KT,LD,MJ],[BO,DT,EP,GM,HY,IG,KT,LD],[EP,GM,HY,JJ,KT,LD,MJ],[EP,GM,HY,JJ,KT,LD],[EP,GM,IG,JH,KT,LD],[EJ,EP,GM,HY,KT,LD,MJ],[EJ,EP,GM,HY,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_0 : LevelN true n42_T 7 n42_d7_0 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 2474 (hintWords 32 102 [0x8607cc05014023068400fd398ea3fcff38c0138007380056b4a0035a05154603000600200802008007380e5398ea3fc013800d680c5194a62a9430042029ce3,0xe03306c49baa50c09085200307f183a738d6212ce759cff00007383ffface73a4e63a8ff004e039c003fce35754631064f9bea50c3d0742020401f808100480,0xe319cffffffffffe2f8c631f39fe7383ff067e739087383e0c7f81e1080a1c84203839c584210525460a40908181007e0210ca0280c980e9398ea3fc0138007,0x7e9fe711c4039c0059c1f20c9f1fc7f183e320c0048c6900be73887ff801f0000000246000a5000400000ee3864700710400b1ffe2ffffffffff1294217c47,0x1615a42aea8c60180a0280100401004004000201fa731d47100e7000270188327cdf5286060c830002107ce71ffbdf93e0ff41f07c1f4813d0084017c0040040,0x3ffe00000180507c1f0000e071df0401f07e3f107dfff7bf27cece9f07c1cfd3fce2388e739fe4f93fffffff3b3e4f9fe73fd690a561c2c2b105080896711c29,0x16b591645a95f02d600616b5fc0b5fc6318c632116bfad2b5ac8b1ac7fff7a2f93fffa1064a4c738041107e0f83ff01ce751c4427fffffc9f57c6217fe007c03,0xeb39fe719ce73909f59ce43fce73a4e63a8ff008273a00739c07388e7383e73b0671fc4339c67f9ce739ce7f9ee339ce738fe319ce71b0e339fff5ad6b5a44b,0x30108421085080842e707e1407e1fa021082018860b4fd7f3ace749cc751fe0604e7f80e039c07e9fe719ce73f7a959ce7e9ce71ad5fc7fe25a8e7ffcebe8967,0x841f39c7fef7e14f521ffc3f0e3e4f859d0e0380a101ff7bffffffffc21ffc3ff87fff93fffffffffd210fd3f0ffe4f87ffffc3fe842840428084210a421,0x1ad001ad00000001ad039c04000000009201c0880006b403400008040aea8c60180a0280100401004004000201fa731d47a80e70002701aa327cdf52860a8c83,0x1f00fe0000060141f07dc00381c77c1007fbdf93e0ff41f07c0beafebfafe05ac1f4813d013e0ffc004008002c0b07fe327c7f1fc60f8c8307c6b181231a400,0x20e73bee715ce83bfffffffffc01083eb58fe8ffd63f8fe808020ef49f27d08ffcc949bff07c3f0fc1f07fe0f9ce3f93fffffe43abe3447e06b401002bf07be0,0x3fff8fe73b9df18c651ffe31fc631b9cefb86efc07080fff741ce739df739ce2b9d0708431fffffffe217fe210c6e70c6310c5ef0c63739c270ddf80e101ffee,0x631ffe3fffffe71cef8c6328c6318feee73d018c6efb86e1c07080fff741ce77dce2b9d070c7f1ffe3ffc7fffffce0c751b9c3f8fe3abb9ce43831ffe3ffc7f,0x3ff18fffffffff8fe3fffffffc7fb5bfffffffffffffffffffffffffe318c7ffffffffffffffe3f8ffffa95ffffff1a998f885ffffff18c6effffe83aaaf8c63,0x84fa944013e0f83e4fe3e018d6b47c63f91606b400fbaa58380d748a371600755c3ffc6318c771dc6318c6318c6840fe3ffc6318c631a3e340c6340dac1a0e7,0xe7ffc63ffd60ffc000fe4318c6ceacbf035a00041ff83e2756057554e035a040024fb86318c7f2017547fe4fffe94884847fe318c64213ff22d3f5a56358c84,0x631fc7718c631ffe3f8fff18c6318c7ff8fe318fe31b07f39cc949bea57fbd27c28403ff0809fffd08ffc6019d9ff8c63f8fff213ff67c673817ffaffff909f,0x3ffbab05b80172524fffffff7bff8c631f7bd62d3f5a59d38ce332526fa95df83a1607a0077e018ce7fffffc091ffffeafabffefc635ffe0083ff00fff18c63,0x640000300163200806300050000000090000c0000b02c0300c21193e10b3e10e03f0842117c2320020185811902308461305411a4210a0010842738c0000583,0x21f84420ffff27ffffffff48429f87ff27c3ffffe1ff421ffc2140421085210fc21087e1084284043ff87e80820188600f88006280007940ffc000000910000,0xc03014050020083c1007c002000100fd398ea3f80738001380de193c6f29430786418001083c738fffffc29fa43f487e1ffc9f0b3a1f87e1fa03fef7fffffff,0x3ff193e3f8fe307c641809f1afe3fa409f83ff07d2007c04001605812300d20035a0035a000000f800d6800d680680001058c1f000000013f000110002057946,0x3ffffc9f07fa0f83e05f57f5fd7f02d60]) (hintWords 512 56 [0x1309a8943a109a8226130984c26200987e3fa08f0783b185027e3b1b0d8613e1d0e860301d0e87230180c06030128943e29160b05629130984c270f89c4c25,0x220f87c43a08ec5626130ee93481dd068b47a30984c3a1d0e44c26029080a05028140a05a28147a05130984c26130984c26130ac4c2b158984c2b130984c26,0x158984c26158ac562b158ac562b158ac4c2b130984c2615898562b130ac562b158984c2b130ac4c2b130ac8226a4d128148a1cfe8f4b9f0ac4d4713114894a,0x24118562b13098562b158ac574e158ac4c261d0e856261e8140a05028140a05130984c46a6d304c2b15898562b158985626130985626130984c2613098562b,0x2d0c0a452180c0a251180c0a25129148663328944665619d40a45219d3ca45128910aa532994ca6542994ca451288c0944a25930984b24924944a24924922b,0x1b0d8783c181206154a99206c36158ac603018120603a1c8c07439181706030180ac562b158c2a42b1b0d47151028e460391b0d86c51288d8b4361b16ca251,0x358f47a47a891c563e1f55eac48241209067159a2aa2b158ac5605338acca4428990a2442d92860361b17c6c302f0d86c301b174ba362e8d86c36180d86c36,0xa6d6c5626158ac4c26ac0ac4c2615914895a22110a26c28910882b158ac5759aa8ac5646130985752158ac562b158ac4c2b158ac56261589ab005158984c2b,0x130e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d098743a1d0e8743a1d0e87c3e25930ba4aac126ae26131b8d646aa1188c462355aa66d,0x743a1d0e84d5c1d0e84c3a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e874261d0e87426])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_1 := [[EP,GM,HY,IG,JI,KT,LD,MJ],[DX,EP,GM,HY,IG,KT,MD,MJ],[EP,GM,HY,IG,JI,KT,LD],[DX,EP,GM,HY,IG,KT,MD],[EP,GM,HY,KT,LT,MF],[EP,GM,IG,KJ,LT,MJ],[EP,GM,HW,HY,KT,LD,MJ],[EP,GM,HW,HY,KT,LD],[EP,GM,IG,IL,KT,LD],[BU,EP,GM,HY,KT,LD,MJ],[BU,EP,GM,HY,KT,LD],[BV,EP,GM,HY,IG,KT,LD,MJ],[BV,EP,GM,HY,IG,KT,LD],[GM,IG,KT,LT,LX,MJ],[FK,GM,IG,KT,LD,LT,MJ],[DL,GM,IG,KT,LD,LT,MJ],[FL,GM,HY,IG,KT,LD,LT,MJ],[FL,GM,HY,IG,KT,LD,LT],[D,FL,GM,IG,KT,LD,LT],[GM,IG,KT,LD,LT,MK],[GM,IG,IY,KT,LD,LT,MJ],[GM,IG,IY,KT,LD,LT],[GJ,GM,IG,KT,LT,MF,MJ],[GJ,GM,HY,IG,KT,LD,LT],[GM,IB,IG,KT,LD,LT,MJ],[B,GM,HY,IG,KT,LD,LT],[GM,HW,KT,LT,MF,MJ],[BU,GM,KT,LT,MF,MJ],[GM,HY,IG,KT,LT,MF,MJ],[GM,HY,IG,KT,LT,MF],[GM,HY,KT,LT,MF,MJ],[GM,HY,KT,LT,MF],[D,GM,IG,KT,LT,MF],[BY,GM,KT,LT,MF,MJ],[GM,IG,KJ,LT,MF,MJ],[GM,IG,KJ,LT,MJ],[GM,IG,KT,LT,MC,MF],[I,GM,IG,KT,LT,MF],[GM,HW,HY,KT,LD,LT,MJ],[GM,HW,HY,KT,LD,LT],[FQ,IG,KT,LD,LT,MJ],[GM,IG,KT,LD,LT,MM],[GM,IG,IL,KT,LD,LT,MJ],[GM,IG,IL,KT,LD,LT],[BU,GM,HY,KT,LD,LT,MJ],[BU,GM,HY,KT,LD,LT],[AZ,GM,HY,IG,KT,LD,LT,MJ],[AZ,GM,IG,KT,LD,LT,MJ],[GM,HY,IG,KT,LT,MD,MJ],[GM,IG,KT,LT,MD,MJ],[GM,HY,IG,KT,LD,MI,MJ],[BV,GM,HY,IG,KT,LD,LT,MJ],[BV,GM,HY,IG,KT,LD,MJ],[BV,GM,IG,KT,LD,MJ],[D,GM,HY,IG,KT,LD,LT],[D,GM,HY,KT,LD,LT],[GM,HY,IG,KT,LD,LS,LT],[H,GM,HY,IG,KT,LD,LT],[FK,GM,HY,IG,KT,LD,LT],[AZ,GM,HY,IG,KT,LD,LT],[GM,HY,IG,KT,LT,MD],[GM,HV,HY,IG,KT,LD,LT],[GM,HY,IG,KT,LD,MI],[BV,GM,HY,IG,KT,LD,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_1 : LevelN true n42_T 7 n42_d7_1 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 3773 (hintWords 32 102 [0x12930c7f07c2c0fc00efc1f39faa5192930c0aff7bff87ff07fe1013fffffff41fe7ffc8a57d9f1a940fffff213e4ffe45f81ad00020ffc006b4080049f803c8,0x1294a529fa7e94a5294fd3f4a5294fffffa5294a5294ebfafebfafa53f4a5294a5294a53d4a53d4a53d4a53d4a53d4a53d4a529493ffffffdea86a1a52cef586,0x1a01ec000400100163294a59fff3294a52689fffe64214a52fc9a26bff994a52ebfafeb5ad7ca52fca5294a5f94a5f94a5f94a5f94a5f94a5f94a54a5294fd29,0x3e9da404d837b003602000b4af6bfafe05ac005ac09d8f691ec7b1836320c00da47b1a404d8d7b181ad001ad0000001400d8000000009a404000050000d6800d,0x210a7010842100421525469180c3014050029024200802002000100e9398ea3880738001380d21c9269294304864180010824738f694ef7b03120f83e0ded20,0x380ed29d8842104420a769da53b4ed21da49b0ed3b4ed214a438d877b0a361dec3bd853b4877b4843b4842840421084a5085080876148761dee018860108501,0xc326c9b26f6926f6936f6426cc4d936018d2436fea56c1b0ec3b06d29fff6711f7b018c626f6c1ed13930db2187bd9a48301ad0002087ce606d29def6162438,0x2053421f87e1f84205294b02c0b0296052ce73994a52fca5840bad6b5ad48a5294a5840bad6b5a86a05816108421a86a1a86a0cded3f4909fda58967d06fec7b,0x37a3693a4e8dafebfad191a36b5fd7e0464346420c6d1a0880cdf368cf7c21ff98d084a10318c637fff368c8340c8840df37ccf7c210840c684a1081610848d0,0x359d7f444411084210d4350d4350d435018d84d6bff26b5ad6bfffff5fd7f5fd7f5fd7f5ad688cd7ffafa34818d84d1344d6b5affc8466be4d135ad6b5fd6d29,0x21a81a1a86a1a84090318c630cc6ffccc3421291a05818c6318dfffcc6268cf7991a31a1a81a088411042108423284210844208fb33fce5084208844208d6b3a,0x1067bdf37bfeffbdff7bdef7cdef7ebff7bdef7be4f2bfeffbdef7bfef21084840866108437c90240c6318df37cda8409a3135a3689a21904d10d08420686a1a,0x27942108fa11accf3affcc842086fca10948d9294b337ffffc21a442158560337cdffbcdf33fff318c641908318c635766498c631be6f9bff31b46318c6218c6,0xa5294a5294b3ffe65294a5294a52925294a45914b22ca5296bff994a5294a52ebfafca5292333ca11accf3afffe8ccd08ad7694ecc949be8fa3e8d234831863,0xaf7fdff7bdefd69fa7bf4fd69ef2bde57be45295e52bde52bfff794af794a5294afffde57bca5294bad6b5f9c9ef93e4f2bdef2bcb22c9f27ca4f949e5294a5,0x1297935a7ff5a7ff5fd7dff23c897fdff7ea6fd3dfad253ad6b5ad6b4fd3f5a7eb4f7bdef7912f791f39bdeffbffa7be6f7e9ef7bde9791ff7fdefcbdff93de5,0x1f3fa5337a66f7cd3f7cff3ffdf39cdeffcff39a533d69f9cbff2fcdf34c9ff7fdfa7cffaffdfa7bf5a4a67afebeffe9e9d3de44eb5a7bffafe8894935a7e9e9,0x1ff7934fd3f5a7bf5afff5ad6b5a7bf5fd4deffbfeffbfffd4deffbfe9fa53f4ffff4a7fffffe94fffffffe9fa7ffffffa4a75a4a7fafebfafebe97cde97cde9,0x35ad3dfa7e9efd3dfffbffa7bc9f7ffefd6b4f7ff5fd13ff23fff7e9efd6bffd6b5ad7e7a7e9ef7c9f2d3ff27e9fa7e9fa7ff4f793fad69effebfa27fe4d69fa,0x3fffe8a526bfafea7afe8a5febfafeb5ad15ff995e57fe657bca5794a5795e52be73797e5294a5d3f4f7fe7a7974f2bcaf295fa7e9fad3f452bcafd14a52975a,0x1efd3f4f7fdff2cde52bde52be65295e5295eff97e57ce6f294a52e9fa7e9effcf4f2bcaf295fa7e8af795fad3ca52975ad6b4f7e8b32cff39ffe52fffafcf5f,0x19bf9370823652959bdef68def7bda669d9370d9505fa11f46ca57bca5294af7fcbf294a52974f2bcaf295fa7e8af794a52975ad6b4f7e8b37bcaf2bfeffff53,0x250d7e1a86a1a86a1bda7694ef6c4a77bded244ef7b4b13bfffffdef7bda53f4ed3b26f7bded3bd937bd9129def694efffffffffff7bded3b4ed3b4ec63fa11f,0x25242108fa08897ff294bfafcb5fd11084225ffca5ffcb5fd7f5ad6a1291212fcbf294bffffff28425267ff29689ff90922421294a5fd7e5a2689a87e1084212,0xc949b5fd7cdfd1b5ad68c6910c9318c630cc6420cc318d291a1031a46318a631bfff98c8419e6999f0414c6420c68561f97e48fcbf294a5f4210897ff2933ff,0x13bdefe847d9bfeb702c11b294acd211fdef6846f7bdcd2f4bffb46f7b949324a6466253234a46224d23198637cdf34929948c94fd3a49b44d10c84688692532,0x110ac210ffff0ffcc6340c841abbda7694ef6c4a77bded244ef7b4b13bfffffda53bda53bd7f5fd7f5fdef7bfa7694a77bfef7bded1bdef7bdef69def684ed3b,0x3fffb084618c6319893186631a73330c69998623cd333d8c67cc6918df618c5298df37cdf31a7331bff343ffffffad1a1087e1f810d08221084210340b0fc3f0,0xd333c9f31a48344c6314c637fff320c6420c687e06298c5318a5294c6294a5294c6ffcc6294bf314a52999ffb0d2314a5314a5294a461186ffcc6294c5294bf,0xdf311e6f99fff98d2318df318df37cc831bff31bff31b643186636f65323ff36c861a37b99906930db49866dee1ff9909318c630cc6420c8430c6419064210f,0x12f37d1f47d1a448c6918c6420c6fca5231be847cd234a5f97e4627c9f3210634a46ffffff909f91a52918c5948b291a5294a5294a5294a52318c637fe6f98df,0xc842106ce4dffffe6ffcdb4211b420c947d2841be84210822108421031b3284211933f33cbcc4ffffffffe8fa3f9fe7ecfb3fffffff213fafebfb4a76433d2c,0xdfdff64def5bdec9bfff7bfeb7bd9866318c63210661b7b320c8320cf34ccf27cd0818d0314c6318c531be63210646508421069e7f937d06420d931a6637cdf,0xdffffffd691ad18c337cdffbcdf33fff318c6f9bff318c636bfb31889318863198631be6f9bff318df36f6cdef7b46f699a484fee05823652959f4236631929,0x129f99894b3464a7e9d24cc2252c2308c27d8421becfb0cc4b0df37ccc9b0c9499894b3ffffd84230dff9bfffffffd7fffd7ffffffffffffff9b5a36d29d9929,0x12621084f909f210c6618df37cc842089490c949bffffc84210dff986661b7b79be6793e6324c6330c6f9bfb310c6330c637cdf32106318dfd18cc62589618cc,0x1fdef6426d9bdef6426f7bda7e9213e93112436d2c4b3e8d909b318cc4ed2436ffbfec9bded3bded29fff7bfeb7b211242252421989490c422524210c94fd24]) (hintWords 512 56 [0x1e8f47a21b0892c15f121e4f2243c9188c46108944c26371aeb8763b578ea3a1d0e8743a1d0eabc3a1d0e84c5d1d1a8743a1d0e8743a1d0e8746b1e8f6bb5d,0x2613096964aa3d1e8f4a5991f653ca4d1f64480cc6690028151c8f47015168daf9f0968a3e58cd56242210426a35205028140d850481409e48e3d1e8f47a3d,0x359acd66b3c91d48a4b528cf22c16285422c508140aa1501a8d568502811e7947a3ed29ab42793c9d3c9aece983ca3cf298028152c964b0cc664b26130964b,0x3c8905d7cbddeaf378bb890f27912118f224bb5d4d679359ac4974125cee4243c9acd7683c892e3703c9e4f22eb7db8f279b69e4f279b61e4f26b359acd76b,0xbf5d2e16d3c9e6d2473ce0f05813cdf4d6b55aad4d66bc01e56ab5359ad6ab5122d4984cbf9e4984c261309824261acd66b121acd62110890f224bf5f44879,0x4b130984c262591ebc5e2f0f23319af578bc198cd78bc19af108844221042b9352e4d4b9352e4d484422e9726ac11e4d66b121acd7813c890f3853ce13017f,0x121af0c2c162a0588f160b058a802a3ee3871661982793cb04f26a351a842c03cb05746a602fcf36b3c9a8d4bf02814984c26130984c26130984c26130984c,0x47a3cfe79479f31c7cb9db0f87c4c9f1327c4cd90f87c3e63719723e1f3107c3e5a933874ce2f1589162b1580502b10d66b121acd66b358b08e2c238931024,0x1629cd46abaa9d4e8f2211322a73ca3d1e2c6592d9479c823c58c925a5b1ab14b31d2c9647a3d8f8f3fa592cb1c712f184c2612c964c2612d62964b2c58e8f,0xbc2b0f8ac56310d4c4351a989775492cf8a93c9a84824126572824120b0482c1264858cc162a0586a350b2ec2c542a3266a166491e8f162a05965541e4f2a8,0x8abc9f0967c3ce58d42c])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_2 := [[BV,GM,HY,IG,KT,LD],[GM,IG,KT,LF,LT,MJ],[D,GM,IG,KT,LF,LT],[FN,GM,IG,KT,LD,LT,MJ],[GK,IG,KT,LD,LT,MJ],[GM,HZ,IG,KT,LD,LT,MJ],[O,FK,GM,IG,KT,LD,MJ],[O,DL,GM,IG,KT,LD,MJ],[O,FL,GM,HY,IG,KT,LD],[D,O,FL,GM,IG,KT,LD],[O,GM,IG,KT,LD,MK],[O,GM,IG,IY,KT,LD,MJ],[O,GM,IG,IY,KT,LD],[O,GJ,GM,HY,IG,KT,LD],[O,GM,IB,IG,KT,LD,MJ],[B,O,GM,HY,IG,KT,LD],[GM,HY,IG,IM,KT,LD,MJ],[GM,IG,IM,KT,LD,MJ],[O,AZ,GM,HY,IG,KT,LD,MJ],[O,AZ,GM,IG,KT,LD,MJ],[O,GM,HY,IG,KT,MD,MJ],[O,GM,IG,KT,MD,MJ],[D,O,GM,HY,IG,KT,LD],[D,O,GM,HY,KT,LD],[GM,HY,IG,IM,KT,LD],[O,FK,GM,HY,IG,KT,LD],[O,AZ,GM,HY,IG,KT,LD],[O,GM,HY,IG,KT,MD],[O,FN,GM,IG,KT,LD,MJ],[EP,GM,HN,IG,KT,LD,MJ],[EP,GM,HP,HY,KT,LD,MN],[EP,GM,HP,IC,KT,LD,MJ],[BO,EP,GM,HY,IG,KT,LD,MN],[EP,GM,HY,IG,KT,MD,MN],[BZ,EP,GM,HY,KT,LD],[EP,GM,HY,IG,KP,KT,LD],[EP,GM,IG,KT,ME,MJ],[EP,GM,HN,IC,KT,LD,MJ],[EP,GM,IC,KT,ME,MJ],[BR,EP,GM,IC,KT,MJ],[EP,GM,HY,JK,KT,LD],[EH,EP,GM,HY,KT,LD],[DU,EP,GM,IG,KT,LD,MJ],[EN,EP,GM,HY,IG,KT,LD],[DZ,EP,GM,HP,HY,KT,LD],[CT,EP,FL,GM,KT,LD,MJ],[EP,FL,GM,IG,KT,LV,MJ],[FE,GM,HA,IG,KT,LD,MJ],[CM,FE,GM,IG,KT,LD,MJ],[CT,EP,FE,GM,KT,LD,MJ],[EP,FE,GM,IG,KT,LV,MJ],[EP,FE,GM,HY,IG,KT,LD],[D,EP,FE,GM,IG,KT,LD],[AZ,EP,FL,IG,KT,LD,MJ],[DH,EP,FL,GM,IG,KT,LD,MJ],[EP,FL,GM,IG,KT,LW,MJ],[DH,EP,GM,IG,KT,LD,MJ],[Q,EP,FK,IG,KT,LD,MJ],[EP,FJ,GM,IG,KT,LD,MJ],[Q,DL,EP,IG,KT,LD,MJ],[DW,FL,IG,KT,LD,MJ],[EP,FL,GM,HP,HY,KT,LD],[S,EP,FL,GM,HY,KT,LD],[BO,EP,FL,GM,IG,KT,LD,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_2 : LevelN true n42_T 7 n42_d7_2 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 2983 (hintWords 32 102 [0x1ec7a10f294a52bde5fffff63dec37d8cf9be6f93fff90df27c9fffccc37d9f31be6f9bfff998c37fffffc84f9bff3199fdb37f37f7fdff7b26f64213ffdfffb,0x1e8d3dfa7bdff7b11ffa32f7e7ffffd8f7b10ffbd08ca1ef43d1f621ef43d0f294a57bcaf795e5795e52bd08794a5294af7e4a87a1effa18f795e593de57bdff,0x253ffe5242108fa25084a52fcff2fffff4411084210943f0fc3f0fc3f087d84d6b5a3421086a1a3411084210340b0d43f0ac1108410ffbd1f47fe8fb1efce5ff,0xc5318df378c337cd080c662987130cc94a5231b248421049491292669213e6824a43125294208348d2294ac37ffffca48956158425097e5f94a5f4210894212,0x6318c6318c6318c6318fff18c63193e318fe31986937c7f18c6618cdf1e86318c6318c6318cdf318c6318c637cde30cc337cc8318631986330cc6f98c6348c6,0xdff98df418c3198c3314c389866ca119fa11ffe7f9fe508267f9fe7fff93e8467f9fe7ffffffffff2847d08413fff93ffffffff93e318fff1fc7f1fc631fc7a,0xc618c6630c6618cc6210c6318df37cc61fcdf1fc66c8c643189f37ffff9bff30fff1908420c83330641986318fe3f8cc6318dff98c6318c6f9bc630c6630c66,0x3f3f992937fffc8fff1ffe630fff1e46318c79f8cc318c861986537c7e18c63ffc63fd4c818c6318c6637c6630cc6318c6a98c637cdf37c6630cc6318d5318d9,0x718988320e2318e2337fe634626fffff1c62319083318c637fe630c66318c337cc330cc620c6331a2631be631be6f98a330cc6ffcc6ffcd9cfff99a115aa11f,0x63198a61fcc337fe6ffcdff8c6437d08f98c529bfef7c75a8cc68422388ffff98c631b3f357ff898d1318dff98d1898d118e26898a32c62688e2331063218d1,0xa633063618c32988320cd9c98c529bffffc6420ca619466298a3294a628ca318c6328ca3318c634e6634cc330cc660cc6918df37cc331a7331bff31863318c6,0x3e331064199234e4dff8ff919323c8f2348c6348cc3c9883f8f3f18d9f18fe3f8c6420c7ff8d0318c631b06320c6330d26f8fe3f8fe318c63314c6298d9c98c5,0x6427cdf1fc6620c843108327c6418c64190c437c9f31be6f988c193e331086fffff1ffe31908337fe6367e6c98d331be6f98d9c9bffffcdff99084107f19a63,0x8320fffffffffffff18cdff98c949bffffc7ff8fff31bffffffff8fe331be331866318c637c863198631be6f9be3318df31863198c319986190c331884310c4,0x3e6313fff9908318a537fdef8d1f198d0813f11c4664a4c648d293308327c6421be6f99931992937ffff8c8419bff310cc1b0893106418d231a4643307ff9066,0x1a01900004c030400b18dad1a9ad1ffed6b5ad6e1ad037ed035366b5a36b46000c8d6b46d6907ff801f0001f000009180029400b000003b8e190001c41002c7f,0x2d0b429685a908dad329ad1b1a1007ed035246b5bf6b5a769c6000fa1185a568dade8d43c7dbf535a3b37ff003000000007c000001b0241600000f000004160,0x1ad1f6c310c200fc6018c631806018cf638c6418c0a18c6318c83ff7bf27c2ce8701b07fdefc4210822107e4193e3f8fe30b064187e3f8da90a5a1c342d10508,0x20b0340320000980710400b180ad694006b405294a529004003f3200a5014a0203e0035a0595655fd7f02d60035a02946528ca328c051fc60f946b28fff30d26,0x3e0035a0ffd29ffc804801f990118c480f800d681695fd7f5fc0b580096b5204fc7f48e2388c041fc60fc46b98fff003e00000007c0000011d801f4801600000,0x8327cdf52860484290018320c1f39c606b400d80040101f001ad02febf816b0036d6ec111c46020e23046235fc710362d04771dfe318c5715ee23dc76307dad,0xea3fc07380c4193e6fa94304c64183e738c2902420204019800800800080e0484014815d518290242010401c0086030c05014042007e9cc751c4009c0039c06,0x9800058160683bd5294a42884fabff52949518000082a0cc0a0294051cf353543003e01ffe000000300a0f83e0001c0e3be08015d5188604cc0501403f4e6,0x23173bff73bee038b0739c00396e701c0701df715df77dc0739c383a0e841cee71ce739c383a0e7380e715c057c0000009080001900018080201405000000260,0x3e30000318180190030000e581c074beefb80e73870741c5743ee839dc73b8e73870741ce2b80003960701d2939c52b9df701ce70e0e845d00007072dd00380e,0x1ce70bee0000e7384e03870739cb7380e738ae73a1f5e7e0033e00080002c03f8c606006800c000000000042000000001f58160010c003120008000000002c03,0x50541bf37cc6719ce77ddf71a0e739c7739d2739d0003ea003ff73bffffc0df8145519ce007e0773ee54203001cb7380e0380e338aefb94e039ce1c1d07420e,0x3e2ffc5f0fc3f0fc3fffffffffff17c5fad7ff87fff2409f8561587e01ffe10ffcc2318ce718df308c73ffe6c800a335a10fc406fdca6a9a00002103b9c77fff,0x2c032000318063008040000001c000004000060210000000c1000062c00000071004010800500000000000040001601fc001806300c60fffffffffffffff,0x1c2e3800fac00300094800200800]) (hintWords 512 56 [0x26130989626258984c45a592c8f2663f1e9645a592c473e1f0f87cbd1f2dc7c3e1f0f87ccae50f87cc763718993e264f899b364d328a3e1f0f99acce632e99,0x25129b84a25340944a2512894d02512c98d02eb41a0d0680ada03a6834120d015a3858d66b0140ad64f2793c9e4f6413c9e222592cd54f23d2c8f223400a4c,0x683404c2650a84562c16281b63a6da61bad068340562b6e8ac582c15b40562b15b6dba98160ac58dc6e371b8d068341a0dc68128944a25370948b2534094d0,0x1d36c562c238b08e241267c599d6d8b0562b162a0582b542a1b62ccf8ad999c56ab55aad622b188ac562b33d9d562b336c4ce31148a4158af36a31d0e9a0d0,0x158ac562c660ac56ccd00984ca715a9c74db160984c265668b42ac5667988ac622b04c26d0311b8b16e31db8dc6db6d8edccf1fdb8dc6e12c98b12eb6c947f,0x130984c26133944c6d368fc7e051f0f9c83f1fb900ad068341a0d06838da0d012090482c120b049a31668b422c162a1502cd1b6db62c540ac56a81d0e950d0,0x130e87405028140a05029a84c26130984c2674ba5d08a1e8f47a3d1e8f47ae5730f5cce71e8f47a3d1f8fdc8051eb95cce6238f47a26133904c26130984c26,0x18944a25128944a451190c8a251289459a90198cd200548242a08542a390af9473e51c8ea7be40a05029040af6259312af64a3d5e23d798f47af278bc5e27e,0x7e250a25229144a252291446431188c8a25128944a25128944a251289446451])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_3 := [[EP,FL,GM,IG,KT,MD,MJ],[FL,GM,HY,IG,JR,KT,LD],[AP,FL,GM,HY,IG,KT,LD],[AZ,EP,FL,HY,IG,KT,LD],[BO,EP,FL,GM,HY,IG,KT,LD],[EP,FL,GM,HY,IG,KT,MD],[BS,EP,FL,GM,HY,IG,KT],[DW,GM,HY,IG,KT,LD],[BA,EP,GM,HY,IG,KT,LD],[BA,EP,GM,IG,KT,LD],[EP,FZ,GM,IG,IU,LD,MJ],[AW,EP,GM,IG,KT,LD,MJ],[GM,IG,IY,JU,KT,LD],[AN,GM,IG,IY,KT,LD],[AZ,EP,GM,IG,IY,KT,LD],[EP,FZ,GM,IG,IY,KT,LD],[AW,EP,GM,IG,IY,KT,LD],[EP,FE,GM,GO,IG,KT,LD,MJ],[EP,GM,GO,HP,IG,LD,MJ],[EP,GM,GO,HY,IG,KT,LD],[CP,EP,GM,HP,HY,KT,LD],[EP,GM,HY,IB,IG,KT,LD],[AP,CP,GM,HY,IG,KT,LD],[AZ,CP,EP,HY,IG,KT,LD],[BO,CP,EP,GM,HY,IG,KT,LD],[CP,EP,GM,HY,IG,KT,MD],[EP,FZ,GM,IG,KT,LV,MJ],[DM,EP,FZ,GM,IG,KT,LD,MJ],[EP,FE,GM,KB,KT,LD,MJ],[EP,FE,FZ,GM,HY,IG,KT,LD],[D,EP,FE,FZ,GM,IG,KT,LD],[EP,FZ,GM,IG,JZ,KT,LD,MJ],[EP,FZ,GM,IG,JZ,KT,LD],[EP,GM,IG,JZ,KT,LD],[EP,FZ,GM,IG,JA,KT,LD,MJ],[EP,FZ,GM,IG,JA,KT,LD],[EP,FZ,GM,GR,IG,KT,LD,MJ],[CT,EP,FZ,GM,HY,IG,KT,LD],[D,CT,EP,FZ,GM,IG,KT,LD],[CT,EP,GM,HY,IG,KT,LD],[D,CT,EP,GM,IG,KT,LD],[CU,EP,FZ,GM,IG,KT,LD,MJ],[EP,FY,FZ,GM,HY,IG,KT,LD],[CU,EP,GM,IG,KT,LD,MJ],[EP,FI,FZ,GM,IG,KT,LD,MJ],[DC,EP,FZ,GM,HY,IG,KT,LD],[EP,FI,GM,IG,KT,LD,MJ],[FZ,GM,HY,IG,JR,KT,LD,MJ],[AP,FZ,GM,HY,IG,KT,LD,MJ],[EP,GM,HY,IG,KA,KT,LD,MJ],[EP,GM,IG,KA,KT,LD,MJ],[AU,EP,GM,HY,IG,KT,LD,MJ],[AU,EP,GM,IG,KT,LD,MJ],[AZ,EP,FZ,HY,IG,KT,LD,MJ],[AZ,EP,FZ,IG,KT,LD,MJ],[BO,EP,FZ,GM,HY,IG,LD,MJ],[BO,EP,FZ,GM,IG,LD,MJ],[EP,FZ,GM,HY,IG,KT,MD,MJ],[EP,FZ,GM,IG,KT,MD,MJ],[FZ,GM,HY,IG,JR,KT,LD],[AP,FZ,GM,HY,IG,KT,LD],[EP,FD,FZ,GM,HY,IG,KT,LD],[EP,FZ,GM,HY,IG,KA,KT,LD],[EP,GM,HY,IG,KA,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_3 : LevelN true n42_T 7 n42_d7_3 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 1902 (hintWords 32 102 [0x3e050000000000806c1800318c031806407fe0180001800022c6300007000c0e83e0500601800000000081a0003eb0000700000300a0f8140000201b06300c60,0x18b00007000c0483e050000000000806c1800018c0318000008001280010800000020000000003f8c0003160000e05800201c6307fe00000062c0001c0030120,0xf83a1013f4ff388e211c2712ce739fe4f93ffffffffac3f0ace4fb3e7f9cfff800000007003e05000000000080600006300c6007c0422c06f806407fe020000,0xe809ce739c843b3eb0856421cec21cf83e0e1380e039ce73908159d87f90e439d2731d47c04e7400e73800739c9f39d833ffbdf87abe85620ac38593e7674f8,0x1bf5394551800007807738e542035adcb7396e239ce2adce705ce77e0e81084205615856159c4711c47108e13896427c84f93e4fac215fce7f9c8721f07c08e1,0x2701983630cc5286420c010819f3b0e3511468106481a0a80cc0301405008c184010040101020810004000401e0781e078421080207002070014a0615ff880a,0x1ce119cc71dc077dc0705ce77e1f83a0e841cb39dc0739c077e0781dc771dc771dc071dce741d07298a318060280a0040100401001800300761cc751fe039c00,0x2c0f88e710be23a8e2ffffffffe3f8fe2003e00000007fe0003800141cfac000707f18feea7c41c57ea0281857fea5298a3000a50021038e772a101884e139ca,0xe001ce001c7f1800318000210000000c1000062c0002c001fc001806320180fe0005000000000003000016018060f8840fe01ffff02b9929300001044107c1f,0x3ea000420000000fe30001f000000000c380e0000e3380e0ffc000000c380e0000060241f028000000001c0360c0018ce018c00108060241f028000000800000,0x38e771dfe39cefc1ce739c0e3bff77dcefb80e6bbee2b96e03bee73bf0741d08381ff80800018701c000006c1800019cc0483e05000000000380601801f50800,0x3803f0000f00620c843139c180630002100b9c1ff9ce085fe739ce7f9c670dce03fc0003c0739ffff84e707fe3b80ff000771c017fe2c07ff00bff1603fff38e,0x2c0700c030080110020e01dc7084e139ca719cc71dc077dc0705ce77e0e83a10701df701dc7709c318060281c0040100820e6000400020705c3739c,0x8020083e0739c0e38208001cbff966fc0d7384e071c207d6b00fe31fc1f008010000b0040300c000000000042000000001f5ac0000fe3000031980900801,0xd6801ff821fffffff43e06b40087c0d0001f001a0fac080000e004010041f0000e071c3f8c600c01f739df737ed003827038e003e00041f5b9c3f8c6040000,0x3fff800077e1c07fff8080e771ce338ae3b80ee39ce83a0efffff801ad0739c03b9c1039c2f0dc07f9fff38e0701ce01dc77ff0e40606b41fffddffffffffbf5,0xc7380210295ffffff1fc7fa7ffff81ad003ff07ffffffe0ffc000295ffffffc2b9c50395e2bfffffe00001fff017f81ce71dc077e0e73bee77dce779ce742ff,0x3fffffe7528fff992931ce008400ffc0a57ffffffffffc7f1ffffffffffffffffffffffe7528fffffe6ef4c738fff18021003ff0295fffffff9d4a381ad018a5,0xc9498e050bffffc20083fffffffffc0a3e3fffffe3f8fffffcf8fa85f07fe0ffffffffffffffffffff]) (hintWords 512 56 [0x27a6131a51669059a415a6130057a8ac562b158ac562b158984c26130984c2613098562615898562b130ac56267fbfdfeff2090483657f3f9fcfd7ebf57841,0x45eb8bc74166b4726a8040f5dad5b409eaf12390483acd5ea859a97f3fb51aa164074e2cd38b359abd36a9eda9160b0562bd41a84c261869d04827b3d74c47,0xdb8160b178b45a0b16dd6db67153e11f73b8dbeda28acdaed04f14d987e2405896cb63b10fc3a1c05d86c1ed0c25931ed0b7ca61f3057b6be0b07838c20d05,0xe06fc5847738956cb62391c70381e8f5cfbe12ef48fbbdd11f6af909091f3b27c89049517c849f224df6f1f3b9da0a550b602aa37bbc14ee1f229543e551bb,0xe56c052291c9a88c468c460f9c9e446233157b3db8fc6e2f10727c1d0e84e391c8e4b85c561a958ac1389c726a5670f84271cc622914561a86030e09a84c26,0x1168b45e2f16ea45e2fcd14c160bd3e945a2c2613747a1c4dff3f9dcde673059cb])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_4 := [[AU,EP,FZ,GM,HY,IG,KT,LD],[AU,EP,GM,HY,IG,KT,LD],[CR,EP,FZ,GM,HY,IG,KT,LD],[EP,FK,FZ,GM,HY,IG,KT,LD],[EP,FZ,HY,IG,KD,KT,LD],[AZ,EP,FZ,GM,HY,IG,KT,LD],[AZ,EP,FZ,HY,IG,KT,LD],[BO,EP,FZ,GM,HY,IG,LD],[EP,FZ,GM,HY,IG,KT,MD],[EP,GM,GS,IG,KT,LD,MJ],[EP,FF,GM,IG,KT,LD,MJ],[EP,GM,IG,IV,KT,LD],[EP,GM,HY,IG,IW,KT,LD],[AP,CY,GM,HY,IG,KT,LD],[AZ,CY,EP,HY,IG,KT,LD],[CY,EP,GM,HY,IG,KT,MD],[EP,GM,IG,IJ,KT,LD],[EP,FK,HY,IG,KT,LD,LZ],[BX,EP,GM,HY,IG,KT,LD],[Q,EP,GJ,HY,IG,KT,LD],[Q,GM,HY,IG,JR,KT,LD,MJ],[Q,GM,HY,IG,JR,KT,LD],[Q,EP,FK,HY,IG,KT,LD],[EP,GJ,GM,HP,HY,KT,LD],[BK,EP,GJ,GM,HY,KT,LD],[EP,GJ,GM,HY,KT,LD,MF],[EP,GJ,GM,IG,KJ,LD,MJ],[S,EP,GJ,GM,HY,KT,LD],[EP,GM,HO,IG,KT,LD,MJ],[EP,GM,HP,HY,KT,LD,MO],[EP,GM,HP,IE,KT,LD,MJ],[AP,GM,HY,IG,KT,LD,MO],[BO,EP,GM,HY,IG,KT,LD,MO],[EP,GM,HY,IG,KT,MD,MO],[CC,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KQ,KT,LD],[EP,GM,HM,IG,KT,LD,MJ],[BM,EP,GM,IB,IG,KT,LD,MJ],[BM,EP,GM,IG,KT,LD,MJ],[EP,GM,HP,IB,KT,LD,MJ],[BK,EP,GM,IB,KT,LD,MJ],[EP,GM,HY,IG,KO,KT,LD],[B,EP,GM,HP,HY,KT,LD],[BN,EP,GM,IG,KT,LD,MJ],[B,EP,GM,IG,IO,KT,LD],[B,BK,EP,GM,HY,KT,LD],[B,GM,HY,IG,JR,KT,LD],[B,AP,GM,HY,IG,KT,LD],[B,BO,EP,GM,HY,IG,KT,LD],[B,EP,GM,HY,IG,KT,MD],[B,BS,EP,GM,HY,IG,KT],[FC,GM,HP,IG,KT,LD,MJ],[FC,GM,HY,IG,KT,LD],[EP,FH,GM,IG,KT,LD,MJ],[EP,FO,GM,HY,KT,LD],[EP,FH,GA,GM,IG,KT,LD,MJ],[CS,EP,GM,IG,KT,LD,MJ],[EP,GA,GM,HY,IG,KT,LD],[DA,EP,GM,HP,HY,KT,LD],[DR,EP,GM,HP,HY,KT,LD],[GM,HA,HP,IG,KT,LD,MJ],[EP,GM,HP,IG,KT,LV,MJ],[EP,FE,GM,HP,HY,KT,LD],[CN,EP,GM,HP,HY,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_4 : LevelN true n42_T 7 n42_d7_4 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 2372 (hintWords 32 102 [0x147ffc47528ff10bfffffe2f8ae73a9400001fffc5ffffe0fffffc5fff0601ffffff07fe2c7f02fffffffffffffffffffff992931ce00841ffa943ffc7ff9d40,0x3e052bffffffffffa3e8fffffffffffff0001ff814afffffffffffff1851cea01c4257fffffffffdee738000ffc1fffffffffe7528e210158c1fff39c47f9ce0,0x6000420f9ce36b5c203b8e338ae3b80e0b9cefc1d07420e6b79c03b80e1786e03fc0078eff00ee3bff87203ff3ffffffffffffffcea51fff3252639c010801f,0x1475884b3802039fff3fce73ace739ce701cfff9c7f3fd673fcff51146300c05014009002080410070002000100e2398ea3880738001380c4190862294303064,0x127f9c07083e039fe7380e719fa75884b39d67fffeb39fe700000f9d4739fe739d7fface759fe751ce739cc749fe701c2001ce039ffffacfff9ce3f9cc749fe0,0x3eb39ce7525462180c3014050029024200802002000100e9398ea3880738001380c419126ea9430306418001083a738d7ffafe759fe751ce739fffface7f9cc7,0x3ff318e7318df334862210b489673b12759ce73fceb39ce76312b39c0939c8639d47f802701ce039c4739cff38ce63184b39ce759ce7218e73fcf759ce7f9cc6,0xc637cc62189fff4894a524fa7a4ea53f998e737ffde908631cff52ba3ffc6008400efc0634e3f298c6801ad0021f07cc637fe6364c6318d735fe6318c6318c6,0x3f107e40866000421086e10846157c000001308000fac00201805014000000b80000000d00fe000c031806307cc637fe637cc6318df35fe6318c6ffcc6318e7,0x3e1287e1c0421084419cff39ffe12fc200043f0fc21084c6086e1084210982149821f8701084211042331be69843ff853f0843f104240b02a0a821084220ffe1,0x235a3ffdadfb4000380091800294001000003b8e1fc0500e208000031800300c0f830000000680c60006300c60083e0000090000000c010fc2108422ffc21,0x3ed51cff13527399473fc20381bffb4e739da7000e7f9ce3fcfed3a3e7b7c00c000007c00002620001e001a00707f1818d6914d6dadf6b5ad6b5a0681b3135ad,0x1fffedf0580841ce051c5fffc7f1fffffb44269ced39cffffda739d2731d47f802701ce001ce7f9c6939cca39fe101c0dffda73e4ed380073f4e71ce7f69cea,0x7c0000262001de0000d7387f182df003ff103ede5806294c00003f73b9c70e101d81f0000d13be0000000180505800001dc70fe01c0064a4c73cc42b0401,0x4d6b7ff6b7ed5b56d5b54d6b40d680001b56d31d2769d73b2ce0080e739ce03816739ce7383ff38fe79ace70884117fe217fe26a1a214c00b09ce18edf00300,0x1fffffff8a6d6d85ff92ccb594ab08410fec4f84420b4fce7fe7b1cc751ec73802700007b1c6b39cfff88073f0e0394e603bf6007ee7738e3c203b7dad6b5b3,0xed3b4ed004e039c003b4ed689a739da76b67f69ced39cf39fda744ce769da769da009c073800769db34367f6a1a739fe83b4e739da769da769da76802701ce0,0x60c8307ce71ffe007c00003e000000303e0080000438019003803ed69ce79b4e76e4f9c9f393b4ed004e039c003b4ed3b4ed6cfedc9cff69ce79ce6d39ced,0x604842907fe007c00003eb0000e300a0080007038e1fc6300e00575460f41d08041007e02181f301405010801fa731d4710027000e70188327cdf52860f843f,0x18050578007c00001c0e386080140e042afa8df303e60280a01fe211cc751c40f9c4700520484020803f001001000101c06f8fff37d4a183e3f8c1ff9c47,0x6018c806014050000003e0000000341f1801f1800a37c425042a5294a12be239d4a5254600001507e05014a028e717ffffa95f17d4a1f3e00700007f83f8f80,0x1c36007007fe007c00003e000000883e0f8000190038000e5bbff0000007480000640000300163200806300000009001605806057c000001308000fac001fc00,0x6320180fe0000000002c0300c18f8000003020001f580000017f2001f6000210000000005807f0006018c1f00fe01818c003e00000c000000300507c00001cb,0x31f0000006040003eb0000b0007f00060]) (hintWords 512 56 [0x180c3a6297b0b22e2cef7762e29160b0602b15f18d5d2167739429148e4d5dbed75459d9d8c5c726a542a0522954761f2f9542a3afd6e2f022fcd1309babcd,0x73b9decf6f177bb1d4f3f988c46e4f0ea9401209049e57cbe44824f0f77b7cf12093c9e3e470aa73f093e550a8148a551e2f08a7b5ce542a3c1dfe3f05ecf6,0x1329c888820904591c23118d2461287fd02c160ac531c29bf9fd1c8c0ad323a158ac5629f40b0522c16098566a350adc6057b46a3430231184a25160b3ca25,0x91a83d29e4f20a45693198c7fe95039ed065328990aa050110747e502810a8553a154e85442210a44222b0dcc4563104c26620f5888542a810a9f4fa1550a8,0x51a8c4c0502a8542a602a8754a150fb80baa02a8459edf67ac582c13098562bf51a8582c15fac4ded20904d3ecf5fa9fcfe158ac562b53015eaa680c0456f5,0xf8b03ff3160b0586a0f87cd42b7abd7e6f57afc83e26130ac56261f8ffe4051ea93e2e6f80afdf25527c548a4f87bc562b1d0e948a450a840a0553291482b,0x2030180e9e0294127d52867fa7d5e23f1ffd00a3d790f87c7e80c07e667f90b059f3160b0562b3509a150a85014582c])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_5 := [[BK,EP,GM,HP,HY,LD,MJ],[BK,EP,GM,HP,HY,LD],[GM,HP,IG,JN,KT,LD,MJ],[BO,EP,GM,HP,IG,LD,MJ],[EP,GM,HP,IG,KT,MA,MJ],[BD,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,MA,MJ],[D,EP,GM,HK,IG,KT,LD],[EP,GM,HP,IG,KN,LD,MJ],[C,EP,GM,HP,HY,KT,LD],[EP,FG,GM,IG,KT,LD,MJ],[GM,HP,IG,JR,KT,LD,MJ],[EP,GM,HP,IG,KT,MD,MJ],[D,EP,GM,HP,HY,KT,LD],[GM,HP,HY,IG,JR,KT,LD],[AP,GM,HP,HY,IG,KT,LD],[BO,EP,GM,HP,HY,IG,LD],[EP,GM,HP,HY,IG,KT,MD],[GM,HP,HY,JR,KT,LD,MJ],[AP,GM,HP,HY,KT,LD,MJ],[BO,EP,GM,HP,HY,LD,MJ],[EP,GM,HP,HY,KT,MD,MJ],[EP,GM,HP,HY,JR,KT,LD],[GM,HP,HY,JR,KT,LD],[AP,GM,HP,HY,KT,LD],[DS,EP,GM,HP,HY,KT,LD],[EP,FK,GM,HP,HY,KT,LD],[EP,GM,HP,HY,KD,KT,LD],[AZ,EP,GM,HP,HY,KT,LD],[CO,EP,GM,HP,HY,KT,LD],[BO,EP,GM,HP,HY,LD],[EP,GM,HP,HY,KT,MD],[D,EP,GM,HP,IG,KN,LD],[EP,GM,IG,IO,KT,LD,ML],[BK,EP,GM,HY,KT,LD,ML],[AV,EP,GM,IG,KT,LD,MJ],[D,EP,GM,IG,IO,KT,LD],[AV,EP,GM,IG,IO,KT,LD],[D,BK,EP,GM,HY,KT,LD],[EP,GM,HY,IG,KT,KZ,LD],[BK,GM,HY,JR,KT,LD,MJ],[AP,BK,GM,HY,KT,LD,MJ],[AZ,BK,EP,GM,HY,KT,LD,MJ],[BK,EP,GM,HY,KT,MD,MJ],[BK,EP,GM,HY,KT,KZ,LD],[EP,GM,HY,KT,KZ,LD],[BK,GM,HY,JR,KT,LD],[AP,BK,GM,HY,KT,LD],[BK,EP,FK,GM,HY,KT,LD],[AZ,BK,EP,GM,HY,KT,LD],[BK,EP,GM,HY,KT,MD],[D,BP,EP,GM,IG,KT,LD],[S,EP,GM,HY,KT,MF],[EP,GM,HY,IG,KJ,LD,MJ],[BT,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KJ,LD],[GM,HY,JR,KT,LD,MF,MJ],[AZ,EP,GM,HY,KT,LD,MF,MJ],[EP,GM,HY,KJ,LD,MJ],[EP,GM,HY,KT,MF,MQ],[GM,HY,JR,KT,LD,MF],[AP,GM,HY,KT,LD,MF],[EP,FK,GM,HY,KT,LD,MF],[AZ,EP,GM,HY,KT,LD,MF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_5 : LevelN true n42_T 7 n42_d7_5 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 3280 (hintWords 32 102 [0x840308020080000005896202d6002d602106420c0c1906000c6010d6320822107e20e0421056118441035a000000000000000d6800d6806400001083e100401,0x38e73a0e8398c003e00000a0000001805004000016700d8018c0007c0000000001601fc0dffc00028002815ff8c8007c00003e000000303e00806080000040e0,0xc00d001800100000035a0035a05154603000600200802008007380e5398ea3fc013800d680c5194a62a9430042029ce359c0e3b80efc00ee38ee3b8eefb80e,0x20e841d6f800007c1904c1600008000005ac03f800018c040301fb0000001605806018001f8400f80000040000000014200007f0073f0019f002c00000b5807f,0xc6001f001800014000000300a00800002ce01b003183ff68064003e00001f00c000000607c0100c100000081c0d381ce3b8e0771c771dc777dc071dce77e0e,0x300c0000003000060740100c0300000000005ac0059c16f800007c0603001000004000002ce01fc0000c6020180fd8005000000000060004000b02c0300c0d,0x16b02c03f80630000420040c014006000101442300c0318002800000000180900400000000016b0016700d8018c001806300c6420c84010042000a,0x6b40af81ad00fe00000007c0300100000000742018000400006b40c6300c0318002804000000180900400000000016b0016700d8018c00000630601800000,0x1ad001ad00fe000c006b4000000000000001ad001ad00fe0001ad02be0500006b4006b40af80000000a002600000002420003c0001ad001ad00fe018c03181ad,0xb583ff20c832294318c6318c6920fe31807f180631916320c83229430001f18c0307c631fc0320d63035a0035a057c00f8000fa80098000000090800098000,0x3e05ac005ac0cf8fec1fd4a1ffe302463483ff1fd6322bea2109f1fc8322943f901ff83ea07d40ffc64e83bf01084f8c03f800807c005fd645a95f1916302d60,0x60f807f00c0af800000121000032006000c1f2001f2001f500185000004c000600002c0b07c60fa98afffff07d80fa81f503e90258063180983e002d8bfad4a,0x8b1ffeb62c8b52beb5ad6b5afe25ac0b02d6bf80005816007fe41ac6b5fd6af8000003e10001f580005fc8007d8007d400614000017000180000b00fe000c03,0x3e10001f5816000fe000c031fc8007d8007d40061400001f000180000b07c6007c6007feb5ad6bf896b5afe05ac0007feb5fd6b62c8b52beb5816b00003,0x16067c7f60fea50c1f1fc6002463483e358fff07fe0c0300c00180017f5fc0b5800b583ff1ffe307c7f18003183e358c8afa89fc61401630a0296afabea1abe0,0x200840a0040108428084e23842210423b04840fd01b0400080004040000fe107c0000000fa98afffffffd40fa81f4812c0318c04c1f0016c5fd6a57c0b5800b,0x10040b381ce77e02039dc738ee3b8eefb80ee39ce83a0e0dac10d941084210fc221043fb048408421c848168421104412050109ac10014108721206c168441,0x200042239c230a021b06c1506c108441106c1f842b380e707fe761cc751fe7380270000721c7f07c160340008000400005ac032006300401004010000000407,0x3ff08421404210f4001842130521001410902410428080210a801fd8042042c204210d83f0842711c2208441108242047f0902120581f902408421f908109824,0x2a0ffe10b0816302108433084214800108c210dc22104246042a504210842a0ffe1084330842148001087e40b18123183084840854a08484090810843ff9021,0x14ab07e2093e4f90814dac90d94ab07ecf9024109960d821b28242042c204360fc211082110824207f608581f9024090240fec11044120481091810a94108481,0x84210842114a21081f902a0a824613e4f93ea57fe4f903ff849d0f481f9084204840fc81f87e1b2429b055655828b2ac1f903f604420d9415582260881b0822,0x2a084220ffe10fc41607e409021f80010fc211854c513e40b18150541fb3e4fa95f0ffe122429207ec67d81f87e1233ec67fea57c842319f67fe14fd890a88a,0x24631846114a6058cf9024ffd8c4852c0fd8cfb03f0fc29204890ffe2f84420fffff8beb5fc4217fe46309f52be21043f213e1108210fc41084442042c6042a,0x123e8c091ac694a5204800901000581601a40918140080840fc3f00036400210842b0883f08c360d82a0d821088220d83f0854c530842282a0fd9f67d4af87ff,0x261104330844108521f8701c0424f84252843f0e0210844208821104420853d0909f213a10a425097e1f8529085294fc380600b0852b12c405ac09084691a460,0x3a90f429485892743d4f521fa401300380e33f0858908701c04211042208841ce7f927421485814903f08000090c10a839085210a001084273883f08c2448433,0x3398421f87e14fc21198d33742108626084290867f09129208294a424108381083811081624380e022984494884210842104411082210489227e42253d4f53d,0x33fcfff0fd29f8841ffc33f87e1c04419fc42f87e94fc5817c3f107a14a7bd4867f9a7f39a7fd4f5219a7fd0f53d4dffff843f088410a0210842109ba130400,0x3e1f85294f421e992937fffff7ffe87ff0852d0a4c66b4c9484294a48d4e43f0fc266b4c90853ffffe1ffc293352d324214a52948529ea4294a529093e9f9038,0xc9f87e60a4c1f87e14842932526fffff0ffe14a4214a5264a7e94a4c94a53d4a5294a529ef53def421ff7fd32526ff421ef7a64a7e9ea4dfeffbdf84860f4c1,0x420fffffffffffc41088c949bf8c7c420853ffa400087e1f8421098c10845f0848608526087e1c04211042331be6f843ff85214f43f0a5294a5210fd3f49929,0x5ac42f8be2fffe210be1]) (hintWords 1024 51 [0x210847e090257e0241f87e1f07e2b005090a6174b17dc250fc3f09c050f40538ca6174b17dc827dc2e12c4c2c4252a00509412090822083f0fc270143d7d87e,0x203808a719e011f824801ff09d181f1181f07c7f9fd4612c4607c460671f03a09c6719c6719c272b0ac2b1fc2b1fb09c674612b7e9f909cac09c3e0f83a39067,0x257f9fc55c2409209090240902409024091fd7ed5609024822071f92d4050109206815f319e044b52d118292a0a80ac294050145d2d45d014042b1f84629c24,0x2118407f1fe0f8385d0e85d7d9f1105f03f83a014057bcfd7d85d0985d1743a2a0a80a44b130a80145d0e85d0b9f70960d094244bc24824254b8258302582e0a,0xa88521211a100ac2b0a4290e83a214a729c440e8468547c3f8fe3f918850fe4620f3f8fe0e83a0e83a0e8fe0e83a84cfd3f4fd09cfd3f6123f427838fd3f4b1,0x1e91f87e86a191f9741fa1811a190b171860ac098fd5c21712d6f124261f8822996d0f43f85c4c12c490e8411044109616106131044109611104412a2160a4a8,0x268807c87c7c1f12c3f92c3f846118fe87a1d2b0265e02609a1c2b12b3f52b3f4ac0982686cfd090e6104e610446118411f87e298a60907e1f8241f87e298a6,0x2242a2230b0462a02b0ac2c0b1760b04611a1b2a0a809826888a7884a75d44611445])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_6 := [[EP,GM,HY,KT,MD,MF],[BT,EP,GM,HY,KT,LD,MF],[BT,EP,GM,HY,KT,LD],[EP,GM,HY,KJ,LD,MF],[EP,GM,HY,KJ,LD],[D,EP,GM,IG,KJ,LD],[BY,EP,GM,KJ,LD,MJ],[EP,GM,IG,KJ,LD,MC],[I,EP,GM,IG,KJ,LD],[EP,FX,GM,IG,KJ,LD,MJ],[EP,GM,IG,KH,KJ,LD,MJ],[GM,IG,KT,LD,MC,MH],[K,GM,IG,KT,LD,MC],[EP,GM,IG,KT,MC,MD],[EP,GM,IG,KK,LD,MJ],[S,GM,HY,JR,KT,LD,MJ],[S,GM,HY,JR,KT,LD],[S,AP,GM,HY,KT,LD],[S,EP,FK,GM,HY,KT,LD],[S,AZ,EP,GM,HY,KT,LD],[S,EP,GM,HY,KT,MD],[BO,EP,GM,IG,JR,KT,LD,MJ],[AZ,GM,IG,JR,KT,LD,MJ],[BO,GM,IG,JR,KT,LD,MJ],[GM,IG,JR,KT,MD,MJ],[BS,GM,IG,JR,KT,MJ],[GM,HY,IC,JR,KT,LD,MJ],[D,GM,HY,IG,JR,KT,LD],[D,GM,HY,JR,KT,LD],[T,GM,HY,IG,KT,LD,MJ],[G,GM,HY,IG,JR,KT,LD],[GM,HY,IG,JR,KT,LD,MQ],[D,GM,IG,JR,KT,LD],[T,GM,IG,KT,LD,MJ],[GM,HY,IG,KT,LD,LG,MJ],[AP,AZ,GM,IG,KT,LD,MJ],[AP,BO,GM,IG,KT,LD,MJ],[AP,GM,IG,KT,MD,MJ],[AP,BS,GM,IG,KT,MJ],[D,AP,GM,HY,IG,KT,LD],[D,AP,GM,HY,KT,LD],[G,AP,GM,HY,IG,KT,LD],[AZ,BO,EP,GM,IG,KT,LD,MJ],[AZ,EP,GM,IG,KT,LD,MD,MJ],[AZ,EP,GM,IG,KT,MD,MJ],[AZ,BS,EP,GM,IG,KT,MJ],[EP,GM,IG,IT,KT,LD,MJ],[BO,EP,GM,IG,KT,MD,MJ],[D,BO,EP,GM,HY,IG,KT,LD],[D,BO,EP,GM,HY,KT,LD],[AM,BO,EP,GM,IG,KT,LD,MJ],[AU,BO,EP,GM,IG,KT,LD,MJ],[EP,FR,GM,IG,KT,LD,MJ],[D,BO,EP,GM,IG,KT,LD],[GM,HY,IG,KT,MD,MI,MJ],[J,GM,HY,IG,KT,MD,MJ],[D,EP,GM,HY,IG,KT,MD],[D,EP,GM,HY,KT,MD],[G,EP,GM,HY,IG,KT,MD],[GM,IG,KT,MD,MI,MJ],[J,GM,IG,KT,MD,MJ],[D,EP,GM,IG,KT,MD],[EP,GM,IG,KI,KT,MD,MJ],[D,BS,EP,GM,HY,IG,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_6 : LevelN true n42_T 7 n42_d7_6 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 3381 (hintWords 32 102 [0x1290a429e85210a521090c10e439088220a4294a5294a421fa7e932526fa7e1490df0fc29085264a4dffffe1ffc29484294a4c94fd29499294a4294f5214a529,0x301325261605f0fc41c9b29fe7e93753d487e9ff43d4f5214e5290e4df0e439ca52108839487a14a7e14fc38087e1c65210a5210e03808821104420a4214a53f,0x13d4f7e9ff53d4f5294a5384a5294a7e12242948701c044948521125294a4421082210529485214a5294a7e94a5294a5214a7a90a52949929364c90fd3f307e1,0x3ffffe1f844110442ffc421084208444f93ff213ffffffff843ffffff0fc3f0fc3ff8a61088220fc3f22524f913f493f8c7c494905817c5f17fe9fa7fffa53d,0xa52884210821104a5f9425294bf294a5294a528425294a50ffe10ffe1fffff08841fffff108420ffe127c9ff909fffffffffffffe620fc3f08822088220fc3f,0x2508822294a51084210422294a5f94a5294a529421294a5284a1287e1ffc5308441104220882509424294a10ce61294a5104410fe6209425094a11044110825,0xea3fc01380210cc2127c2129421f8421f842108421f88339fe7309425f87e110bff17fe2c0841ffc24ffca52ffe21082110b1fffffffffe5f97fff94a529425,0x2008007380e5398ea3fc01383e5198a3294c5528600840529ca7194a328cc52980437cc057d430294051546f8401f80080008008020080203fce301ce0394e6,0xc5528600840539c65219455180a500200800c0018008020394e601ce03a8ff004e031465298051fc602a9430042029ce304cc53000a501455180c0018008020,0x8002c0b001ad001ad001ad018c00180000c006b400e8000000202006000220000c60014a028aa3004000801004010040039c0729cc751c4009c0018c0628ca5,0x129324691f5234a46958d294fd204a400483e002c0b024601a4064a4c648d2937c7f190c0e981f07c0948cc95997f5fc7f58c0b583bd493a0ef41d1807d003a0,0x16000feb1897f5ad7f5ac0b0000630000590c0024c007c180000b018c000c604807d00c0107c00001200100000c064a4df3012607c1f0192b32febf816b01923,0x6a840664a4c921be0f80c95997f5fc0b580c91a52648d230247d1812358d2648129483e90252048120ffd2002c0b024601a40b5afe05ac1ffad664accbc2feb,0x13800a503eaffd43fa800ffd5f2014dfa80afa8c002a101803f040e781ff087e0b3c20084007842000101081e003c0f03c3f084210040e00014a1dbff1aa10,0xf138c01382206c5a08a94688cd189a200c4208c4f13981f6b7e0035a057d4607dadf80c5197e6fa94307c00f802008020083e1007e001ce03fce63a8ff3fce3,0x20080e0035a0035a0035a01a00800000003fd01001000118801ff801f07c1318000035a058c105800d680116b6208a9430100020020082210062001ce03a8ff,0x7f303e60280a022633cce63a8ff3a0e301ce00f41d083e10050040401400880040700d01004010040100404f801ff801f07c0c180013800b580200802008020,0x1adffd0d6b54d534005354d005a1401ad6a8e7698c631a7331a661986631066344c6314c637cdf30cc69ccc6ffcc618cc618c662987130cca9a8c698d083214a,0x200802008101005005fd7f5fd7f1fd630042008020080204040140088004010000a6b4c66b4c6307ad034200b7a6091a96b5b1335ad4b5ad3b4e69a1b35350d,0xc5298d2318c5318df378df31a7331bf5318c631908318a531883190c6194c419066420c6294dffffe32106618cc5294a328c6318ca328ffffffe41a3e3f8fe3,0xaa300000840a39feafffff57fe85286b380e701fe00300739ce0394e63a8ff004e0000fffffe741ce336d26318c6198d39998634ccc3137b79a667b3e634a46,0x20948f238cd21ca46015ad2800d681455180c00180080200802001ce0394e63a8ff004e0281a5680c5194a62a94300420294e538c0a503ea0015f6014d6a80a,0x3e007c1f000270016b00d800840800c630802008020080e008020035a007c00f802008007380ea3fc01382406c9a09294690032082523c8e6901b26824a50c01,0x5a1981ad6a8e76a9aa6a98a37cc09980a0280761cc751fe039c0698e6c34d4a1a1039ccf338c2902420f84019818c00407024200a401004010041ff800c,0x789c6761cdf39feb380e701cc7f801ffb00739ce0394e63a8ff004e0000ff38cff3bbf0ffcc7771c729cdf3b8ea39f8e3b9b3535ad6a9ad9cfed6a2735354d,0x1405280a37d4002bfffb00a6b5405154600001081473fd5f50c1c380c729dce59f80081cee3beeffe0381d6701ce03fc003fd7ff9fff200e739c0751fe009c00,0x1ca77dc0705ce77e0e83a1077dca558fc22a0af8edf1a94a0280afffea5298a3000a528e7fa90a1dbff5042a55bff128200a140003ff003ff00420f84210041f,0x6634e666318634ccc3118c79a667b3e637d86898df37cdf31a7331bff3280a05bffffffff800802821503eb5fc7ff8c2a5054a0a8025041f53bea701cd719c5,0x320f83e0004e002d601b0010800c00fe018020080200802038020080c6318d3998d330cc33198331a4637cdf30cc69ccc6ffcc618cc618c7f30c6333126318c6,0x1ad5354d00001686606b5aa39daa6a9aa628d9c9940500ec398ea3fc07380d31cfe6fa94304c7f183e738c2902420f84019818c00407024200a4010040100419,0x6518c63194a329466294a5318a6314c5294dff98a5294a5314a5f98ccffd86294a529626294a62308c37fe6294a5314a6fffff6108c519b35372d6a9ad9ce6d,0x18bfafe00841f60d9f1fc7f1802107c6b1b020090010040c9802008020080c5318a634e66314a633063618c32998360cd3998c529bffffc6c60ca619466294a5,0x8400f806400c000840c0672b1e420080203802008020080c6319463280d6814a2998663020080a63fce631be6294a62987f314dfffd990802c0040102feb,0x40107c1f000270016b]) (hintWords 1024 51 [0x4c130a6298a60906e1302489e2a0922989222090245f82458620876285f626894b12c6235f16087e1c1fe172c6285ee2709226894244b8414b8411184610578,0xa62987e2d4b51f87e2d4b51f8b54c87e2d5802d47e4c8b54c8b54c8b54c8b50907e1f8b54c8a61304c2984c1304c1304c5fc4c1306e1306e1306e1306e1306e,0xac2b02611c3d11c3d0f4260f43d098ac208a60922c6143d0fe29868b62d8a6298823d447208f53d5833d4470e0380fc470f62b0fd82298a6090240f5811f87e,0x3d0f63007c3d0f43d6d43d1b4ac2b22f1b62e6d0050f4054522d0146d1b4240904611824090242a02c0b0a8098a80aca729c7c1f07c118461f07c098262b0ac,0xcc332333307c1f0b08ccc411cc411c491b86e12449124491246e1252545049014052b0ac8b4c407c1f45232126301ba2f496310f43d8b8052b03d0f43d0f43d,0x1be8ea396ec3d014a82a0a80b02c0b02c0b0a80b0e76f6388ddbb0f42c3319f619bc0e81f456368d44b13234176352287c11e346e5b71b46d1f06d1b46d6e1b7,0x1f1ae3d8ece68c23a1f23811d9d7e1888e4ac1ae3711cf92c4b112c4c1304b3e4f9124493e4f90148e0a43a0e8f92c4b13e47f8f03a0e8b18ee348bc5d0923b,0xb13a63511e3e0f4e61304c130e639c4c1306e1b86e11c4711c471ac6b8f86b1ac6b1ac4711c4711ce71ac6b])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_7 := [[D,BS,EP,GM,HY,KT],[CD,EP,GM,HY,IG,KT,LD],[CD,EP,GM,IG,KT,LD],[EP,GM,HY,IG,KN,KT,LD],[EP,GM,HY,KN,KT,LD],[EP,GM,HY,KT,LD,LF],[AD,EP,GM,HY,IG,KT,LD],[AI,EP,GM,HY,IG,KT,LD],[AI,EP,GM,HY,KT,LD],[EP,GE,GM,HY,IG,KT,LD],[EP,GM,HU,HY,KT,LD],[BO,EP,GM,HY,IG,JR,KT,LD],[EP,GM,HY,IG,JR,KT,MD],[EP,GM,HY,IG,JL,KT,LD],[AZ,GM,HY,IG,JR,KT,LD],[BO,GM,HY,IG,JR,KT,LD],[GM,HY,IG,JR,KT,LD,MD],[GM,HY,IG,JR,KT,MD],[BS,GM,HY,IG,JR,KT],[GM,HY,IC,JR,KT,LD],[GM,HY,IG,JL,JR,KT,LD],[T,GM,HY,IG,KT,LD],[GM,HY,IG,KT,LD,LG],[AP,GM,HY,IG,KD,KT,LD],[AP,AZ,GM,HY,IG,KT,LD],[AP,BO,GM,HY,IG,KT,LD],[AP,GM,HY,IG,KT,MD],[AP,BS,GM,HY,IG,KT],[EP,EU,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KT,LO],[GM,HB,HY,IG,KT,LD],[DH,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KT,LW],[BO,EP,GM,HY,IG,KD,KT,LD],[EP,GM,HY,IG,KD,KT,MD],[EP,GM,HY,IG,JV,KT,LD],[AU,AZ,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,IT,KT,LD],[L,AZ,EP,GM,HY,IG,KT,LD],[AZ,BO,EP,GM,HY,IG,KT,LD],[AZ,EP,GM,HY,IG,KT,LD,MD],[AZ,EP,GM,HY,IG,KT,MD],[AZ,BS,EP,GM,HY,IG,KT],[EY,GM,HY,IG,KT,LD],[EP,GM,GP,HY,IG,KT,LD],[EP,GM,GP,HY,IG,LD],[EP,GM,HY,IG,KT,LK],[GM,HY,IG,JN,KT,LD],[BD,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KT,MA],[AM,BO,EP,GM,HY,IG,KT,LD],[AU,BO,EP,GM,HY,IG,KT,LD],[AL,BO,EP,GM,HY,IG,KT,LD],[EP,FR,GM,HY,IG,KT,LD],[C,BO,EP,GM,HY,IG,KT,LD],[C,BO,EP,GM,HY,KT,LD],[BO,EP,GM,HY,IG,KT,MD],[EP,GH,GM,HY,IG,KT,LD],[GM,HY,IG,KT,MD,MI],[J,GM,HY,IG,KT,MD],[EP,GH,GM,HY,IG,KT,MD],[CZ,EP,GM,HY,IG,KT,MD],[A,EP,GM,HY,KT,MD],[EP,GM,HY,IG,KI,KT,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_7 : LevelN true n42_T 7 n42_d7_7 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 3285 (hintWords 32 102 [0xc00c8018020080200800002000000203802008140500ea3fc07383ea50c1f1fc60f9ce3ca9469e4d9c9f2736466cfcdf0803901320080e0d8401d803906420,0x3ff08fe140433086c4b642008020081625896258801081041910340d030042040d63080200802010000400200802008001080990018400300b000002d6019020,0x36504410d821cce79b29560dac10dee147e7f4650a55829b21210fe7f4051344cc1484000cc390a801fd802086c100421004210fc2108041080213d8e1b8437,0x1fe71a5294a421ca4c949b210a421c9829307e1b05210a4c949bf6b7c3ff85290852949929fa5293252948529ea4294a52ab2ad6485360a108fe43f987ea,0x4004000407024200a40100401004000001f0000009c03f8021000010040100400001000000101c010040bfd96739ceb39edfffd6739d2731d4768027000e7,0x1d39c6b4b1673ace939da731d47c8027000e700019ca5673fce71aaca37cc0f981f502ca01fe731d47b00e701be3ffcd652860f8fe307ce7185204841608028,0x61f806060c601f4e71a863ffffffabea1906afa86a4a8d9301860280a005204840c08039001001000749cc751fe039c0009c06c8f293754a18183f8c0048429,0xe039c00ffcc349be31f48348c200fc6018c631806018cff38c641a9430294418c6318c64198693754a18d241a461007e307c6318c67e9c661f4dd52860003e1,0x937cc7e9cc7e9cdffa87ffa81f503ff52940503eafa95f575460015f50c040a8280294a51cffffd7ffafeb39cfff9d673fce300007380fd398ea3fcff38c01,0x1d083e1007e0f8401f80843280a03183ffc07e9cc751fe7e9c6009c0039c0002baa32baa31986190df319861b0dd307a6074c1007a6074c1013e9e98c431806,0x3ebfafe327d7f1816b0016b07d4a190200fc04080240280a013e327c0751fe7f9c6009c0039c04528c41989f310012041f21884390e6575463306ce9baa50c3d,0x3e3ffc641a94330fa6f8d4a1f48318c830803f1806318c631806018c833fce3ff7bff9064f8fe3f8c9fe83fd274042009f0108327c1fe83e0f83e4f8d0802fab,0x8937cc6618df37ccc9b3694ecc949bffffd84230dff98c9498c91a52621064f8c86330c6f9be624c664a4dffffe321066ffcc4227e3f8c6918d233306419be3,0x3e009c073801fffd67ffce439c6749cc751febffd6101c0739ceb39fe000000380ffffce71fd67ffcec627694eccc4a7e6ded29ded864a7e9624cc2309f67f66,0xe701983624cc528604842907d83630ec38fff503ea0294a0281f52bea4a8c000181506605294a39fffffd5ffabfff914a1afff59ceb39fe0000e701d2731d47,0x140503ff01d47f8027000e707d4a37c01f840c61bff3fce6fa94306c21d80841ffe7f9c66f8ffb3292a305204840c0803f033e65014064c0749cc751fe009c00,0x1404200749cc751fe009c0039c0620c8937d4a181210a40060c8307ce71f7aa07d40528004295f52546000020a8330280a501473fc84fabff52bea50fe1007e0,0xe7fabea1abaa307a0e84040803f010c0f980a02808400c4193e6fa943010212000c190603f4e63a8ff004e001ce03fce3525460a40908081007e02180c30140,0x4301860280a032603a4e63a8ff004e001ce03306c49baa50c09085200307f183a738fff503ea0294007d5ffabea57ffffa95ffa92a3000010541b81405280a,0x3e10041ffffff07c02b9ce051c5fffc7f1fffff9d2731d47fafff5840707ce73ace731fe000000380ffff4e71fd673abebfa8e7f896a3a92a305204840c0803f,0x2701ce001fa71ac4bffce6fffff3a4e63a4e65fc4b51ce73a8ff39cdf318c749fe75ffeb3802039ce7380e059ce739ce0ffce3f9feb39ce7fa9464a4c73fc42,0x9f37d4a183e10fc0060c8307ce71fd6b39fe0000e707d673afe7ffcfff9d47f802701ce001fe719d8732fff5fce7face731fe0000e707fff59ce749cc751fe0,0x14a5014012949518000082a0fc0a02940f88ea3894a3a8e2fffea50fff52bea50fe2575460f41d08041007e02181f301405010801fa731d4710027000e701883,0x60fe3074e7187e01041f303e600ae057d4600821f800a500ff108e6004e007ce2380ea388df1ffe607c21f801f1fc60fa943ffce238d5f51be2128200fd40,0x24010c0f980a0280c18083021003f4e63a8ff3fce3004e001ce0525460a40908041007e02180c301405005301d2731d4710027000e701983624dd5286048429,0xe701983624dd528604842900183f8c1d39c6bffd6739ceb39fe00001fffd6739d2731d47f8027000e700007f9c6aea8c620c9f37d4a187a0e84040803f01020,0xca4a94a382e0504415000a503eafffff52bff50fea5896a3fffffffea51fe7f910a50ffff8d49518290242060401f8086030c05014064c0749cc751fe009c00,0x140503ea57fffffd4a525460000c0a8330294a51cff57543529405015fffd4a54d590014a52d5f52143b7feab6156ffc4ab0000b2be1c07ff5294afabff5294a,0x3ecfb08437cdf3326c6252c32526fffff6108c37fe6618c667cc6618e631cc639c0c318df528df018220980031809318c9498dde9986190df328dffa81f503ea,0xc64a4c648d293318367c6cf9be6f99931992937ffff8d8c19bff3318960d831a46348fff60d8c1b1836312c6252c619894fccc2252c210c94fd2449984613ec,0x637d663ace639ce7398c959cfd398ff3a8ff01cec09c0039c073b0673ffa73b0c6333e6330c7318e631cff528df0182c0980031809318c9498dde99861fcdd,0x20318c6300c0619863fce631be6625266187f374c9498c64a4c9c9be0f80c95997f5fc0b580c91a52648d230247d1812358d294fd204a41ffa40b02c0918069,0xa3194a524c63319ffb03f30186]) (hintWords 1024 51 [0x6d1b46d1b426098b107c2607c1f07cb12c4b12c41f07d58174b1290a42923f098b132046118c763cb18f63c1fc7f8da327dc5d1fc7f098e84d81f07d364d87f,0x6a098ac2281f2b0260981f84dfc396438c01f70c262b06e2b0ac2b0ac7ec6d9086d8bdc2099c09046a86e1233240331c17002609826098e41a8e5098e53943a,0x2b1f21e1f07c1f07c1f0991f0991f246264ac2b0ac310ac310ac904c4098260982609826099f91a826098260982609826915f909a4390a44084210986a1a826,0x23507c7c1f07c1f07c2647c2288a2288a2287c7f88a7241f1f07c7f634721c51b47c1b43a0e86d1b46d11a1471dc5332460accc332473f8fe7182b2642b0ac2b,0x2b91c6a92c411042c7784611869929dd0a6037701f29ca7808f929ca7728a729e499215a5282909a0107c260986a09a001a826099ff1a86a0983a0e8261f07c,0x2b098a82a24f0b02c0b02c0b0a8098468582c2a1e293a4d119d81182c3306a68d92784290b0292a0292a0a809a4c74c2c45c2c92e4a45c2945c2c0b0260982b,0x1f2a0290a4a82a2510a4260982609c1f09c268181f0b02c07c2c9402c07c2c0b02c0ac2b07c1f1a86a0ac2c0b2057cc2c0b02c1a82b0ac261aa0407c260982b,0x4629c461182696424824248ede59625795a55760f92c4b13e47f8f03a0e85d29ca73e4a729c2929ca79525356d4b09a4a0a429820293e51781e520e83a09425,0x20d096629865a98259398e611a5f090241065e9765c8304611a5b82c8a9607c1187c119e793846689a19697882995652572b0462b04679a4d])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7_8 := [[ER,GM,HY,IG,KT,LD],[EP,GG,GM,HY,IG,KT,LD],[EP,GM,HS,IG,KT,LD,MJ],[EP,GC,GM,IG,KT,LD,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7_8 : LevelN true n42_T 7 n42_d7_8 :=
  levelStep_fast (nl := 293) (nx := n42_x6) (hintZip n42_h 180 (hintWords 32 102 [0x1d2731d47f8027000e70000c625673fce71a92a30520484040803f010c06180a02808400e9398ea3fc0138007380c419126fa943024214800c19060f9ce3,0x21705cb0380e7202e719cb72ddf701dc739df83a0e841c000000018050581f039ce701dc70fe01c00b4b1673ace939fe0]) (hintWords 512 56 [0x16760550aa15026561a84c26])) n42_cfg n42_l6 n42_len6 rfl (by decide +kernel)
def n42_d7 : List (List Nat) := (((n42_d7_0 ++ n42_d7_1) ++ (n42_d7_2 ++ n42_d7_3)) ++ ((n42_d7_4 ++ n42_d7_5) ++ (n42_d7_6 ++ (n42_d7_7 ++ n42_d7_8))))
theorem n42_l7 : LevelN true n42_T 7 n42_d7 := (LevelN_append (LevelN_append (LevelN_append n42_l7_0 n42_l7_1) (LevelN_append n42_l7_2 n42_l7_3)) (LevelN_append (LevelN_append n42_l7_4 n42_l7_5) (LevelN_append n42_l7_6 (LevelN_append n42_l7_7 n42_l7_8))))
def n42_x7 := toC16 n42_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len7 : 516 = n42_d7.length := by decide +kernel
def n42_d8_0 := [[EP,FL,GM,IG,KT,LD,MJ],[EP,GM,HY,IG,KT,LD,MJ],[EP,GM,HY,IG,KT,LD],[D,EP,GM,IG,KT,LD],[BY,EP,GM,IG,KT,LD,MJ],[EP,FL,HJ,IG,KT,LD,MJ],[EP,FZ,HJ,IG,KT,LD,MJ],[EP,GM,GZ,IG,KT,LD,MJ],[BF,EP,GM,IG,KT,LD,MJ],[EP,GM,HE,IG,KT,LD,MJ],[EP,GM,HJ,HP,IG,KT,LD,MJ],[EP,GM,HJ,HY,IG,KT,LD],[EP,GM,IG,JF,KT,LD,MJ],[EP,EW,GM,IG,KT,LD,MJ],[EP,EZ,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LN,MJ],[EP,FB,GM,IG,KT,LD,MJ],[DO,EP,FL,IG,KT,LD,MJ],[DO,EP,FZ,IG,KT,LD,MJ],[DO,EP,GJ,IG,KT,LD,MJ],[DO,EP,GM,HP,IG,KT,LD,MJ],[DO,EP,GM,HY,IG,KT,LD,MJ],[DO,EP,GM,HY,IG,KT,LD],[D,DO,EP,GM,IG,KT,LD],[DO,EP,GM,IG,KM,KT,LD,MJ],[EP,GM,HY,IG,JS,KT,LD,MJ],[EP,GM,HY,IG,JS,KT,LD],[D,EP,GM,IG,JS,KT,LD],[EP,GM,IG,JM,KT,LD,MJ],[U,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,JQ,KT,LD,MJ],[EP,GM,IG,JQ,KT,LD],[E,EP,GM,IG,KT,LD],[EP,GM,IG,JS,KM,KT,LD,MJ],[EP,ET,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LP,MJ],[EP,EV,GM,IG,KT,LD,MJ],[DT,EP,GM,HP,IG,KT,LD,MJ],[DT,EP,GM,HY,IG,KT,LD,MJ],[DT,EP,GM,HY,IG,KT,LD],[D,DT,EP,GM,IG,KT,LD],[DT,EP,GM,IG,KM,KT,LD,MJ],[EP,GM,IG,JJ,KT,LD,MJ],[EJ,EP,GM,IG,KT,LD,MJ],[EP,ES,GM,IG,KT,LD,MJ],[DX,EP,GM,HY,IG,KT,LD,MJ],[DX,EP,GM,HY,IG,KT,LD],[D,DX,EP,GM,IG,KT,LD],[EP,GM,IG,KT,LT,MF,MJ],[EP,GM,HW,IG,KT,LD,MJ],[BU,EP,GM,IG,KT,LD,MJ],[EP,GM,HY,IG,KT,LD,LT,MJ],[EP,GM,HY,IG,KT,LD,LT],[D,EP,GM,IG,KT,LD,LT],[EP,GM,IG,KT,LD,LS,MJ],[FL,GM,IG,KT,LD,LT,MJ],[AY,GM,IG,KT,LD,LT,MJ],[GJ,GM,IG,KT,LD,LT,MJ],[B,GM,IG,KT,LD,LT,MJ],[GM,IG,KT,LT,MF,MJ],[GM,HW,IG,KT,LD,LT,MJ],[BU,GM,IG,KT,LD,LT,MJ],[GM,HY,IG,KT,LD,LT,MJ],[GM,HY,IG,KT,LD,LT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8_0 : LevelN true n42_T 8 n42_d8_0 :=
  levelStep_fast (nl := 516) (nx := n42_x7) (hintZip n42_h 6938 (hintWords 32 102 [0x463080100020080200802001cd72d8e12dcb72dd5009c2aac4043900bba422b8a293842f3bc2fbab50084e036008507480e0380c038008e80a0e8b8b08c0ae,0x210292f98a0f97e6903eaf03caf810800817388f701d8731d47f8027054173d4f70100c691ac01be3fa0c852860984330441ff947ffc465020e7181ad001ad,0x9f1605fc7c8cfb09fc63ffbdc4c1105817c421085f17c9f27c842308c27c42f909f67c8c2084c6008d63480c03edc37e053146102e8b8102006609841f0803f,0x56c8186f81e6880840047a82a7100ad8822d282ccb6444164561604c1645617c421091f27d194590c409044090cca328b22c8fdef7409084210463082f93e2,0x7020c901c0701c07018890816102c00d6800d681445190202002004801040208038000e701c4731d4710027001ad01883220c85286010424020e71ffe2049a5,0x21ef421e87a14f521e87e1f87a1ea7e102c20580fff18fff1fffff8c431887f1fc62188705c07027c50fc0501404b140621c07787e1f8085017e15a8c4284070,0x2ab1000d682241922388e23880711822028e23280511ac43fffffffffffffff15ffffdfffffc5fffe1f87e14fd21f87bfe87e0280afc872f0e4390ad79fe439f,0x418c42212ca1a544b104ab8862b2840d6800d6823ffc4401001fb881107c02008020200805c1289405fc8021781e17c118800d6817f5c56258aa05d5602804b,0x3f4f063f085080c7ff88822087f71042b0ac2b0ac2b5857f5c56258855586a112c2888624892318d6358ac310ae2b5d7f710501ba0411064b284ab9070bf07cb,0x3ff8c457423f78fff117fffbfd0847ef797cbf2fe518c7fff8842ffffc4729cff235e7ebfe705c1179efd7f4e7fdff7e9ea7fd1ffe3ffffdff47e5fc7e5fd3fc,0x9f17c47113fffad7f5ad7ffaceb59e4b2ac4bffc0d681645917e5fc0b582208616b8ae1f02c635fc63a8f90e7c7018c84855658ae0b5916358ff1fc7e8ffe3f,0x4b17d64f9ffd3fcff3a10b11c9f11c9f11f0211fe211fe212c47f884b11fe711fe73f4ff11c47f884759c4b11ce7f9c423fc9f27ffffffebfffff59fff27ce2,0x2a208821ffc410fc31088228c42142031ffe35ad6b5ad4a1a87f5ad6b5a8422ad435412218d6248c6358d6958c4a1886a5a8a310c435ac6b1affbdfffabef562,0x100a8251280bf90095f03d5a82310557505565001ad046a3244711c47100e230446b1c4051c4650063f085080c7ff8d437454280fff50c825f94328d43eaf838,0x231ffff5a8bf5ad7f5afbe5f7fdff7ebefffd1ffe3ffffdff7fdff47e5fc7e5f81ad001ad047ff89004003ff20220f80401000d6817f5c5755d4155aea020100,0xb1294a5a14a5294a5294a52fca529625294a5894a5294a52c4a5fc7f1fa3ffffff127d08ffe3ffc49fffea84563ffc6b5ffeb5ad6b5ffd0847eb597cbf2fe51,0xe3881051d111194052c4a52c4a5294a52966844fc5294a589625294a52110821225294a5894a529484212b542275914a529625294a5896b5ad7f5ad6b5254a5,0xc60014a02bea3010007c01004010040041cf501fe731d47a802704620918a029a4042bc0f2aa0402a0402a041ea041ca088103444603546889a2a50c0108227,0x3ff1906320fe3f8c4310fe370feefbbeef89c2fbab51c3e32407020c901920387c6480e041b84580a0570ddf77c8e27dd5755d5189c2ad5c5709df155ce10a00,0x3ffffffffffeeffddf77dd5ad7ff77fee87fd787a1ff7e1efc3f0ffff0f43fe77cb0fc0aefbbeeffddffbabff3bd5fbaaeab8aef3bffab9d4a407ff8c7ff8fff,0x7f77dd7bbbff75c6e1fdd040d101c3e34406880e1f1a20387c6ef9608815c81a1c8421df43a7f721c870dc8715c877fe87390887fffffffffffffffffffffff,0x2452c842ffc63ffc63a8eaeafc6ef908427d6b8ae058556558d63035a021084ffbc400840a82b123ab8ac40e18d6b1ffe31a103fffff1a063f8fe3f8fe3f8d15,0x77bfc63a8eaeafc6effd08223e82211f5a3eb442bf2c51029c671fc08237f76a080f990437d4a47c080fc28054088a1d5fa22070c673ffe427fe417fe2fa11f,0x3ffffc9ffffff27fe227c5f27c9f27c9f27fff27f1f27fe4ffc5ff8bff27fff27fff27d84f885feffbffa11f12108423bd27d028c885f97f2fffff423e3fa11f,0x1884211ffffff4210822108421084211ffa108fa108423ffef7ffef7bdf904417c84ff7fdffffffa108ff7bffffffffc9f17c82ffffffffe4f93ff27fffffc9f,0xdf5291502228756c8881c00840319cffffffffffe22089fffff7fffffb93e2f905f27d1ffa3e8ffd08fa3e44090847d08cfd1f27d1ffa11fb211f2211f1211f,0x3e1984210850809c2718615805811902308d00000201c1811c4300fd08ffff229648423e2f8be31fff51d5d5f8dc31a11f423f0afcb1440ab59c671810801913,0x42108620882218c21184420fc8327c7f1fc6220c43104441858320c3f1fc61ff42142022006e108821f8021184c1504614042108c211cc2108632087e50871f,0x7f1fc6840d03404481fc7f18461184611fd080890108c230a06140ffdefc4120c4120c41c0c41c0c3d1f42310461c0fe21049f0b3a1c0701f8be14203fef7e2,0x3f8a8f1faffe318843f8fe3ffc7ff8e3ffc7ff8fcbf8fcbff8fe3f8fe3fffff4048340723406c34070308c2308c234083ffffe2108421a028088630847f20d1f,0x22528fc528e4328e2328e2528e2528ca3294651d0a518e3f1fd1f1c7fffc638fa068ffc72f9465fc8718fc7818f0388fe310be2f8ca3f7c5fc0c6840e3ffc45f,0xa3fa223280080850089ce3194a31a103294a51906320e25194a310c431a103294a51605f188431947118ca528fe5294651947118c65194651c4651c465194a5,0x15f02bea34620918a029a4042bc0f2be010100403e0080200802028100403e01010741fe03fce63a8ffa810741fe0004e0883e840d111a006f8d113454a1c408,0x3ff8d91647ee817d17409088c511ffe31ffe28c23f1ffe22c0b02fa11ffc7ff88b02f8908f8842147f1fc63164591fa3f1447e28fc911459f044df3441802148,0x21f8021184c150471042c10c430f802108421084218560709c6108d10604710c020000201c7ff8c7ff88ac2c47ff88ac2b8842147f1fc631b45911449114591,0x18cfa11f8fff1fffff6108cffd0847d8c97cbf2fe518c7ecf889ef97dffd595fb19ff7fdf6799ff47ff8fffff7fdfffbecf47e5fc7e5ffc21ffff209428082c1,0x225294a5894842126844e25294a5894a5297ffffc84210a5294a5a14a5294a5294a52fca5294a5294a52c4a5894a5297f1fc7e8ffffffc48c4218c8fff1233ff,0x1be079ac0200202005020f5020ec0440d8b40660d113454a181010a01139c71015b1694052c4a52c4a5894a5294a59a113f14a529625294a52110821245294a5,0x30038820058c00000802018c0019e000002801e0018004400581601800d6800d6815f5180800180080200802001ce03fce63a8ff004e08c412694056c808,0x35a004160035a01a0030000c00e208016360004001800100030080601409800500220030008800b01c0107fe007c00003e000000900a0100000416019003,0x160f9064f8fe3f8c44188640018320c04f8d6c193e4013e4030840308407c840300403004031620096400843035a0035a0020000001d200008c800f9400f83e0,0x33f4009f40188402c840088031680096802103f83e0401002200b02c0818103020080200807fbdfffa0ef4041005f013e06741f060084017d5fd785fc0b5800b,0x20b00d001c0001800b180000181307c0a0300088016002200000b01c0107fffffc1f0080202febfaf0bf816b07c8347c7f1fc6240d034011f1ad83,0x3c50cbc50fbde0fbc208821ffc410fc31f07c1f7bd1085080c7ff8fbdef57de0f822f0821107de0fbde27bdef7bdef143e097def07c1f7bdef0000f80120140d,0x17e02d60035a0f7864f0fc3f0fc01f8602786bf0c80f0100f025e280bef03def03de2823e0117e0557e0147e078650063f087de0fbdef78374783e0fffe0f825,0x53781e5781e5140807808078083f8083f81e00fc301bc3478de528600841e39c7e0147e194006b4006b41ef7bc401000ffc80883e0f781ef000d6817f5c57e,0x3e58a20547fe0f91bfbb7e407cc821863f83e1f87e0f03d1443dff4410f9ce8528063001e52bc05794602000f80200802008007380ff398ea3f8013823e048c5,0x3ffffc9f27c9f27d84ffc9ff8bff17fe4fffe4fffe4fffe2f8be4f909feffbffa3ff22108423bd27d048c885f97f2fffff423e847eb0ac3ffffc8850d43ffe1e,0x108ffffffa3ff4110842108fffff47d1f47d1fff7ffff7bdefc84fffe427fbfeffffffd0847fbdffffff908427fffffc9f27ff827c9f27fffffffffffe4ffc9f,0xa5297e5297e5297e5297e5297e5297e5297fffffffffc9ff93fffffffffc84213e4fa3ffb23e8fa3fffffe8ffffffe7e8f93e8fb11f27d1f17d1fffd1f17d1f,0x243294a5294b3294a5294a52fca52cfff994a5297e5f94a52949a27fff99085914a5294a521744d135ffcca5294a52975fd7f5ad6be5297e5294a5f94a5294a5,0x2450148501004010120201204a52283e59164024bc0f4a40294006b40b2ae4bfafe05ac12011755c8006b40590e451c8721c812192430481228e9290ca02486b,0xa4904b22c8a59164514a419064591645ffe41906e890641948a129641c4bc1f4a412943f14a520d2b29482591641a4a522840d6800d682452c8802001ff9012,0x3f58560437d884911f6192631be419868621889912899131340ac2c510298a86218191421420322964208821ffc41094a50c82208828406452c8421084108832,0x12927d8927d8927d8927d89201376ec8d4fc1b4ed3b18fe847d4857d8422108423fb0803fd80899a484fa09297cb00160894812910a52b25ffffe847d08f9d07,0x3fb16c89127fb26c9b4a7e9227642109f27f644913fd93696277ffffe84205b22449fef694efffffc84213ffffc844913f211242249f6249f6249ff912927fe4,0x11fffffffffffffc8421108fa3ff223f947d1f67d1f67d1f27d1f27d1f67d1f67d1f47d1f47d1ffa3ff421082210842108fa3e8fa3e42271b22489fef6c4a49b,0x2001ce09010741e40394e63a8ff004e09024344860902451d2521940690e453494a18021048e71a09fb7d1f47ffffb3ff27c5f47d1f27c9ff93ff2108417d1f,0x29a24094d7f488235f84a05816128525ad161f2eb5287f5f87f5f8529a21205280a0314c02824629a4002940f010af2a405154602000f8240401009002008020,0x21f4108484a0581612848858149287c8487c848109aa1210fc3ec2309fa13ffffff087c9f63284d7ffafff508135a26b44d7f5fd4350812048434c83350d4350,0x250918b029a50ffff0ffff0ffc9027ff0422102408421084213ffffc908108c21084d109a213508135a26b44d1344d435084210d4350d435025344d121ff9088,0x250fa110fa110fa11022110a2210440c6318dfa4cc841bf087cdf9ce8637d08f9bf087e869fe66fffffa1910451104411081a709ce148521485214a1a502c0b0,0x3fa2975a297fafebfad6b504410842108ca10842110823f3cff3942108fa11082339ccf39fffff4510842210842198661487e1485208422502c0b0942482c0a8,0xb29125291252914a5fa11f910a594a452cbffffc842125224892948bf997f32ccb32fca5f97f39fffff94bffffff297ffd7e7afffffa535fd14bf26bfafea7a,0xb494a5f94a5f94a45297ff94a52a5252948b22c8b22ca522fd08fc8a5949852ca4421108ffc84948a5290b2914bf290b22108424a5244a5294a5494a452fcb2,0x29ff98b2910b22c8b2948bf423f229652614b291344423ff210a4294b294a452fcba2cb44d134847e452ca452cb5fd7f5ad6bff94a52fa25294a5294a5f2c8a5,0xdf633e621be8fa10447c8847c9f34c9f9fc86f93e4ffc8437e5ff94df2fd123525f314df2fcd237fff37fff32108f9be8fa3e6fa11f33186ffffff909fa1bff,0x9f213e4fb19f27c8427c9f27c9fffc84f93e4fffff27c9ff919f613fffffffffc84f918c27fffffc84ffffff90df4111f330c4330c437fe4f9be8fa3e6fa11f,0x3ff]) (hintWords 512 56 [0x190c46633190c46232190c46432190c684120904c5e2e0909048120909282120904c25400f8844821108867e1209048241f9f07c2412090844815108803e19,0x28140a05028140a05028147a3d1ed207b471e8f68c3d1ed147a381a8e06a051b0146e051c0146a361b5106a381c0d40a051b8d86c351a8140b43a10140a34,0x158985621158984c26158fc7f4c028140a051bd146f421e8f40a051b8147a05a58f47a05028dc0a05028f40a05a50140b45a48f40a05028140a05028140a05,0x28140a05028140a05028147a3daad507a3d1e8f47a3da987c7b52a88f47a3d0e8984c26a609aa14f1d8984d4ba451a9c1f135129a26130984c2615898562b,0xaed706431add68a050198c8641d1e87c7a4d100f47a05028d00a3d02d66b1571e8f40a051a0f47a050287c0a05028f40a05ab0140a05028140a05238140a05,0x1a8c2ca361b592c6351c0e06a30028146962b08dac0351c57ebc30ad164b2581a01468052c164b2581b0d86a57268d40a050b0586431198cc6431188c86431,0x1355ea951b58fc7f6ab48140b68b38140a341a568cc341a184c6613198cc3663098c88443098cc560ae180c06030184c215300e06a381a8146c051a0147005,0x108ac4c2b158985626130984d58158985626aa8ac5626a90ac56260f8ac4d6f15898562613098916eb48f6db6c02816ce6a15d9ac75c130844c21108843e26,0x249249249371b89249249249226130984d6a135cc4d7224122e226131a8564815d90d42b159a8566a15dc0d426130984c2615898422b130ac5626108ac5626,0x130984c211e8140a05028140b6eba59c6834b01c0686f1a124dc6e24924dc6e24924dc6e24928be4ab29289449249249249248bc924924924924924d649249,0x28140a051e8f40a05028149e0502814cc20028140a05028140a05028140a0502924dc6e24924dc6e24924924924924922113098422617dd44c26130984c26,0x1e8bc403d1e848263d1e8f47a1f1e8f42612108f47a4f0f884402110084423d1e87c7a1f108483e3d2787c42211011c403d028140a3d028140a1f028140a3d,0x388147a051e8f40a052793c7a3d388140a710f8140a051e8140a050293c0a05028140a05028140a05028144005028140a05028140a050287c3e3d1e8f47a3d,0x1e814e249371b89249371b89274249249249249249249370984c26bb09af026350984c26130984c26108f6ee051f8feec051e8f49e72399c88e201e8f40a05,0x136007426350e84c3a130e84c261d0e824121edfc240502848d46a130e84c3a1d0e842210f8e84c3a135f075791d5f8d41f1edf6f83d1e8f6f61fbd5e47a3d,0x909b0226090e8741213098243a1d048d46a351a84c3a130e8743a1d098743a130e87426108e84c3a130e84c211d0e84c3a130eafa3a1d09af43a1d0983e3a,0x9974ba1324974925d2e974ba492e924ba492e9245e5d2e924ba492e974925d249d0ba492e924ba49371b8925d2e97492492e924ba5d248e8742613098743a,0xc48900a05120b0d46a130984388c3e183e1dc2e102a8327854d66bc185cd66bc11acd679238f47a151e8f47a3d1e8f4ba6e2e924926e37124ba5d249b8dc49,0x24930924c24930964c2612c964c2612c9849249304988c2e08498a0f8910e87121a85886161a8586a161a84226130984226108984c261307d0c241261f0824,0x47e3f1c9146e37198b469dcee8d0f93c984b261305c4b25930984b25930984b25930984b2593098742592c984c25a2d188b3a130982f26130924c24930924c,0x3c85d2c96cba892c96512594477cb181384f4d23f2a4f27e51349c4e2691e8f3b9dd369a47a3d1f8c3ca3cf297c9e4b22973ba3c9e5048a3d228d4893d1b90,0xc61e57dabd56649e7927ea751a70aaf8efa627a0d77a5d26602ab827ae106b827e8f44150a9e42e173c85f43a00b9e4f217cfe7b3b9ccde6b33983c9e72847,0x166e459b8dbed84221430910c24430904824daed355a41267334244309049b3d96c441b0126bf5c24121dcee87120b32e2cca8b0d42c430b0482cc76b7582c,0x4221430904824d5e944824ce89336244309049bedeef37624dd0910e87120bb6bb4161a8588616090598f])) n42_cfg n42_l7 n42_len7 rfl (by decide +kernel)
def n42_d8_1 := [[GM,IG,KT,LD,LT,MJ,MP],[D,GM,IG,KT,LD,LT,MJ],[D,GM,IG,KT,LD,LT],[BY,GM,IG,KT,LD,LT,MJ],[GM,IG,KT,LD,LS,LT,MJ],[H,GM,IG,KT,LD,LT,MJ],[O,FL,GM,IG,KT,LD,MJ],[O,AY,GM,IG,KT,LD,MJ],[O,GJ,GM,IG,KT,LD,MJ],[B,O,GM,IG,KT,LD,MJ],[O,GM,HY,IG,KT,LD,MJ],[O,GM,HY,IG,KT,LD],[O,GM,IG,KT,LD,MJ,MP],[D,O,GM,IG,KT,LD,MJ],[D,O,GM,IG,KT,LD],[O,BY,GM,IG,KT,LD,MJ],[EP,GM,HP,IG,KT,LD,MJ,MN],[EP,GM,HY,IG,KT,LD,MN],[EP,GM,IC,IG,KT,LD,MJ],[EP,GM,IC,KT,LD,MJ],[BZ,EP,GM,IG,KT,LD,MJ],[BZ,EP,GM,KT,LD,MJ],[EP,GM,IG,KP,KT,LD,MJ],[Y,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,JK,KT,LD,MJ],[EH,EP,GM,IG,KT,LD,MJ],[EN,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LQ,MJ],[DZ,EP,GM,HP,IG,KT,LD,MJ],[DZ,EP,GM,HY,IG,KT,LD],[D,DZ,EP,GM,IG,KT,LD],[EP,FE,FL,GM,IG,KT,LD,MJ],[EP,FE,GM,IG,KT,LD,MJ],[DG,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LX,MJ],[P,EP,FL,GM,IG,KT,LD,MJ],[EP,FK,FL,GM,IG,KT,LD,MJ],[EP,FK,GM,IG,KT,LD,MJ],[DL,EP,GM,IG,KT,LD,MJ],[EP,FL,IG,KE,KT,LD,MJ],[EP,FL,FZ,GM,IG,KT,LD,MJ],[EP,FL,IG,KT,LD,LZ,MJ],[Q,EP,FL,IG,KT,LD,MJ],[EP,FL,GM,HP,IG,KT,LD,MJ],[S,EP,FL,GM,IG,KT,LD,MJ],[EP,FL,GM,HY,IG,KT,LD,MJ],[EP,FL,GM,HY,IG,KT,LD],[D,EP,FL,GM,IG,KT,LD],[EP,FL,GM,IG,KM,KT,LD,MJ],[X,EP,FL,GM,IG,KT,LD,MJ],[DW,GM,IG,KT,LD,MJ],[EP,GM,HY,IG,KE,KT,LD],[EP,GM,IG,JW,KT,LD,MJ],[EP,GM,IG,KC,KT,LD],[F,EP,GM,IG,KT,LD],[EP,GM,IG,IU,KT,LD,MJ],[EP,GM,IG,KT,LD,LH,MJ],[EP,GM,IG,KT,LD,MK],[EP,GM,IG,IY,KT,LD,MJ],[EP,GM,IG,IY,KT,LD],[AY,EP,FZ,GM,IG,KT,LD,MJ],[AY,EP,GM,HY,IG,KT,LD,MJ],[AY,EP,GM,HY,IG,KT,LD],[D,AY,EP,GM,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8_1 : LevelN true n42_T 8 n42_d8_1 :=
  levelStep_fast (nl := 516) (nx := n42_x7) (hintZip n42_h 6294 (hintWords 32 102 [0x105449054490842105449054490842108ca3e842108fa10842108423eccff394110842108221084235aceb59d7f44a2108423e84210842108d6759d7f5fd6b5a,0x108423f3cff394110847d1f42108467399e724fffff4210847d0842119ce73ffffff213e8422482a0a892292420a8f9508923e8423e8423e847d084510847d08,0x10847f443534437fe4fa11fcfd8cfe488413f927c9927c9ffa11fcb199ffffff909f42108fe51fca3e8fa3ffffd1f4210842108465084211942328fa108423e8,0x3e6420c6318c4210c841888410cc2108641108410c4d2104268c427c9ad189a26be432106d210431346d7f5fd6b5affc86910a62a246918a629a46f9086f9086,0xa5294d2948a6314c6948a5348c5348c6420d22965232248948c6994b23190847cd22965232248948d231665313e4f9908348a5948c892252318a537fffffc84,0x11229652994b29210847d129150594a4599644fffe842112414b2948a597fffffc84f94a594a52914a52ca5f94a5f94a5f94a4494a5ffca529529294a4534a48,0x7f18e951d58c65495a5695193e4ad7e3c8f23f8e5f28cbf90ffff0fdff8eb51909f18c63a7c841906318c64a8c951c4651c4651a0a529652296452ca522a108,0x295a5495257f5a12b5ad49fffc84cfff92109f910bf2925ff93dff109fad6b427c9525484212a4a92bfad6b5ac7e5ac485a8c8c18fff1918c20fe31fc7f1fc7f,0x2b534e73a9ab4ad074a8eb5348c5314d237ffe37bff37c643107f3673930c66a7e7f1fc6318c7fa8e951c4c51c4653108427ffff908427c84f909f27c9f27c95,0x339ae6b9afeb4ad2b4ca11542113afeb3aceb5ad6b5aa2592a0b9923fff23dfca3f9ca099ca299c96b144725418c631b3931a7331be31fcc61ccdf1fc7536739,0x3ff36723f9bf9fe7e633186fffff19083a9bffaffe62198320d86ffc841906398c731c4dff947ffc465310641e508cfd08fff3fce72847f39ce73fffff9ad6a8,0x3ff23184ffffff909ffffffffc8461184f909f213ecf91846118c310cc310df37f3fcfcc6630c437f3f1e48334c7321be4193e3210d497cc537cbf348dfff8de,0x103fe7f9c90791e47920fe3f8fe3f8ea3ca2a8f8c6840ff9fe7ffffc7ff8e2328e2328c6318d084107f18c631907f1918c213e4f909f27c9fffc8cfb09ffffff,0x11f1e739cfffff8c84190791e46c1a10820fe318c6320c83ce472c9465cc87fff87efe47fc8ff9a8eb9c8ca388e2328ff9c8ca3920a890c6840fc3ca3c8f8c68,0xa6cb199c909927c9fcb199ffffff909fffc84611842108461199ce73fcff3fffff9fe59926723ca328c8fe3ca328f8ff9fe7241e47fcfc791e4641fc7f1e519,0xc6ce4c6210d920f23218c4193e627c7ff8cd9f98c4f9bffffc7ff8fff21a46298a691be4f1bc421b391fff5357e4318633108420c831906320c83f8e2628e23,0x646b7ff28c832b49f1ffe36b46d68c6d68fffc35a06fda06b7ed6b7ff6e1ad8c011837ed035ad6c9a56d9bff8dad1b6158000068063235b09b4716c1a4198c6,0x832348d20f032348df8ffdeffe41348d137e4237fd6f7ad211b6fb48c693edff5bf6d9a8434432344db8ffdefef6b5da4235b7bb4841fc8327c7f1fc6d21064,0x807fe4052448941f293f20109e07adf04620035a05fd715d977b808b22ee0a808baaee0011ad202241922388e23883e420c9119011010a3f9223280911afe3,0x108ffff1ffff125adfba1178fff1bdad7b90978fd11fa23f8fe318da338fc9f892f19c7f3035a0035a08fff1202e820100ffc808c7e0ffe20212c0b5be0100a4,0x3ff88842109a208822685ad0c483244711c47168831091b11c47ff88250fd0208832694256c8386f83e688318844da86ad104ad8862d287f1fc6c845a3ffc49f,0x1168fff1121178fff1158578a2288fe3f8c6368b2228b3f747d028fff1c0ac210842246220b5a10b5a18fff1105020a03fb88310fdbf0c5a20d9a20e1a16b431,0x68fd872f9465fc8718fc7618fe388fe3b7fe310edf17fe31a1038fff1b7ff6a8edfafee319083f8fe3ffc7ff8e3ffc7ff8fcbf8fcbff8fe3bfc7ff8ff1fc6c8,0x2df1908388c6328ca528fe5294651946328e231c4a32947219471194652962528fc528e2328e2328e2528e2528ca3294651d0a518e3f1fd0847c71ffff18fbe5,0x10462002d605fd7158962a8041a84400042003064182241922388e23880a1884a0880310822358c71294a31a103294a51e46320ca328c83b0c6840ca5297f6,0x163203e82010029012094050c8040f81e0cc1188081a82a1980a18822128011f80084023ffc4a0fa040403f310241280a190041f03c1c00401001f9880100401,0xbf2fe518c7fff8882fce7ffd675fce65fc7f1f97e06b4006b411ffe2401000fcc800802008020035a05fd715fd7f00420011ad202241922388e238803108223,0xa5314c52fca5298a5294a5294a529551faa7f57e6affff154d08faa3ffc49fffd4842a3ffc7fffffe427ffefabf3f4ffe8fff1ffffeffbfeffa7f42bdf2aa5f,0xb02c0d014d2314d1314c6344c5298c841bc6294a5898c5298c442086898a529626898a529884210c841a26294a5898c529bffffc84210c52c4a629a85294a5,0x80c2880f9080103e2200806140207fe40101f388023900420fff003e00001f000000180500400002070006000c801c0000100407c1e0000004c008801300220,0x10110008020284012810802baa307a0e84040803f010c0f980a02808400fd398ea3fc0138007380c4193e6fa943010212001f28c83283e738c8620086203ea,0x1de73870741d0839df743ee83bffffc20080200817f5fd765dc01083e41a3e3f8fe300420f8d63cfd0027d009a100b210020100101009ad0012d004206100401,0x25ff95df2fff270842ffc18c380d8021f1fe0380e0300e00fba1f83a2effcb0ffe302b80072dce0380e0384e1384273842701ce701c07508e77d8e709df03b0e,0x3e210842f890240842908a228a42f88421085e154421545e1084514451114406b4006b418fe3e0f801f0080200802001cd72feefadcb72dc072ddf021c807dd4,0x42114a5294a5294a5294a52fca5294a5294a5294a5297fffff1fc7f1fc7c42108421084210842108421085f10842108421084210bfffffffffffffe31f10842,0x1c277dd87500e239d273a0e838a5414a5994b3294a5294b39ce7e294a52fcb4294a52884210852294a5288a5294a22884210842148a5294a2294a5288a210842,0x1cb7380e101ce101c6709c2729c0739c07508e77d8e77dd875c0efb9c873870741d0839df743ee8380072dce0380e03842714ae709c2701ce70e0e83a10701c0,0x2e007c0100401004020384771feeb9dc771dc071dc210292f98aef97e693beaf3bcafbaf705fee0360087c7f81a0a80c01803ee85e0e8bbff2c3ff8c0ae001ce,0x20008e7100ff108e63a8e2004e0035a037c7ff9bea50c01083e2388e3b8812694056c81f6f81e6880200808054023d408388056c411694006b4006b40afa8c0,0x1208411044110040008010040100402104000004010040103e212eb5001ad01083210641907f112a1104430042000c60035a0035a057d46008001002008020,0x3ebffd6bffd621384e709ce709c0735c4731cb77c0e7084e739c2709c2709c2139c2e39dc739c273bce709cefb9d483a0e841ce841c06b4006b4042108010422,0x1d2709d4131ce811c48396b5ad64fac4cfafff5896b113ff22c4b589625ac4b5897f589625896b5dd6212e425fe4b10962faeb55afff593eb12fff67d9ffffff,0x3e01c0031806307c9f27ffff919ffd0826304c60bff2098267c4e17dd2109c2fc9df1385f7328287e1f833ec87e1f87e1f87dd08398e63842fb1cc7318270982,0x40200800008e0004b03a4e01400100057006080084003e000002000000100c008000316000160c01c202dc0000020080210002f000005400f01c2003e072c03,0x2003e0018020080a000150010070800b81c1001ad00fe3003e01fc1000c6018c0007c001000000beb0000b00000148002940010040001601906300c6000000,0x2e0103e010964f8fe419064180431fc00f8fe30104312c64008621b0006b4006b400b800000042000142001f6001f06000001ad03160000e0f81c202dc2002e0,0x80602e0c005705d6012c17020020200300c0463082f80420084017c1f203ec07c1800ae05b042589625884012c42583eb12c0213002110021600217c0210040,0x1c2003e07000100fe01c003180630118c208020080202d8212c4b12c420096212c4260042c8042b0042f80420084b27c7f20c8320c0318082189634004340d80,0xe0000060141f028000040360c6018c000341f060000000e02dd9700a0008002b80304000003000100c034000000007d6072dc0000e00000604c1f02802002c0,0x3e2388ff113ebf843f59d9f210ff39fff8fe38422f1ffe22ba11fbc7ff88b02c5508a47ff8d715a52a2afc488a231a46918d6358d6358d635880800001f58000,0x85e4785a92a2ad79ca9084208e4108e4108f8108f81048b105620ac3858841210ec21f07c1fe2f9c5709c4711c471084711c411096739ce427c84f93e4ffc44,0x2b5ad58461398e609c67084c7118472f8970ac2f244ad782c6058c08822085c1730217b82e631ca729c67095e72bce579ee5794e705c112a4a9295a12a4e72b1,0x2a2452b445515455154551545728ca2c8b23f740be8a22a8421082318423184be317110441605817ee2fdeaca92b8ad2b4ad2a2a8894ad095254952549525455,0x1785af0b12c4b1096212eabf2c4bc2d6b5ad6c59178c2ff8aaf0bf2feb5ad6b5b08b27c9f2108c2322b2b2242ad6212c8b5b2ccb644416456162acae6b6ad2a2,0x1622aca5589625ad6b5c965595645aca5590abc2e845ad645aca5594a559565294a5294a5294ab295655acab2316bc616423184261685a17f5c8855959258842,0x116b32d917d08fdc44164561604845c4c1645615c42109084211f27d194590c409044090c2ad0b2ac8b594ab294ab9cd7e29565590a5294ab22d645896559572,0x3c0f2be0102e0103e00802008020a8100103e0102e711ee03b0e63a8f7a82e741ee0004e02018320d8037c7f2188a50e20ffca3ffe23280010808738f28466c8,0x1d07118c2118c27f18f888220b02c0bf717fe260882c0be2f8be210844f93e421184613ecf9184108841098c010cc3101805d5857c0a628c210246280a6903ea,0x22004c158561504e7b842000c2b0884e1384e709c2739c175dc4731cb77d6e7082e739d483a0e841dfbb9d7b39d4751dfc39dfe39dc739df73bce77dce139d0,0x4122c41c2c41c2c4110837b882212c8b1048b1042420438c0437084215842b084840858408701c04210ad6101ce00b96e090812102b8303520601f8022086e1,0x162085615856158ae10ac2b0ac2bf8ae121084091620ac415870b2102c20701c04570ac4b12c4b1084b1044b0ad612108421084211620848b0b0842044b5888b,0x210840ac2b0ac2b58962589621096208964210842108422c215896b16562091620e1620d96208841109645a028]) (hintWords 1024 51 [0x19e2302e22c7422c8c22c2e22d900b9c00b8cf091b56d08f22c8c0b896259b56d0962582e22c8f22c962588f22c8f6fc2e1dc2423c2e1dcce258962588f2588f,0xd0715c4340d0234d03408d340506dc96258d7360962588f3608f35c7770dc223db634cd4348d33484f3484f67cd11e4d109024344777042f0bc8c0b82e0b82e,0xa2370dc730db72c9a37cdb36cdf268db71060180de180dd36cdd25cd0340d0340d0340dd341ca724d0720d0340d025cd0340d0340d036cda71dc6340d0340d0,0x1d70902108421085d63802438024755d409024091d374824090e00902c7342c72c2c3802c091d17402c7102408415085cf738dc370dc371cd288dc370a2370dc,0xdc36cdc0b8dc3702136c2f338dc370d0340d0340db340d0340dc340db340d0370d009024090e009024091d9090e0380240bdd57502c3802c0902c7182c7602c,0x576c05014d0340d0344d0340d0374d0344d034021084d1768d0340d03842e22ce122c2e22dc70b82f0b8e2085d5750db22ce10b8dc371d5750dc22cdb22cdc,0x3d0842108420084200843d0f4210843d0f43d77412049e20f5db0f4210802178426099e0084267702677dde09826098260982605421098260843f0fddd77005,0x70080050140501405014050140501405014051c03d0f43d0f43d0f4ea081e03a83d0f43d0f5e00f43d0f43d048120543d0f43d0f421084217943d7903d78c3d,0x4f0140501405014050f43d79c3d3b04f04c3d0f43d04c157983d3ac470803d014050143d0140501405014057843d014050140576c3d0f405014050140501405,0x3f0fdea014ee3bcf03bc470803d014050143d015e90f43d014053b83d0f4ee014053b8ed13c05014050140501405014050140501405014050f405015e801405,0x1f27c48d2341f07c8d3d44e7c08d3d1ef2348d56942055ee081ed7b1eb1404f1246e1b8491b849124491244912449125ea07c6a09826084267a5e7798150846a,0x1f82381f7dc1f1381f7d81f07dc46315c0541f0801f7d5f47cc5013c8d2358b234f73e4f706419064f7234f8154f9154f723455234f83dc190655b07c19064f5,0xbc7e5f72f08d234bc2f0bc2f0bc2f0bc2f0bc2f0bc30cc32f0bc2f0bc234bc0c4bc2f0bc2f0bc2f0312f0312f0bc0c4bc0c5eb0641d7e8907e5c5634fa3e95d,0x3d8143d0f43d0f5fa2f08d2348d0641f235f271d907f1fb8120380a017c41f7198f102007fdfe7f5f307d8e1404f7f0bc7ec19234bc2f0fb30cc3234bc2f0bc,0x1207e0d8301f7299382e0a07e0907c1f049c96481507c2007c13049c86441f8201925c970481304c1281e060ac2b0ac2b8142b0842b0ac2b0ac2b0ac3d0f43d,0x20707d00836080581905a0e07c13])) n42_cfg n42_l7 n42_len7 rfl (by decide +kernel)
def n42_d8_2 := [[AY,EP,GM,IG,KM,KT,LD,MJ],[EP,GM,GO,IG,KT,LD,MJ],[CP,EP,GM,HP,IG,KT,LD,MJ],[CP,EP,GM,HY,IG,KT,LD],[EP,FE,FZ,GM,IG,KT,LD,MJ],[EP,FZ,GM,IG,KB,KT,LD,MJ],[EP,GM,IG,KB,KT,LD,MJ],[AT,EP,FZ,GM,IG,KT,LD,MJ],[CT,EP,FZ,GM,IG,KT,LD,MJ],[CT,EP,GM,IG,KT,LD,MJ],[EP,FY,FZ,GM,IG,KT,LD,MJ],[EP,FY,GM,IG,KT,LD,MJ],[DC,EP,FZ,GM,IG,KT,LD,MJ],[DC,EP,GM,IG,KT,LD,MJ],[EP,FZ,GM,HY,IG,KT,LD,MJ],[EP,FZ,GM,HY,IG,KT,LD],[D,EP,FZ,GM,IG,KT,LD],[BY,EP,FZ,GM,IG,KT,LD,MJ],[EP,GM,IG,IX,KT,LD,MJ],[EP,FU,GM,IG,KT,LD,MJ],[CY,EP,GM,HY,IG,KT,LD],[EP,GM,HX,IG,KT,LD,MJ],[BW,EP,GM,IG,KT,LD,MJ],[EP,GM,HY,IG,KT,LD,LZ],[Q,EP,GJ,IG,KT,LD,MJ],[Q,EP,GM,HY,IG,KT,LD,MJ],[Q,EP,GM,HY,IG,KT,LD],[D,Q,EP,GM,IG,KT,LD],[EP,GJ,GM,HP,IG,KT,LD,MJ],[BK,EP,GJ,GM,IG,KT,LD,MJ],[EP,GJ,GM,IG,KT,LD,MF,MJ],[S,EP,GJ,GM,IG,KT,LD,MJ],[EP,GJ,GM,HY,IG,KT,LD],[EP,GM,HP,IG,KT,LD,MJ,MO],[EP,GM,HY,IG,KT,LD,MO],[EP,GM,IE,IG,KT,LD,MJ],[CA,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KQ,KT,LD,MJ],[EP,GM,IG,IH,KT,LD,MJ],[EP,GM,IB,IG,KT,LD,MJ],[EP,GM,IG,KO,KT,LD,MJ],[EP,GM,IG,KT,LD,LE,MJ],[B,EP,GM,HP,IG,KT,LD,MJ],[B,BK,EP,GM,IG,KT,LD,MJ],[B,EP,GM,HY,IG,KT,LD],[FC,GM,IG,KT,LD,MJ],[EP,GM,IG,IZ,KT,LD,MJ],[EP,FO,GM,IG,KT,LD,MJ],[EP,GA,GM,IG,KT,LD,MJ],[DA,EP,GM,HP,IG,KT,LD,MJ],[DA,EP,GM,HY,IG,KT,LD],[DR,EP,GM,HP,IG,KT,LD,MJ],[EP,FE,GM,HP,IG,KT,LD,MJ],[BC,EP,GM,IG,KT,LD,MJ],[CN,EP,GM,HP,IG,KT,LD,MJ],[BK,EP,GM,HP,IG,LD,MJ],[EP,GM,HK,HP,IG,KT,LD,MJ],[EP,GM,HK,IG,KT,LD,MJ],[C,EP,GM,HP,IG,KT,LD,MJ],[CG,EP,GM,IG,KT,LD,MJ],[EP,GM,HP,HY,IG,KT,LD,MJ],[EP,GM,HP,HY,IG,KT,LD],[EP,GM,HP,HY,KT,LD,MJ],[EP,GM,HP,HY,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8_2 : LevelN true n42_T 8 n42_d8_2 :=
  levelStep_fast (nl := 516) (nx := n42_x7) (hintZip n42_h 6297 (hintWords 32 102 [0x29cbd6f5a52b4a57fce57f51563f2f23c2d7f5e5395084380848160701084210842e5b807383ff85601f8021b04203056158541f80220bac10880e39c0018561,0x1f003c006000a800b00c0305294a72ffff3fca7282bdc5fb8a82a0bfce7f17e22e8e5ef2e1685e4a95af3fc10bdcfff94e5394a5394af395e7382e0abcf72bc,0xe32084060840f8840c08401081f0081f0080211d831008310084003e00001c000000100c008000316058000c017507003f806300c60000040301fc0018f0000,0x38ec39c273bf0741d0839df743ee8388c6105f0084010802f83e407d80f830015c076084711c471084b11c4007ce23809f1fc8320c8307c63f801f1fc6027ce2,0x39fe539ce7042e71ceff39ce738ee39cee7f81e3384e73fce704177c4ee73ff8721eff09ce33ff77dcec380e6bbeefb96ef81cef89ce77dd67528e77fee7084e,0x3e20cb85117921579ee7b98e044108821104420f39810841e0b81e0b82e739caf3dcaf05ce083c10824204842108427384888bc8f0a21042217382e5edce7ffc,0x3fce739c739dce385ce7a10e084e139c2705df711cc709df13841739cefc1d07420effdcebd9cea3beefe1dc77dcefb9d0741c12103cc703c27082e5d020a39f,0x3fce0c03183ffe7f83f8100403e097ca02fe40a73c0f72a0ffc1fe5415e78051c4111941fff39fe739ce39c06f01cff3fce7c4ee7c0ee73ffff3fce0ffcb729c,0x1c677dc7701c1739dc751df75feefb84eb39c873bf0741d0839d08380d6800de039fe7c1f003e010040f881cf800de039ffff9fe739c07d7cf800d683ff1ffe3,0x2e007c01004010040071dc7fbae771dc7701c777fe0918ae29a4efdd5f009c207dd6b38038021f1fe0682a0300600fba1783a2e2c2302baff75dce53be073af6,0x1f0080207c1fe5408e78051c4111941ce5fee77f9ce7397b3b9f03b9fe1b9c00780e73ffff3fce0dcea73fce739cff05c7738e4739e84380318005280afa8c0,0x3feffe1efdd0340c063001f573e0e7f8605c00f802008020e00173f2e0e7ff7e1b9ce7001e0003180df1ffe6ff38300420fdf97e0fff048c5014d20539e07b95,0x3ffbff1fc7c57b5ec2fffff10a94ffffffd3ffff3fcffed615c57fdcea51f9ffba97e3be0fddb7bb6ff07ccc618e700420f839ffbbffe7c0e52bffbffffffe1f,0x3fffffffc7f1ffdee2fffe2f8858c60421084217fff17c9f67d9f27c4217fe21085ffffffffffffe318fffffffff8c7fff10bffffffffffff17c5f27d9f27d9f,0x2c210842167ecfb3f9f8842ffc4210bffb5adffffffffed6ffc42ffee2b8be8fb3e8fb3ffb5ed6b5adfbdee215af745af745bf6bdb1fc7c5fffc5ff8b02fe3ff,0x215d56bad84217c42c7c47528e06b406630c7380210295ff8bff120681ffe2a0be2c7382109dce3bee68b80ff1a2703d087adfb7c5f17c561605ffdc5f10ad6,0x8421041ba041407f7106412aca192c41f2fc1c2c2208441091620ac415870bad4215ac2b12c4b12c555883e08975586a1586a409095212a4a92b1594310956b,0x21005f001ad02e8212c4b12c5502eab008080201704845014520085e0785f056a012fc0aac40035a0a5074a0fe3c0c03183f518963880a388ca0090810e301,0xe211d6759fe711cfffffffffff8fafff17d67fffff3ffe711fe4108ec108ff1084b11c4b11fe711fe711c423b3e2393e2381ad001ad06298a004000802a0042,0x3c2f80a5001ad02cab12c4b1540baac1200975588006b40560d851fc7f18063044051c46507c6b1e3f8f8beb1096212c5f5ffe7ffcff3e0e2bacff108e2c0842,0x3eb597f710501ba0411064b284ab9070bf07cb104a50884b9069512c412ae218aca1035a0035a0214a40080010045014a01004010100402e0908a02964010bc0,0x3e72244711d894b12c4a7a9ea5694f52b3b13fe9fa73a42428433984852902208441095650ac2b0ac2b585655896258855586a112c25f84a4290a5f97e55842b,0x1df77dd2721d4a4dce821c88384c4e042388ff1112920962388e25892b4a56212c5f5fce2388ff3fc87624ff3fce29ac42388e24904211c47f884759c4b11ce7,0xac753ec281c630d08198c631b3931a7ffd0c69e73f31bff37ffffce86950ce99a4ebdddffbaf777fee87e0684ff381a1f87e1f87dd083a6643913cba73fcdd3,0x1292249f9cfecf8a79664494b3e21525f294ac97ffffe73f30a62f9be639cdffb194355d5f99dd4f52c625302b0bffc0bf0318d4fdac601273fd4a600210500c,0x19f2258927ffffb26c208424909f17c5ffb0421305f17c5ffa5896253d4f53d4a7a94f589ff53d4f522127ec6270c6258c12442627ec627ec62484231244912c,0x3ff6084260becfb3fffffffffffffffff10bff65bf6633ec60be2133f9ce59f47d1f67f3ffe6799e59364e6298b3ffffecfa333623e46253f209294a48c1305f,0x70807ff003e00000a000000181300400000005fd6071dc00100c07c1e0000005c00c01d8003e073403f807000c6018c1967fffc8bffc89826644217f39f8be2,0x2129421f8701084211060180e73fce7ff84b10843f085400802108be208481607e1f042108441fffe20f881f8021b8420306610002171ceefb822086e1089c1,0x340398c6018c000000107c0a0000e01dc4700a0010002b80304000b8421f80210801f0a821f87e10fc210842030021088ee3bbff086e10942e2843f0b892,0xcc030c405d580615f05ef700802b83e015402052f407c17b9cdf1ffe6fa94307c21f801f1fc60fdcf738c8060c8360000f8006000000017f580120141f06000,0x1ad6f38dc35a8e011c6fda03b5a7cb66d1379c0000d02f8be348d68fff6d50d57d460fc1f083e1007e0f981f30140502f701fffb9cc751ee009c1507cf7a9c04,0x4d109a2fb45f3ff27fccff3d8e84344239c4711c4711d6769c47388e4408e23b108fffe8fa3e8fb7ff47da7fffe83a0e7fb5ac6b49e6b6d6fe1ad037ed035bf,0x5e0785f02100009ad101625896258aa05d560a804baac40035a04507440d0340c1518ea0880a388ca040d636084711c82c084711fe2b4ed91344711c4d14da2,0x175ffc41407e810441934a12b641c37c1f3441420226d435688256c431694206b4006b4169db20ba0404004014c021004200be0101020201ff88121140514802,0x10842114ad115473958a0bc8f0b545515473950b5a10b5a1b12d90a04140441091a20b4416870d0b5a15896258962ab4350b42d68504a9115455156d421ab50b,0x2c8245a53c4e56b441091a839c56422dc4211cb72dcb7b8842396b4b85b1792b211c15908fd8531645ce5842b705cfdb88e5b93e66bce579caf3dcaf29ce0b82,0xe33b5a73b5a7b12d911e8811d07ffc4791cad29e4d11fcdf1f0d3a04140447091a20b4416870d4202739ce711c4711c55388f5388e7104e269dad3a08422328,0x3e014c13103e200be0101020201fffc12c94059c81fff81eb7c0840040388e03ccf93d8f707d67b82a0b9ea7b800d6811f1fd0340d0304c639822028e2328107,0x24742107b2d7f3e5735d976588f65897f39ce739e67c9ed63ded53d8fe3fce759d67420e8fcfe8ca2c8b44e5b45053ae685a0e7981ad001ad05a76c82e8b8100,0x4b29ca7cacab2ad8bb2f2739f2791ca729f27394a7c94f63d0eb3ace529ca529ca7294a5294a5294a5594ab29ce53a1073a10841ed6b5bc741d07b1e5629cb6,0x1a76b4f96cda26b5a05b40771ddffc2b06b5ab6adab6adbf035b86b41f01d0d761a7401c000dab694e8394f239d05294e5294e841fc529ca7c94a5294f95ad87,0xf768847bdcec391a43b1a217ec2b344d08841fffe71350d11f22989ad109c73bab08544225996b7bd6f8ac110442087d6278413a04ef88e80badf6b7ed6b5b6,0x2358d6358d6d3b64536cc4df89a2fb7f93fe67f9ec7421a799f27b1ee759db539ea73a3f3fa328b226d9891369ff3fa0e839e643b1ac391bf3e1b83ddbf389a2,0x162a804140440a803508003180841908320c83880a1884a000420a8d63fc7f1fa1178fff115d08fde3ffc45f17ea84523ffc6b4ad2a2a8a288a2348d2318d635,0x6b414a0e941fc7f1802107ea312c71014310940021000c60042108207d020201ff8812094050c8020f81e0e00200800b88010040100415a800b5816258962,0x3f5e53958fcbc8f0b5035a0035a0a52941004007ee200401004010004d6880ba084b12c4b15401a840207d020201710241280a190041f03c1f82b50082805422,0x15fe2b9755394e528abd85f50a82a085c173fcb715ca529ca579caf39c1705fe215ee7d52e1685e4a95af3fc1085cfffdc472bca7155b2a94ad295ff395fd455,0x1ff880200847fb043103e410c40ffc00f8000070000000604c01000005801f5817c00fe018c03180040301f078000001f002a006000a800d07c6007c6002ad6,0x2010401f83e607cc05014015c07f884731d4710027003e2388e201be3ffcdf52860f843f003e3f8c1ff9c47190c2030c207d420614207c420080210040f8802,0xfb0001081f002a002c03f807000c60f807f00c1ff801f00000f800000220f80800001058064c00710400b180000100403180f0005001605806057d460fc02,0x3f05c3fffc3f0c43101416e841df5a1c85e1d2595c55c9d85f9de589d8589d55f9dfc38b08ba302bb1f003e00001800000060180080007d60c01d802c00003e4,0x1c00000060180080007d7802ea0e007f00c6018c0000080603f807c00f800b00c0302fff5af185e318c2f0b5e162589625896b72dcb72dd85b9787616e5e1d0,0x6b40200800ffc40080200000020080160006b40b12c40084005ac006b40420c8418021000630086b18801104041044208841a60421056118441c7c00f8000,0xd680df1ffe6fa94300420883ff28fff88ca0f9ce30371f003e00000a06000060003030008000003e4003ec003f8058004000059c005ac03f8063003e01fc03,0x7f00c6000080603f607c00f800b02c0300c006b4180370d02bea303e007c010040100418c0292f98a0f97e6903ff55ac001ce03fce63a8ff004e0a83e7a9fe0,0x30009c006b406f8fff3614a1802107ce71ff00934a02b640c37c0f3440c0040403c0f9ea0a9f002b6208b4a0036df003e0000160600040000c8260b000002d60,0xf8006030010001e0010006000f80006b4005ac005ac0059c006b403f8063003e01fc0300063001ad0030d6e00ac28c0c00180040100401000e701fe731d47,0x1601030b12fe027c7f20c8320fe0c0f03f801f1fc602018320d8020d63035a0035a02130007c00c00180601fc000a0001f2001f6001fc0018f000006000b8018,0x7ff8fea50c1f1fc6004c63983e358c8463084c0be0c0be0fe042c030217c80fb01fc0318063e0211806308010858c0300b8300f816c591785e3e0c2f0bf800b,0x3e0fb7edf8300fb70df83eafabffc601ff83ff07d5e07bea0601747c08c03e0c4c13c03ffc780807ff8003e0fb7edf817f5fd6a57c0b5800b583e0fb7edf83ff,0x7f1fc7ffffffffffff8fe3f8ffff8ffff8c5fffc7fffffff8c7fffffff8c7fffffffffe31fffffffffffc63fffffff]) (hintWords 1024 51 [0x308721b234f5235ef86a19860472345913c2c8482c85e168542c0b02b0ae141a82b8441f84e123d610064f43d0f4844f4840f40660f3d04f13c4f25c9707c1f,0x10a401eb42909425083d15f4214307c1f42909065ef05a2488d094250a401ef4250957908888473e50025e2188047820190661f07e1e874473d9053d21a41104,0x10f07d1144d114451043d624341f8b01f05a2b4441f4451144561440478a90d07c9a43c1f4362907c9a269608a01f2684743627268f442a26894f43d10942909,0x6a1706a170240b02c048120902404812090478e0478de3604a3505812048248d23307e2b07e2807e328c6308bc1f1a8390e424090390e4598b84f8b56343d0f,0x24504812048130902c0902c9124390a410b0240902c896237c61b07e408fe3e8f63c07e3b0b0240e4241a82c048121a8390e4391aa3a0e6391a8395906a51039,0x479224704c8b0b88b0b88b22c8b0b82e22e26891f28708b0b85e0b87422c1304c741796517874178741788b049190482c090240902c048120902c092460902c,0x3d0f43d0b02c0b0120b02c9342c0482c9302c0b02b0b02c0ac120ac2b0ac2b0ae4b0ac6a1a86a0ac2b0481f9282b0ac190641913e49344f6344d146c3004812,0x240b2510b02c091f70f6520b02c0b02c2789e9449e2788547c852691f268857dc9e2789e2789e2789e21485090249401f0b0244782493c6a0f43d0f43d9388d,0x6e1306e1306e1304c22c4c1304c1304c1304c1304c1304c1b86e1304c1302c0902c09121484240b02c0902c0b02c9502c94c2c0b02c484240b0240b02448120,0x259279232681f4365826a572789e07ce76506318e562150d2689a1101f07cf53d6552690d07c9a1304c22c4c1304c22c8b0b88b1304c1304c1b84c1b84c1b84c,0x25c0481296a6196e600b25f9782c0ac2c0ac2b0ac2b0ac2b9742b1a82b29a5c96e5a3d4f52825995e569541f07e510b01f07c1f07dcb6546a1a8641901f07d66,0x1269c43d0f66b9a2709be6e735979b66c99e139aca228a6a99a6929a68288a29966299e62434a228a1399a650481284e6498e62491cc6581204a61968120481d,0x2b0ac1f07c6a0ae779d01f0741f086723d4f59e0f53d50f9cc669c50f9dd0f43d0d9da739d50f13c4f13e7404e7313d2713c130741d0f43d4983d0f6720f43d,0x2404817a0a8109066a027f9f8f59f4f53d610064193d5294a0974a0973d41f064f59f08d05e7b3d08d19a7a0fc3f9e4050f42c0b2780b01f0b01f0b02c0b06a,0x1f1090245d867a368ca2e7e05e8aa04120482419a89344d1344d15a012a20a6a1c2ea181204812a141207e8407c1207c2404a8307c24090240481507c2007d67,0x240902409012048120482404824092930929204a87048129f81604a789a25b95424090127a86777067090240902404a91a4169090249fc24a3e8ea2c12849fb,0x24a74240929c048120482409024090129fe8704812090240902404812a6e9aa66989f67c0902419c240906704812a5e9619e95a50679e4210852a5a86753067,0x48120901209024])) n42_cfg n42_l7 n42_len7 rfl (by decide +kernel)
def n42_d8_3 := [[D,EP,GM,HP,IG,KT,LD,MJ],[D,EP,GM,HP,IG,KT,LD],[BY,EP,GM,HP,KT,LD,MJ],[EP,FS,GM,IG,KT,LD,MJ],[BJ,EP,GM,IG,KT,LD,MJ],[BK,EP,GM,IG,KT,LD,MJ,ML],[BK,EP,GM,IG,KT,LD,ML],[EP,GM,IG,KT,LD,ML],[BK,EP,GM,IG,IO,KT,LD,MJ],[BK,EP,GM,IG,IO,KT,LD],[EP,GM,IG,IO,KT,LD,MJ],[EP,GM,IG,IO,KT,LD],[BK,EP,GM,HY,IG,KT,LD,MJ],[BK,EP,GM,HY,IG,KT,LD],[BK,EP,GM,HY,KT,LD,MJ],[BK,EP,GM,HY,KT,LD],[D,BK,EP,GM,IG,KT,LD,MJ],[D,BK,EP,GM,IG,KT,LD],[BK,BY,EP,GM,KT,LD,MJ],[EP,GI,GM,IG,KT,LD,MJ],[S,EP,GM,IG,KT,MF,MJ],[EP,GM,HY,IG,KT,LD,MF,MJ],[EP,GM,HY,IG,KT,LD,MF],[EP,GM,HY,KT,LD,MF,MJ],[EP,GM,HY,KT,LD,MF],[D,EP,GM,IG,KT,LD,MF],[BY,EP,GM,KT,LD,MF,MJ],[EP,GM,IG,KJ,LD,MF,MJ],[EP,GM,IG,KJ,LD,MJ],[EP,GM,IG,KT,MF,MJ,MQ],[EP,GM,IG,KT,LD,MC,MF],[EP,GM,IG,KT,LD,MC,MJ],[EP,GM,IG,KT,LD,MC],[I,EP,GM,IG,KT,LD,MF],[I,EP,GM,IG,KT,LD],[N,EP,GM,IG,KT,LD,MJ],[EP,GF,GM,IG,KT,LD,MJ],[R,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LI,MJ],[S,EP,GM,HY,IG,KT,LD,MJ],[S,EP,GM,HY,IG,KT,LD],[S,EP,GM,HY,KT,LD,MJ],[S,EP,GM,HY,KT,LD],[D,S,EP,GM,IG,KT,LD],[S,BY,EP,GM,KT,LD,MJ],[EP,GM,HY,IG,JR,KT,LD,MJ],[GM,HY,IG,JR,KT,LD,MJ],[GM,IG,JR,KT,LD,MJ],[AP,GM,HY,IG,KT,LD,MJ],[AZ,EP,GM,HY,IG,KT,LD,MJ],[AZ,EP,GM,IG,KT,LD,MJ],[BO,EP,GM,HY,IG,KT,LD,MJ],[BO,EP,GM,IG,KT,LD,MJ],[EP,GM,HY,IG,KT,LD,MD,MJ],[EP,GM,HY,IG,KT,MD,MJ],[EP,GM,IG,KT,LD,MD,MJ],[EP,GM,IG,KT,MD,MJ],[BS,EP,GM,HY,IG,KT,MJ],[BY,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KT,LD,MP],[D,EP,GM,HY,IG,KT,LD],[D,EP,GM,HY,KT,LD],[EP,GM,HY,IG,KM,KT,LD],[G,EP,GM,HY,IG,KT,LD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8_3 : LevelN true n42_T 8 n42_d8_3 :=
  levelStep_fast (nl := 516) (nx := n42_x7) (hintZip n42_h 6661 (hintWords 32 102 [0xb00c03001ad001ad05be0003e0000160600040008003e00640c00400001ad0016b001ad00fe018c000100c07ec0063c007c00f801e00300020005816018060,0x1a0259962104010042b02c21648c0319900842b580b62c8bb2f005ac02061625fc04f8fe419076180630200c1a06c0106b1900c07ec0c581fc7c1f020180200b,0x20e8b8b08c0ae035a0035a02298a21008020002300c60042101ad02d8b22d4ac016b001ad013e3f90645286060c6c0106b1fff80340d037c0f3416b01a0681a0,0x98fe3e463082108421084210842109c27098e109c21385f7084e109c2121c817dd2115c5149c2179de17dd5179c2109c213a0c8321f27e048320c80a0223a02,0x20318005280a228c0100020040100401000e701c4731d47100270006301883210c4528600840239c7ff8812314053481812842008f5054e201471044650308c,0x420884208842090480a04208421b5821b5821b7821b582208421f842208421f8436084211082110821f5821b582427c21f8428084410e4240b4210882209028,0x3e4fa328b21881208812181b5821b58362588208821ffc4108822b08420884110822108421084208441b582421084212d6208211084217fe20e442090420e042,0x21087e108442084420848409081f1022087e10880130481001010842239c230903942336422d665b3f17d08bfee220b22b0b02422e260b22b0be21084842108,0x42108421044208821110842108421081210220844210844108241083810bff1044208842088420904209042084840871808424090380f82208421f842a0041e,0x80081f0081f388ff01d8731d47fd41f3d4ff000270100c1906c01be3f90c45287101471194000840439c6421084090380e0211045810841108411043ff8822,0x5817fe2ffc4c1105817c5f17c421089f27c842308c2308c208442084c6008661880c03eac2be05314610812314053481f5781e57c0207c0207c01004010041e,0x8a007f8004242042c204380f821084420882110442084840908408481607c40903f004410dc2110026090200043608447384614048c6108c613f8c7c4411058,0x421084210842104411082210484210842108420841104820b0842044210882104821070210841ffc4110841108412084120841090810e3011043f0844108481,0x14af87e20902cb12cc093e4f908452981fb3e40904267c28106e8f844124c33207ffc5ac1104419902498484210412084120b021083fc0844205840e03808be1,0x4c1105817c5f17c9f27c842308c27d9f230821309f17c82fff1fffc4210be4113e26049665881c07eac2be1531441083f207ec0abc1f28220fec217c2260882,0x360dbe2f8436b0436b04210fc21b0020088410dac1213e00a0214042200721204000844158461404210d8360f836f842110441b07df0848c613e467d84fe31f,0x41f0501f88410d8962044115842104421084210842104222108421096b10410884210b22104821070210841108411084120901408410d8360d836f8be108822,0x3f0745c584605706d60854a0a88a20442088421094a106d60908421084528821085ff8822088225783e1282208822088220a02810422104820e0421044120822,0xa4293139fc852904210842114a2108421384e115c52b84e138427084e1090e40bee908ae2964e10bcef0beea8a4e1084e295d02c0b0a16902c0b02c0b02fdd0,0xa12fc31080a1094006b4052842528802003f3100a208401001ad02c212ac4b10021001ad0142119465180210146b180a020014294a501402281605806501460,0x410fc01090246052100033987e15043f0e0410cc21104210866901801c07010e4212482129421c070108422104e1388410882210429e850108c84f909d08521,0x12410841c0841c0be2f84840b121c070114c2210822088424a4421084210822088411082448822091244913f21129ea7a9ef521e85290b124e87a9ea4400dc21,0x3497cc199a41f87011067910be110422325261605f0fc41e8529ef5214cc219a6669a7f39a4dd4f5219a7fd0f53d48889f8b0210441f8b0222524108220fd22,0x124fe31f12522125241605f17c5f4fd29fa7e9fa7fffa53d4f53dfa7fd4f53d4a43744c28486614866437e69310339a7019e679f86739843f9fe664a4c210739,0x2208842104411085ff8842108410891f1050127c9f27fe427ffffffff087fffffff14c2167c24c8721cfc5308441107e1fffe9fe3e94ffffc112927ffff913f,0x2208446ffcc210841ffc3f10424f90c4ffc84f9bfffffffffff310682104280c8321182234822088220883f0fc2227fe2b0841107e2c0b3ffe44208822fe442,0xa5114220882210445284a1114a5294421084108825284a5284a1294a5297e5294a5294a5084a5294a14082808821219860889f0e721108410fc5811bff30442,0x5ffffe229482c0b0298be229482c0be21085f2fcbf2fcbfffca5f97e5f97e5f97e5287f3284a1fcca1090a5284a5286730fcb8294a528822087f3104a209425,0xa12b5a50b5a129421294a12b425635816043f9b025c842d0b4ad6942d684a1097ffffda10b4a5695a50b5a128425294a56842d294a5290a4c4e7f214a4f8bf3,0xa52882208821fcc41284a5288a11044229425088a110825294a2108420844529425094a1297e5094a52fca5294a5294a1094a5294a469425687e5294a128433,0x10040204ce23fc1504cf53fc0729cc751fe009c1f0147f1941107e651fe711940698e6537d4a1802107ce71dcb3094a5090a5287e5c14a1287e5c1433984a5,0x5f114a41605f10842ffcbff94bf2fca5f97e5f97e5f97e52940507e6434ca6200a09c8df994d20601354d5f078135795f028aa308130081f048080081f00401,0xa52944210841088a5284a1294a5297e5294a5294a5084a5294bf2cc212942428721cfc53084411042208825094bf27ca4c4e7f214a417e62ffc452905816053,0xa5c8ac2c08a5c8ac2b8842117e5f94bf2fcbf2fcbf2fcb9295164591fbdd1717d1740905ffca5297e5b14a1287e5c14a5294a2094252944508822114a128445,0x14a028aa3004000801004010040039c0729cc751c4009c0018c0628ca53154a18021014e71fe65014a6fe0aa283fe2a8a0114023941539405194051941629722,0x8b12cab12c4b5b96e595c55b96e5b88b72c8efad0e42c8e92cae2ae4efafcef2c8e22c4eaae4e295d02c170214902c0b02c0b05ba10745c5846057008629800,0x180080200802001ce0394e63a8ff004e0035a031465298aa50c01080a738c8507ca537d4507945064a0f9ca0a9ca0f94a3283e528ca0590ab5ce6b214a45916b,0x3cd2014551804000801008040240080200802001ce0a8267a9c80394e63a8ff004e0035a0880ad8b4a03106429bea50c01083e738c056b4a0035a05154603000,0x1f06000001ad0016b0016b001ad00c8018c002807f00c040018001000600010100a00012000a0010002800b01c0300c05280a0695a02824d2b640035a0f026d,0x12419123e8fa3e8123e8d2003064183a358c424908c0108c01080201802018022c4012d8020c8020c80035a0035a0200130008001813480040100001240014a0,0x263f8c1d1ac6405d0902080482734fc8024c1202014b90005816098c03980894908217d224900417c0417c042018907c18012605a5645e17ff808b22fe002d60,0x13d4ffe9f9124fa4974fc8922489fa529fa5202352d203e09b66df80c94988404be604cd207c1f07c136cdbf0192b32febf816b074096f5a901a639a4dd1f460,0x5f212c0b1180ce404588025b0041a00819004c819f04c1307c9302c0b00c0303008010080112927c89fa49ffffe44a49fffffffffe9fa7e94f53d4f7e9ff53d,0x3e3f8d63fcc809340d901a0681a0681a0680080200010be42008c02c0b0106019019c833ffe72210bf90080202febcaf0bf816b07c8327c7f1fc6018c1f1ac62,0x63fffe328c6318d0819d0718e1f81003fb46468fe0198683214a18000f8461f8071043e31fc0341ce3035a0035a037fe6035a037d665e17f035a031064f9be3,0x1f57c1f57c1fffc68403e0f9fe7f80ff398ea3fce838c01383e0f9fe7f807fe8c6840c401b1a32347f00cc34190a50c6818c631f48398c200fc6018e3118fff,0x23f27d08fc7ff8ffffffe31ffc84ffc046fda407c1f6fdbf02bea3101f691bf01be3fa0c85286407d1f020800fc1f083e1007e0f8401f808407e3f37c1fffcd1,0xff01d8731d47f80270541f3d4ff07c0c6fdac01be3fb0df528609843307fff1ffe7f9c7f8fe3f423f1ffe31fa23f447f1fc631fc7e4fa11ffc7ff893e4ffc91,0x2e7388e7100e761cc751fe009c1539c003a0e3603ed637e0f83edfb7e053146603f3f826c006609841f0803f03180fcbe6283e5f9a40fabc0f2be09cc1f07cff,0xf277cfe778ff75ce2754e875fee2c22e8c0ae3fee73dfe73dceb3ad7fface7ffce7ffce7f9fe759fe039cff01cff003e039fe071ff73ffff5c3e7ffcf03fc07,0x1005794a51cff521433fee73dfe7fffff3dd6bf9c4b12c4b12ee23b847bb8ee3bae771feef9dc7fba1f81e1fffe1f87e1f80a0b7420efffe743902389d2395c5,0x3e5547f1517eaffd5f0294af814afabeac7fea07d4052bff52bff52bea02bea0594affd4afabff52bff57ffffabeaffd5f57c0afb5586a8405298a30000f8541,0x15857d4afabeafdadf563f8fe3ea57f0ab595fffffffa95ffff18faad657ffffffff52bffc63fffffffffd4857b0a12a4a2fcaa97fff57d42c7948b7d55fd55f,0xca628c6999862050604cc10066604cc1033e6348c6f98c5303e607cdf364c69ccc761cc761cc6ffcc64f4c6f987f320c6f987f330c9498a62fcdf32ad657f0a,0x1f07cff3fc0761cc751fe009c1f07cff3fc1f031bf6b006f8fec37d4a182610cc1f07fe51ffff1941f39c620188d331a6f80cc01bed331a6f80c001a733298a,0x184230c5298a6f94a5f94a5298a6f94a5f94a5298a5294a5294a529580fb58df83e0fb7edf814c51980fcfe09b0019826107c200fc0c6029ff9beaf83eaf8273,0xbf2fcbf294d2298a6fcca629bf3298a6994c5298d9c9bc6294a5f9be6294a5f98ccce586918a529586618a5295862308c36726a98a5297e6f98a5297e6fffff,0x3f11c80439c7f011bf6901f528df007e107fff37fe7f9cdf19be4317f32fe7f9cfff297ecfcd9ffb0a5633ecffe73ffca5fffffffd8cffcbf297e5f94bf2fcbf,0x47100471008d1008d103e0fb7edf8080fe7e0c901f0803f01080fabe0fabe0ce41f07cff3fc0751fe009c1407cf43fc0407da46fc0452860f843f0441ffc87f,0x641810358d44518240082010401c0086030c05014015c0711cc751c4009c0039c0620c843114a180410900060c83008e7191a2011a2061a2061a200840a7c40,0x80104412030010441c02c4b644200480104020803807c5f01320610180580840040104411016258962588010800b5808010441201041910340d03008212000c,0x3ecc83ffb02d6f816c5e5765dee0b86e1b8040bac4bb811f1fd0340d034026140660403ff60fff40d8040d632058060480f8700c06e0b8440106e06048020580,0xe71da76cff33fcf3fb5bf99cf37b5af7bdee8fcfe8ca2c89a3f3fa2689a279ba3f947ec8b5d1ffdee8ba3e8423e8b32d9c866098720f86c0b07e0fe7f9603ec,0x20f8401f8040fdbe0b081f07cc0f981f5781efa80207b00fdbe0f82d601fe731d47f881f388ff00027000e701be3ffcdf52864030641b000f843f003e3f8c1f,0x3339e7ea57db8c35b7bb51f9fd19429536ce689b5bf9fd0d44d132298d6288dfdd5f6890d136f7437186dd42689576b1446914c6abea310cc030c407eea0fc1f,0x2a6ace66d9cdbfc355f6ff2dfcdaaf37ca6a10d]) (hintWords 1024 51 [0x1f090240481204e9f04812a7c1304c1204c2e0b812a8012a7c12a8012a7c12048190641907c192348d344d1048127c82e0ba9e04a8ba14a6a2e850ba8604812,0x27faac13aa8210841204824aa66b95812aa024092a7a9812a80129fa7fa9013a96a49f8120481204ea20481204aa307c24090120481204aa2048129a81f04aa1,0x2b80902409257092b7672b604ab5ac82ead19b07c12acd9a0f6b22341f2343d0f4120481604aa404ab1a92a204812092b00481204aafab824092adab02409012,0x4c1304c1304c6784c1306e1306e1306e1306e1306e13024130241b84cac82409024b0ac10902eb02bf092be09024092bdaf021084240919d09182aeebaae424,0x258b1c3d0f41705da105d830f43d0f43d0f43db1ac505ac1680b5b10b52d4b52d4b54c8b52d4b567cb54c8b54c8b54c8b54c8b5090b54c84c04ec31304c1304c,0x1f04c1207c1f0903db2ac90f4240903d0f43d0f43d0f4244f81f07c1f0481f07c240f43d054200f43d092c50903d6893eae4413984111ec8b12c3b0ab8ad6b3,0x24091340b2594d024b3424ac934090240902c7f0240f4d10f43d11d3e0904e0542011c47092cc0582e0b83d0f43d0f43d0f41204c3d0f42eb19a309024092cb,0x212d4b52d4d12d5324c932090b51304c1304c0b84c1306e1b86e1304c09024b48244d1340902c4d02c0902cb442cb4024092cfb3824ac82409024084214d024,0x1f2b02107edb6c2dab66cdadaa6a4021b62d707c3db583d07ed509c2707c150842107e6c1a81f94a2d452d44501f098210843d0f6d301405450210842108421,0x2e107c2108421b80210801f08421084210f43d09c1f0f43d08420b7c2009c20b793f07c3d0f427a2421081144503d0f51409c2713d140811413c1fb7427b7027,0x1d0760cbb23207c2c0a6b7aa2eb0b2eaba6e80a41f07e334d41f331d06b0ccb84ccb501f8c47c07d18b9d1807ee6b96a7a46e407ee307ee207c1f9b65d07e2e,0x240901207eefbb8240929209024bb4240481f9ba5e8d6e83e46d778240906d1b6e21b6d5b4c12048128c42c0a42c2a0290b1408d1357cccc744cc6b42c0a4cc,0x1ae0f43d0481f04812bcc120902404a813e4243e424048128d8123e5fd090241b4240906d048125dc6d5b06d3e46d04812048240901207c12bc8f98caf1bc06d,0x1af0901f096f80941fbdef6aa6930901fbb4250941f07e6f97c1f8dc47ba84707c1f77ef5bd17f0f6e307ed607c3d5b41f0901f0902407c24096e90b0216c1d2,0x240b02409024092cb0941f096fcbed4107c25a284739c4711c47094258e0477f83d0f6fabe43d0f43d0f43d0f42409024094241384711c2c0942c11c15081d3,0x2fdbeef6bceeea15d46d02fb96deb6701c02ff0492f0912f07efebf424090244bd2f07c2c9c02c07c24bac1f2288a2288ab901fb5c1f07c24090240913e07c24,0x24b9edc04812048120902404812c1b050481f07c1f048160481209012c101f09024090124dd3707c1f5bafebdeef07dd56d6e6b6b03c081204c21086a4a2c2e,0x1204824be01204824])) n42_cfg n42_l7 n42_len7 rfl (by decide +kernel)
def n42_d8_4 := [[EP,GM,HY,IG,KT,LD,MQ],[X,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,JR,KT,LD],[GM,HY,IG,JR,KT,LD],[AP,GM,HY,IG,KT,LD],[DS,EP,GM,HY,IG,KT,LD],[EP,FK,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KD,KT,LD],[AZ,EP,GM,HY,IG,KT,LD],[CO,EP,GM,HY,IG,KT,LD],[EP,GM,HK,HY,IG,KT,LD],[BO,EP,GM,HY,IG,KT,LD],[EP,GM,HY,IG,KT,LD,MD],[EP,GM,HY,IG,KT,MD],[R,EP,GM,HY,IG,KT,LD],[BS,EP,GM,HY,IG,KT],[EP,GM,IG,KR,KT,LD,MJ],[Z,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KN,KT,LD,MJ],[EP,GM,IG,KT,LD,LF,MJ],[D,BY,EP,GM,IG,KT,LD],[D,EP,GM,IG,KM,KT,LD],[D,X,EP,GM,IG,KT,LD],[D,EP,EQ,GM,IG,KT,LD],[D,EP,GM,IG,KN,KT,LD],[D,EP,GM,IG,KT,LD,LF],[EP,FN,GM,IG,KT,LD,MJ],[EP,GM,HQ,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LJ,MJ],[AD,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LA,LD,MJ],[AI,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,II,KT,LD,MJ],[EP,GM,IA,IG,KT,LD,MJ],[EP,GM,IF,IG,KT,LD,MJ],[CB,EP,GM,IG,KT,LD,MJ],[EP,GE,GM,IG,KT,LD,MJ],[EP,GM,IG,IN,KT,LD,MJ],[EP,GM,HU,IG,KT,LD,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8_4 : LevelN true n42_T 8 n42_d8_4 :=
  levelStep_fast (nl := 516) (nx := n42_x7) (hintZip n42_h 4327 (hintWords 32 102 [0x1b74b1a91358d6192dfa5896b08db7da423692f99ac349bf6d9a8434466344db98c949bf6b5da4235b7fb4866348d618cc4b126ea7a96a53d4b5ac4ffadea7a9,0x147f8027000e701983624dd528604842900183f8c1d39c6c61bea6030a603ecc80401640c012401029fc8180f9c4011d8060c8020d80630d8331ac6fcc64a4c2,0x3ff10c9f17fe3190831ffe327c8327c8327fe327fe3210641fc841907f210641ffe41fc8327fe327fe3525460a40908181007e097cc061a4050140ce40749cc7,0x3e4fffe4ffffffffffffc9ff93fffffe427fe427fffffffdefc9f20c9f20c9fc0c9ff8ffd1f7a321064f8fe410c8310fe420c9f1ffa3f8fe32306840ffdeffff,0x3ec67d9f67d8cfb3ecfffff67d9fffffffffff633fffffff633fffffecfb3ec67d9f633ec67d9ffffff67fec27fe427c9f2109f27c9f27c84f93e4fffe4213e4,0x40803f010c0f980a02808400fd398ea3fc0138007380c4193e6fa94301021203e41906407ce71fc843101f210c407d440614407c8403080f9c4011c80f9083,0x2e03ffff398ea3fc0138040f9fe23fc9f3301f67cc407d580615f05ef700840ffce6f8fff37d4a183e10fc00f8fe307fe7f9c6407fec1ffe41b00aea8c1e83a1,0x3e7ffcff3fce2f9c5759c47108e23fc4211c4759c4b11c47f88fffffffffffff93e2388ecfafff17d67fffff3fce7fabea307e0f841f0803f07cc0f980a02817,0x3ffffffffafe217d67fffff3fce7f90ecfb0e4ffcf8fe0ffffce2588f758847ffcec393e43b3fffffe23b042390423e0423fc42fac425884b17d62588e23897f,0x7f208c207d823081ff894207f025081f1081f100423fd821881f2086207ffff8bebf897f12c5f5ffe7ffcff3fcf7bacff3ffe7f9ffff9d67fafe2388ff3ffff,0x3f003e3f8c0407fec1ffe41b01f39c6afa8c1f8041008200fc1f303e60280a00ae03fc42398ea38801383e2388e201be3ffcdf52860f843f003e3f8c1ff9c47,0x15ffb144f914cfabea307e0f841f0803f07cc0f981f56018fabff07c9f3301f67cc407feafffe0c6007f9cc751fe009c0039c0207ce23fc06f8fff37d4a183e1,0x31ffe3ea57fffc7feaffd58fab0afabffffffffffea57fffc63eaffd5ffffffffd4affff8c7feafffff57ffff914cfb144fffeafabe2fe04abdfffc615f50be2,0x9f61086f93e66189f37cdf3326c11989127e6f9989627e6fffff6108c37fe621bec627ec2258661bec627ec62586ea7a9ea53d4a4cc4ffa6ea7a957d5fc7fff,0x3ecffffffffffffffffb19fffffffb19ffffff67d9f633ecfb19f633ecffd9ffb3ecfb18c360cc4b13f37ccc4b13f308d74b13f4892c330df4b13f4b12c3308c,0x805014064c0749cc751fe009c0039c0660d893754a181210a40060fe3074e71fd8c37d4c0614c07d8c01080f9c4011d80fb183203e460d80fb19f67d9f633ec,0x65000630206b1fc9f27ffffffffffffffffe427fffffc9f27c9f213e427fff27c9f27fe4f93e427c84ffffff93ff27c84f908a4a8c148121030200fc04f9986,0x10002108402d6b5b36f0100402c0958a02da404211605800b600200802100420081e008180016b02d8bcaecbb54165d5770016b00063023e3fa0681a07101471,0xb906400c9002280a5008020016b02cab2aecbf816b00063014a3294651946018c051ac72014080140529725283c528240280402832b282ab280a3280a328008,0x25b4828422c1b043fb7c2198721b583fb08360f83f085080e673cdad6b5436b56d70dc21b85080a3f3fa328b22d1096d141428086689a260414a500108014a5,0x250e42129439286c1605080d4a509439294a52fed6fb021604a5094a509425294a52fca5294a5294a1094a529428406c142116406d6b5bd60a03f458360cac5,0x40c3440b34404200268802688046a008688010040100402b802008020083e2b80a1ba0a12864508505294a5094a50a101f14a128725294a5c87210ff2c0c825,0x10811f1fd0340d03402c340d800042040d63080200f81e082d607ec00802008020b12d908020080205896258962004204106440d0340c010810358f2d1008d,0x33605acc064020080c065620096c064680206c048200c8010040cc8020080200833905ad6b5acc05ad9021080802008020102c0103e05cd795d976102cb12ee0,0x10110d0198fe41a3e3f8fe340c2120fe3f8d0818461184611910108c23420280a06840edffe420080200817f5e5765dc01083f91e7e3f8fe300420f8d63423f9,0x3747e7f4651645901b5908605010cd1344c280a2c84582845ac1ffec10a0280a028fffff08c2308c23fffffbdad7184234048340723406c3406634044140481,0x101cfd1fcfff947ffffffff087ffffff9c872147f284050147d9908501407e1fdad6b5acc0dad90a1080cc390dac1fd841b0441f87339e6d6b5841b5856b86e1,0x3eea9d0e11c4e109d06c0f0f93f02419064050691d0141d171611815c847ed6606c1ce6dffe44160441c842cf87390d82c1658110739cfff9fdad76042c47d81,0x3ed535aa27c9f2108a531a21362d2aa2a2b482130ed69ced69c8c610e26b4471344d1344d11dc7bb8ec708ee3b8ee389c23b84743907bba472b8a793847f3bc7,0x1a5318a5294c5294ad295a5294aa6b558535bf5114c5108dc35b8689a26884d129b86a1be6fdb2515a5549a212bcd4344dc354d6a84c1104a561a2136adc2aaa,0x1dfb38b08ba302b8ad934ad234a66b486294c66b4de315a5690c6294cd235a4689a5695b2688cd295a2689a66b4d5315a5690c6294c2c0bed109a66b4c5315a5,0x6b19ed639ed63dad6b1ecb5fcff5fd765d9763b8f671dc7758ee3d9c771dd0b40f0ffff0fc2d0b43f05ba10758e8720fe748e5714f2758fe778e877ce2708f6,0x100fd840904a02864005ac0b5ad6f0101f06c010040058400802010802080360016b02c4b154020d42202c4b1002100063010832107101431094161d86008402,0x20b0401b000d6817f5fd765d8010800d683ff1ffe3b0ec300420f8d63b03e8b0100f5812094050c8160f81e0a01fb03e1a82a1b00a18822128016b03c0fa040,0x4140441091a20b4416870d420216b422108425285568835089ad085a16b42821088ca14a245a50c4256b441091a8120406b416036cd05ad6b5816003f6f8020,0x84000d681735e56a57c0b582a0baeabb800d6811f1fd034294304c639822028e232810358c2d6842d6854456441fa041f07ff106412b4a193441f37c1c3428,0x1755dc006b40660d8537c7f180a31941107d851fd911941f1ac606b4180370d02a6ac82e8b8100f833304e60fe00af8040f600807fff04b250167207d5e0795f,0x35688256c43169420235a4001ad018a5302e86010060186280ac2818405be0102440201ffb012618a0f95869018cf03d6f80a5001ad018ab32ecbb816b0540c,0x2d684c52982810501104256942d105a1c342d684c529842109a10b42d684c4290a6f97e5694212b7e5f97ff10641a20411064d284ad9070df07cd104a5089b5,0x32b5fcf95956c5b1793b8f971cae29dc771dc771dd93a1c83c9d2395c53c9df3f9de3e5df389c23e5c52ba0581e192e605816058160b7420e8b8b08c0ae0b5a1,0xa028640107c0f070010040064400940508020080a50016b02cab12c4b154020d422000210006301723c947f1fc7101431094000841f1ac67c94e7ce4f929727,0x12094050c80c0f81e0e4052800d681655e57f5fc01082a0606a1c800d680b91e4a3f8fe300420880a1884a0f8d630673928019c83252e640fa0404029910241,0x32d6e4006b4192973906400fe580094050802008320fa32040259]) (hintWords 1024 51 [0x30b09a940842109b0ac2427098261a82709c6a098261a86a1a8260982609c2608421084210842109821098210901f0901f0930807f07092b9090240902c0b2dd,0x21084212b027c4dbc09f12b3abaab027a568c08711c401fc3f0ec342709c1f08421086deb6ad994c6a1a82709e391a86a1a9ff07f0c1a81f098260982609826,0x260982109824c6f1a79c6a4fd181f2cfaeead46296a37191f31807f174611807c2fb9ae51f07c92d184623a8520007f16c541f0871408518084214fc2108421,0x2b0ac2b0ac2b0af150ac6a1a82b0aca7b42bcaba9807c1f9502c93e4107c1f0901fc781fc741f5001f75db81a86a1b06c07c1f5c06a5342107f1c07e9707c6a,0x1b91a82c1a8290a4cc330ccc58ccc306a1a8ccc902cc8c298ff2284c1f07c6a3302c0b02c0b3210b2990b02cc802cc7d175024207c2c0b02b0b02c0ac6a0ad17,0x29b0b01f0b01f0b02c0b06a0ac2b07c1f1a82b0932ccaf2a04a7407c21ca42c2a0290b2d1af6afa6b280b327c9b250a42c0b24c0a64490e158041f07c2c760cc,0x1f0481204b35cd333cca3fcc7301b412090240481207c1f07c12a141f0901fcbc1f0481fc1b0507c2404b2e07c2409024048e43901f07c2107f2d07d710b02c,0x240901204a9c04a8e09024cd8240481fbceefbb824090240901204a4504a1680b25c7c240906d090241b412049781b46d1b7171b70dc25721b54f1b42409012,0x250964685e0307f27c801fce73860425394e507f18c3f0a5cd500902509024b4abe090240901f09025cdc240902c0942c093260b0216f1d96eb0e0481209024,0x8ac648ac408a0b08a0912f0902450424090240b0240b0240902407c2407d4109308cfc21cf825cf73cafab00969da3c2409024cd8250941fbeef7bdb3bcea4d,0x4c1304c1306e1b86e132850b82e04b00c0c8b11dbf04f02c06860482e0b847338ce0912f090240912f4bc1f0bafebf42c4bc2c0902c8102cca02c07d2f2288a,0x1da7044c1304c1304c1308b1304c1304c7004c1306e1306e1306e1306e1306e1304cc0c6e1329ea142e0bb02c04491b86e124491b86e1244912449124491244c,0x240f43d054200f41204812048120481204812090240581204b06c142e0b82e0b82e0b97404c12d041305b044e8a2289392893a4e7404344707c12920d134648,0xc20134f02e0f43d0f4130f43d0f70711c470f43d0f43d04812090120493e])) n42_cfg n42_l7 n42_len7 rfl (by decide +kernel)
def n42_d8 : List (List Nat) := ((n42_d8_0 ++ n42_d8_1) ++ (n42_d8_2 ++ (n42_d8_3 ++ n42_d8_4)))
theorem n42_l8 : LevelN true n42_T 8 n42_d8 := (LevelN_append (LevelN_append n42_l8_0 n42_l8_1) (LevelN_append n42_l8_2 (LevelN_append n42_l8_3 n42_l8_4)))
def n42_x8 := toC16 n42_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len8 : 295 = n42_d8.length := by decide +kernel
def n42_d9 := [[EP,GM,HJ,IG,KT,LD,MJ],[DO,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,JS,KT,LD,MJ],[DT,EP,GM,IG,KT,LD,MJ],[DX,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LT,MJ],[GM,IG,KT,LD,LT,MJ],[O,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,MJ,MN],[DZ,EP,GM,IG,KT,LD,MJ],[EP,FL,GM,IG,KT,LD,MJ],[EP,GM,IG,KE,KT,LD,MJ],[AY,EP,GM,IG,KT,LD,MJ],[CP,EP,GM,IG,KT,LD,MJ],[EP,FZ,GM,IG,KT,LD,MJ],[CY,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,LZ,MJ],[Q,EP,GM,IG,KT,LD,MJ],[EP,GJ,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,MJ,MO],[B,EP,GM,IG,KT,LD,MJ],[DA,EP,GM,IG,KT,LD,MJ],[EP,GM,HP,IG,KT,LD,MJ],[BK,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,MF,MJ],[S,EP,GM,IG,KT,LD,MJ],[EP,GM,HY,IG,KT,LD,MJ],[EP,GM,HY,IG,KT,LD],[EP,GM,IG,KT,LD,MJ,MP],[D,EP,GM,IG,KT,LD,MJ],[D,EP,GM,IG,KT,LD],[BY,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KM,KT,LD,MJ],[G,EP,GM,IG,KT,LD,MJ],[EP,GM,IG,KT,LD,MJ,MQ],[X,EP,GM,IG,KT,LD,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l9 : LevelN true n42_T 9 n42_d9 :=
  levelStep_fast (nl := 295) (nx := n42_x8) (hintZip n42_h 3811 (hintWords 32 102 [0x3ff88ae847ef1ffe22f8bf48dd148dd148d2348d2348fe948fe948fc548fc54aa117a47ff8d2b4afe94a8abf152958a2288d2348c6358d6358d69f8d234ad3f5,0x9ffd508fde3ffc7f5fd7fffd495ffe3f45e288fe3f8c7f1ac7f5fc6b1fd69fad23fafd178dd1f8d23f8fe348febf8febf8febf8febf8fff5a523f8fe3f422f1,0x23fc7e3fc0be847ff1ffe22c0b1ff884847e3ffc45817e82fc691f884210a3f47e288fe3f8c62c8b3ff8fe3f17fe488a2cfc7f1fa11f8fff127d08ffe3ffc49f,0x3e427e288a23f8fe318b22cffc9f8fc9f8b23f67d178dd1f8d23f8fe348fd9f8fd9f8ffe4fb291a33f1ffe3f8fe38423f1ffe3f8feff45e3fffd148fe3f8d23f,0x3d1f47fefc7dfffbfeffa3e8fbf1f47feffaf1bfbf1a7bf1ffa91fffdff7e3ff7e3ff5234f7e3fffbf1fc7e847e3ffc49f423ff8fff127c9ffa11f8fff1fffff,0xbf948a5953f4fd084ffe3f2fe3f2d285a17fff969f2fe3f2fe3f2fe3f2fe3f2fe342d23f2fe3f8f91effbfe893e847ff1ffe24f7bff423f1ffe3ff7bff213f1,0x3ffffffffd3fffd3ffffe9fa7e9fa7e94a529fa7e9fa7fe5bcae5fc8b22cbff2fd08ffe5f2fcbf94be52fe44fa11fffe5f2fcbf97e45f9644f93f4423f497cb4,0x23f27e24bc671fcff4fd3ffffe9ffd3fffffffa7ff4fffffa7e9fa5294a7e9fa7e9fffffffffffffffffffffa53fffffffa7e9fffffffffffffe9fffff4fffff,0x23ffa3f1a46f1a47f1fc7f6bc7f1fdac845a3ffc7f7f92f1bc7f7f9097423f78fff125adfa5ef1a46f7ba1178fff1bdad7b9097bfe378fd1ffa23f8fe318da33,0x3f1fa11f8fff127d08ffe3ffc49f27ee845e3ffc6ffffee427fff45e3f447f1fc6319c671244919c67ffa291fc7f1a47f3fc7f3fc7e4fc7e4fc7f3a4693fc7f7,0x3ffa0bf717fe2f8a82f8be2b8ae2fd3e2a0be2fd05f17e82f8af7b8bffa0bfff8a94f8bfff8bffa505ff8bffbfe9fffff4ffffff885fffc5f17ffff8be2ffff1,0x3f7a5295a1295a1295fe295fe057b8bf71104416058a7c55a569565495c5694a5695a0bf4112a4a9295a12a4a92bfa7eb4ad2bfa7ea4a8ab5ad6bfa5e9fbfff4,0x2e2b898220b02ffe82a0be22308c27c9f2108c2308211082133fffffe2fdffff8a84f8be4a0bf8f8bf8f8a9417fe2f93e2f93e261184c5f1723184a57f7a5295,0x2b4ad2b4fd054ad057adeb4a5694afebfafea2afeb5a56b7a52b7a52b4a52b4a52bfa52bfa52bfa0a94afeb4afeb4ab08c262f8f918c20bf717fe220882c0b02,0x294a7e9fffef7bdfffa53ffffe94a529ffffffffffffffffbfe9fffff4ffffffffffffe9fa7ffffffffffe94a53f7fde94a5057b8bf71505417c5fad2b4ad294,0x2b7ad295a52bfafebfa8abfad695ade94ade94ad294ad294afe94f8a95f8a95a52bfad2bfad2bfa5e9fffff4ffe9ffdefffd3ffa7ffffd2f4bd3f4fd294a7fff,0x2f4a52b4ad0b4a5295a57f4a5455f8be5f97e5a1685f94b42d0a5f97e5f97e5f97e5a5294fffffa529415ee2fdc541505f17eb4ad2b4a52b4fd294ad29515457,0xbf2fcbf2d27f2d27f2d285a53e5a53e5a33e5a33e5a52942fcb42fcb42de742de6599674a17f39dff4a1685fd2852d05798bf7f8a85a17e2114ac17c5fa5675,0x2f7bfeffa7ffffd3fffffffffff7a5e9ffdfffbdfff2ccb3fce7fa7ca5a519f9b3ff614ac67d9fa5273fd294a50b4a5294a7e94a319fa7cbf29685a14bf2fcbf,0x11447d0842108a5688aa2a8aa2a8aa2a8ade97a7effbd3ffa5ef7bfef4ffe9fffff4a5ef7a529fa5e94a7e97a5e97a5294a7ef7bd297bffffffef7bfef7bfef7,0x11fb5d1fbfd1fbdd17bdfe8ba3e8fa2974533445114ce508cfed44511fb5908b5a76cfc544511f10ae847ee298b22b0bf4a5695a22f4a5675cd6d5a545517d14,0x295f8a95a52bffd2b4afff4ad2b942336422d69db37ba11fbe673cfed6fde94a22f7cce79a5ad7a5e974210847e7f4651644d1344d1344e944533f47f3447edf,0x3f8fe3fffffffa5294fdff7a529415ee2fdc541505f17ef4a52b4a5694a5695a569515457adeb4a5694afebfafea2afeb5a56b7a5294a5694a57f4a57f4a57e2,0x3e2fffffc7f1ffe3f8ffff8fff1fffff8fe3ffc7f1ffe3f8bfef8ffe98ffff8a7fffc7ff8fffffffffffe31ffe31fa7ff8a63ffffffffffffffff8c7ff8c7fff,0x8c613e2ffc5ffffe22089ffe3e2fe05f17c4c1105817c421088c2309f27c842308c208442084cfffffb8bf7fffe2a13e2f9282fff1ff8be2a0a82f8be4f8be4,0x3f8f97e5ffff8214a4f8bf317ffffd282a0be5a7c82c0b0298bf417cb42fc4229482c0be21085f2fcbf2fcbf2fcbf2fcbfffca5f97e5f97e5f97e561184c7f1f,0x273f90a5253f4fd084ffcbf297e5f94bf2fcbf2fcbf2fcbf25cb727cbff97e4f97e4f969427c942d09f2fcbf2fcbf2fcbfbfe772ffff997e4f949ff97139ffff,0x2ffbfeffbfef7fdff7ffff7fdff4bfff4bfffffffffbffffffffffffffffffffffffffffffffffffffffdfe52149f9cfe42949f27e64fffffa7c9f2d084f93f4,0x3ffffffffffffffffffffffffffffffffffffffffffffffffdff7ffffffdffffffffffffffdff7bfefffffffffffffffffffff4ffffffffffa7ffffffffffef7,0x2e8bfee220b22b0b1417d1445c42422e260b22b0ae21085f47d1747d0842108f93e8ca2c8620482204867fffffffffffffffffffffffffffffffffffffffffff,0x2ff47d1747d08fcfe8ca2c89a2689a2689dee8a66e8fe688fdbe8fdae8fdef7bd114bdd1f45d1f47d1fbdd1fcd117453394233fb5d1f47ed6422d665b37f8ae2,0x3f7ffff7fdffffffffffffffffffffff7ffeffbffffbffffbdef7fdffffe6e8ba3f9fdae8fa3f6b4ed9bfef747effbe673cfed6fdef745d17be673cded6bdef7,0x44f8b02fe05715c4c1105817c421088c2309f27c842308c27c42f9082133ffffe84f8be4a0bf8f8bf8f8af717c541505f17c9f17c9f17ffffffffffffffdff7,0x3f7b7ff6b7ffffffffb5bffffedfb7ff7b5af7fdfffb5bf4bfed4b7ff7fdfffb5bfffffffffed6fffffb7edffffffffff7fb08c262f8f918c25ff7b8bff17c9f,0x2e845f339e7f6b7ef7bdd084211f9fd194591344d1344d13ffd14cdd1fcd11fbdbf7ba3f7ba2f7a2297ba3e8ba3e8fa3f6b7ff6bdbffb5bf6ffff6a5bfffda9f,0xbf632e847effc97e5cb2d6fd29f2d0b7fd108be4a5cd2d6bd18cbfcbf2dcbf2fcbf297e5f94bf2fcbf2fcbf2fcb94233ffdbe8bdad3b66f7423f7cce79fdadf,0x29fa7e8c67fe5f94bf2fca5f97e5f97e5f97e5a5337b97f9f97f9f97f9f97f9f97f9a1699f97e5f97e5f969445fe5b9688bd33fb5cbf2fed6422d62973f65cb7,0x17a66e5a67f9cff252e59fce7ffc94b967d9fa6737c94b9]) (hintWords 1024 51 [0x3d13c345404f13d4f13c1505420080150801505415538201394d530160582052c1d52820054150f43d0dc3d0f5490f43d0dd4805947519450f43d5114305415,0x20578205755c0815b080200581656959561570f43d0541513c3d0f44f0744f05420054200801508015054150f43d0d1560f43d5555454c3d0f4345484f5443d,0x160f43d1c5670f43d599655903d0f47158c4f13c3d0f44f1c47113c4f13c1508015054200542005562080205856005816080150544f080150803d0f55f0f43d,0x15054201dc770542005420054200543d0f4160f56d5b16b0f43d0584f13c3d0f4160584f13c150801605816054200556a0802005c1605569081680804f08016,0x1705d7905c171dc7705d785dc2013c7705d765d4205d0150547705c160801605c1705d735c9715c0200816f05d6e1dc1713c4e13c7713c4f080150801505415,0x1761584054150541505c1505415364d90541505415054150542060c206081705c15054151dc171dc171dc201dc1705c171dc17605805fd7e5f57c5ec200817a,0x156543d0f416059940f43d64d926459063c3d0f58e0f43d054150541505420054200541705cd905cd905c173658d6318b629896201705c17364d905d87618d9,0x5053c4f50c500804f05420054500f43d3b81f0f43d6719b07c3d0f4ee6683d0f4ee3b84f13c1505415054200541508199660160582065c206582013c2005415,0x1b1075a56c020054156bc19065ae234196b5ac6adaa065a96a1a7065a6075a5691a36884e685a067c16064166799d0741d13c50141841417513c4f064191404f,0x15164f43d1c13d1c00744f3d04f13dbf0593e054206f9bd6f1bb6e81d075855d9b96e01d0741d6dc1d0741d075b66d41d0581d4f81d0541d0801d6d1b3059b2,0x1705c16058166e9a672dca725c81381705c1771dc6075c5711c3679c2058160584f1645905c5905c4f058160581613c5913c595404f510590804f054590804f,0x1d5751d34741705da70f43d080150f43d0f43d0f43d058160581674816058160581613c4f059d1740150801705816058160581673dce735cc05c170581605816,0x60181861817713c4f4350d1804f1804f181511802005460054604801705dd9761d748017758176a03d0f43d0f43d0f43d0f44e1384e1381d1384e1391d05817,0x1ed7b015055eb081ea7a5e861d78139e779816059e5075e4054200541678de2785e077c200550d4349a435de775dc76d0d435da7590d1381643416435c9075a3,0x1ef7a1df7681705c1705c16059c06a5f47cd9e7c99a1998e1981705c6605c171981605963198207c4150801519952199481990f43df043def13d0f13c4f7b816,0x205812038081705c167d41605a0107415080200541705c1705c16058160581705a007fdfe7f5fc7edfa05c177d416058167e5f87ddf605c1705c17059f505816,0x21885e168561484e1205ddc0761105c3d0f420054200541705d7905d6e0f43d0f43d0f43d058168420f83a0d8320b82816058167d5e976c1605c178260881e06,0x178493305ddd4cc176a83d0f41705c3d0f43d0f43d0f62488c17848170581605e221381508020056218821f87a1d8701786e1205c17058170581705a1a86417,0x1ab8c22f68c1f66c1f0842163c2108424620215f1710856b04812085640842155c210842007c158b8150862d8b0208ac1508553084214cc178aa298a22789a25,0x24048248e01f8ee3a8e42489e25856130920c82812049fc7e9428e01f05e370922307e368d6348cc1f8ca3105812058127dc1f7c1ea781de75c2404812731bb,0x12049cd705bc6c5ac91e4691644091890857d5c8215b0120482159421085580842190e42086419002155021524218fc1f0923e0901f048128f41204a3c07c12,0x13f054200554193c1605a4e50a3907420054156297e04824048240922889a16850248360b048127f5fb934249324b928249241204a485063b8e824761d5091d2,0x13739bd6b42e6302f601730bd6d04c130bd660bd590bd550bc2f0ba579581304d408ee3a0be550be540b81304e5394a3b8ea0e7f99c0bc2f62d7f9465005816,0x1671c15f1c1561c07007e528e01f8aa188420073d8d604ea3a9404fe3807e2196a590581680a580741508020054130b8130b82e8a6170ba0f04c137fdd90b813,0x16058160581605c1f05c1f0581f94e3c07c1705c1705c1605a0207e5d971f707c1705c1605a5b7241f6f9ae07c7005c171c01705c70058160801f0542005470,0x200801505c1605817986608f81786c1713847080150543d0f41705c3d0f43d0f43d0f416058168f416058160581705c160581705a5f978150801507c1f05816,0x13d07e548fc1f4f4174f4176bc3d0f41705c3d0f43d0f43d0f4170581605e648866388e6213815])) n42_cfg n42_l8 n42_len8 rfl (by decide +kernel)
def n42_x9 := toC16 n42_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len9 : 36 = n42_d9.length := by decide +kernel
def n42_d10 := [[EP,GM,IG,KT,LD,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l10 : LevelN true n42_T 10 n42_d10 :=
  levelStep_fast (nl := 36) (nx := n42_x9) (hintWords 512 56 [0xb05c2c17aed72b75aacd602f57ab05eaa160b552a752a8d402f4fa705e9a160b532974aa4d228e15a30542f450ad128615a10582c15a085680159f8567c15,0xb085ec0170b57c2d5e]) n42_cfg n42_l9 n42_len9 rfl (by decide +kernel)
def n42_x10 := toC16 n42_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len10 : 1 = n42_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 11 :=
  lowSearch n42_B n42_l10 (by decide +kernel)

def raw : Nat := 13839503428054621115
def wit : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [14, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n42_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n42_B n42_L h hlt
end PEqualNP.Outside.V_meta_127877__k13
theorem PEqualNP.Outside.V_meta_127877__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13839503428054621115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13839503428054621115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127877__k13.upper, PEqualNP.Outside.V_meta_127877__k13.lower⟩
