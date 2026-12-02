import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128057__k13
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


def w0 : Nat := 0xaaaaaaaa

def w1 : Nat := 0xf0f0f0f0

def w2 : Nat := 0xff00ff00

def w3 : Nat := 0xffff0000

def w4 : Nat := 0xf000f000f00

def w5 : Nat := 0x303030303030

def w6 : Nat := 0x330033000000

def w7 : Nat := 0x330033003300

def w8 : Nat := 0x333333330000

def w9 : Nat := 0x550055005500

def w10 : Nat := 0x5500ff00ff00

def w11 : Nat := 0x555555550000

def w12 : Nat := 0x888800008888

def w13 : Nat := 0xaa00aa00aa00

def w14 : Nat := 0xaa00ff00ff00

def w15 : Nat := 0xaaaa0000aaaa

def w16 : Nat := 0xaaaaaaaa0000

def w17 : Nat := 0xaaaaaaaaaaaa

def w18 : Nat := 0xaaaaff00ffaa

def w19 : Nat := 0xc0c0c0c0c0c0

def w20 : Nat := 0xcccc0000cccc

def w21 : Nat := 0xccffccff0000

def w22 : Nat := 0xcf00cf00cf00

def w23 : Nat := 0xcfffcfff0000

def w24 : Nat := 0xf000f000f000

def w25 : Nat := 0xf0f0f0f0f0f0

def w26 : Nat := 0xff000000ff00

def w27 : Nat := 0xff00ff000000

def w28 : Nat := 0xff00ff00ff00

def w29 : Nat := 0xffffffff0000

def w30 : Nat := 0xc000c000c000c

def w31 : Nat := 0x3c003c003c003c

def w32 : Nat := 0x88008800880088

def w33 : Nat := 0xaa00aa00aa00aa

def w34 : Nat := 0xaa00aaaaaaaaaa

def w35 : Nat := 0xc000c000c000c0

def w36 : Nat := 0xcc00cc00cc00cc

def w37 : Nat := 0xee00ee00ee00ee

def w38 : Nat := 0xf000f000f000f0

def w39 : Nat := 0xfa00fa00fa00fa

def w40 : Nat := 0xfc00fc00fc00fc

def w41 : Nat := 0xff0000ffff0000

def w42 : Nat := 0xff00aaffffaaaa

def w43 : Nat := 0x202020202020202

def w44 : Nat := 0x2aa02aa02aa02aa

def w45 : Nat := 0x2ce02ce02ce02ce

def w46 : Nat := 0x2ea02ea02ea02ea

def w47 : Nat := 0x550055005500550

def w48 : Nat := 0x808080808080808

def w49 : Nat := 0xa0a0a0a0a0a0a0a

def w50 : Nat := 0xaa00aa00aa00aa0

def w51 : Nat := 0xaaa0aaa0aaa0aaa

def w52 : Nat := 0xace0ace0ace0ace

def w53 : Nat := 0xbb00bb00bb00bb0

def w54 : Nat := 0xc0c0c0c0c0c0c0c

def w55 : Nat := 0xcc00cc00cc00cc0

def w56 : Nat := 0xccc0ccc0ccc0ccc

def w57 : Nat := 0xcfc0cfc0cfc0cfc

def w58 : Nat := 0xdd00dd00dd00dd0

def w59 : Nat := 0xe0e0e0e0e0e0e0e

def w60 : Nat := 0xee00ee00ee00ee0

def w61 : Nat := 0xeea0eea0eea0eea

def w62 : Nat := 0xeec0eec0eec0eec

def w63 : Nat := 0xeee0eee0eee0eee

def w64 : Nat := 0xf000f000f000f00

def w65 : Nat := 0xff00ff00ff00ff0

def w66 : Nat := 0x2222222222222222

def w67 : Nat := 0x2222aaaa2222aaaa

def w68 : Nat := 0x222a222a222a222a

def w69 : Nat := 0x22aa22aa22aa22aa

def w70 : Nat := 0x28fc28fc28fc28fc

def w71 : Nat := 0x2a2a2a2a2a2a2a2a

def w72 : Nat := 0x2ff22ff22ff22ff2

def w73 : Nat := 0x3000300030003000

def w74 : Nat := 0x3030303030303030

def w75 : Nat := 0x3232323232323232

def w76 : Nat := 0x3300330033000000

def w77 : Nat := 0x3300330033003300

def w78 : Nat := 0x3b0a3b0a3b0a3b0a

def w79 : Nat := 0x3bb03bb03bb03bb0

def w80 : Nat := 0x3c3c3c3c3c3c3c3c

def w81 : Nat := 0x3f003f003f003f00

def w82 : Nat := 0x3f2a3f2a3f2a3f2a

def w83 : Nat := 0x4444444444444444

def w84 : Nat := 0x444c444c444c444c

def w85 : Nat := 0x44c444c444c444c4

def w86 : Nat := 0x44cc44cc44cc44cc

def w87 : Nat := 0x4554455445544554

def w88 : Nat := 0x4c4c4c4c4c4c4c4c

def w89 : Nat := 0x4ff44ff44ff44ff4

def w90 : Nat := 0x5050505050505050

def w91 : Nat := 0x50d050d050d050d0

def w92 : Nat := 0x50f050f050f050f0

def w93 : Nat := 0x5454545454545454

def w94 : Nat := 0x54fc54fc54fc54fc

def w95 : Nat := 0x5500000055000000

def w96 : Nat := 0x55000000ff00ff00

def w97 : Nat := 0x5500550055000000

def w98 : Nat := 0x5500550055005500

def w99 : Nat := 0x55005500ff00ff00

def w100 : Nat := 0x5500ff005500ff00

def w101 : Nat := 0x5500ff00ff00ff00

def w102 : Nat := 0x5550555055505550

def w103 : Nat := 0x5555000000000000

def w104 : Nat := 0x5555000055550000

def w105 : Nat := 0x55550000f5f5f0f0

def w106 : Nat := 0x55550000ff55ff00

def w107 : Nat := 0x55550000ffff0000

def w108 : Nat := 0x55550000ffffaaaa

def w109 : Nat := 0x5555555555550000

def w110 : Nat := 0x55ff000055ff0000

def w111 : Nat := 0x5700570057005700

def w112 : Nat := 0x5f005f005f005f00

def w113 : Nat := 0x5f5f00005f5f0000

def w114 : Nat := 0x6666666666666666

def w115 : Nat := 0x7700770077007700

def w116 : Nat := 0x7770777077707770

def w117 : Nat := 0x7777000077770000

def w118 : Nat := 0x8080808080808080

def w119 : Nat := 0x8282828282828282

def w120 : Nat := 0x82aa82aa82aa82aa

def w121 : Nat := 0x8888888888888888

def w122 : Nat := 0x88aa88aa88aa88aa

def w123 : Nat := 0x88f888f888f888f8

def w124 : Nat := 0x8a8a8a8a8a8a8a8a

def w125 : Nat := 0x8aa88aa88aa88aa8

def w126 : Nat := 0x9898989898989898

def w127 : Nat := 0xa00aa00aa00aa00a

def w128 : Nat := 0xa0a0a0a0a0a0a0a0

def w129 : Nat := 0xa0aaa0aaa0aaa0aa

def w130 : Nat := 0xa0eca0eca0eca0ec

def w131 : Nat := 0xa22aa22aa22aa22a

def w132 : Nat := 0xa2a2a2a2a2a2a2a2

def w133 : Nat := 0xa8a8a8a8a8a8a8a8

def w134 : Nat := 0xaa000000aa000000

def w135 : Nat := 0xaa000000ff00ff00

def w136 : Nat := 0xaa00aa00aa000000

def w137 : Nat := 0xaa00aa00aa00aa00

def w138 : Nat := 0xaa00aa00ff00ff00

def w139 : Nat := 0xaa22aa22aa22aa22

def w140 : Nat := 0xaa88aa88aa88aa88

def w141 : Nat := 0xaaa0aaa0aaa0aaa0

def w142 : Nat := 0xaaaa000000000000

def w143 : Nat := 0xaaaa0000aaaa0000

def w144 : Nat := 0xaaaa0000aaaaaaaa

def w145 : Nat := 0xaaaa0000fafaf0f0

def w146 : Nat := 0xaaaa0000ffaaff00

def w147 : Nat := 0xaaaa0000ffff0000

def w148 : Nat := 0xaaaa00aa00aaaaaa

def w149 : Nat := 0xaaaa00aaaaaa00aa

def w150 : Nat := 0xaaaa0a0aaaaa0a0a

def w151 : Nat := 0xaaaa2222aaaa2222

def w152 : Nat := 0xaaaaaaaa00000000

def w153 : Nat := 0xaaaaaaaaaaaa0000

def w154 : Nat := 0xaaaaaaaaaaaaaaaa

def w155 : Nat := 0xaaaaaaaafafafafa

def w156 : Nat := 0xaaaaaaaaffaaffaa

def w157 : Nat := 0xaaaaaaaaffffaaaa

def w158 : Nat := 0xaaaaffaaaaaaffaa

def w159 : Nat := 0xaaaaffaaffaaaaaa

def w160 : Nat := 0xaaaaffff00000000

def w161 : Nat := 0xaaff0000aaff0000

def w162 : Nat := 0xaeaeaeaeaeaeaeae

def w163 : Nat := 0xaeeaaeeaaeeaaeea

def w164 : Nat := 0xafaf0000afaf0000

def w165 : Nat := 0xaffaaffaaffaaffa

def w166 : Nat := 0xb0b0b0b0b0b0b0b0

def w167 : Nat := 0xc000c000c000c000

def w168 : Nat := 0xc00cc00cc00cc00c

def w169 : Nat := 0xc0c0c0c0c0c0c0c0

def w170 : Nat := 0xc0ccc0ccc0ccc0cc

def w171 : Nat := 0xc0eac0eac0eac0ea

def w172 : Nat := 0xc0f0c0f0c0f0c0f0

def w173 : Nat := 0xc0fcc0fcc0fcc0fc

def w174 : Nat := 0xc2eac2eac2eac2ea

def w175 : Nat := 0xc300c300c300c300

def w176 : Nat := 0xc382c382c382c382

def w177 : Nat := 0xc444c444c444c444

def w178 : Nat := 0xc4c4c4c4c4c4c4c4

def w179 : Nat := 0xc88cc88cc88cc88c

def w180 : Nat := 0xc8c8c8c8c8c8c8c8

def w181 : Nat := 0xcc00cc00cc00cc00

def w182 : Nat := 0xcc44cc44cc44cc44

def w183 : Nat := 0xccc0ccc0ccc0ccc0

def w184 : Nat := 0xcccc4444cccc4444

def w185 : Nat := 0xcccccccccccccccc

def w186 : Nat := 0xcceecceecceeccee

def w187 : Nat := 0xccf0ccf0ccf0ccf0

def w188 : Nat := 0xccfcccfcccfcccfc

def w189 : Nat := 0xcddccddccddccddc

def w190 : Nat := 0xceeaceeaceeaceea

def w191 : Nat := 0xceeeceeeceeeceee

def w192 : Nat := 0xcf00cf00cf00cf00

def w193 : Nat := 0xcfcccfcccfcccfcc

def w194 : Nat := 0xcffccffccffccffc

def w195 : Nat := 0xcfffcfffcfff0000

def w196 : Nat := 0xd0d0d0d0d0d0d0d0

def w197 : Nat := 0xd500d500d500d500

def w198 : Nat := 0xdcdcdcdcdcdcdcdc

def w199 : Nat := 0xdd00dd00dd00dd00

def w200 : Nat := 0xddd0ddd0ddd0ddd0

def w201 : Nat := 0xe0e0e0e0e0e0e0e0

def w202 : Nat := 0xeac0eac0eac0eac0

def w203 : Nat := 0xeaeaeaeaeaeaeaea

def w204 : Nat := 0xecececececececec

def w205 : Nat := 0xeceeeceeeceeecee

def w206 : Nat := 0xeeeaeeeaeeeaeeea

def w207 : Nat := 0xeeeceeeceeeceeec

def w208 : Nat := 0xeeeeeeeeeeeeeeee

def w209 : Nat := 0xf000f000f000f000

def w210 : Nat := 0xf030f030f030f030

def w211 : Nat := 0xf0c0f0c0f0c0f0c0

def w212 : Nat := 0xf0f00000f0f00000

def w213 : Nat := 0xf0f030003000f0f0

def w214 : Nat := 0xf0f0f0f000000000

def w215 : Nat := 0xf0f0f0f0f0f0f0f0

def w216 : Nat := 0xf0f8f0f8f0f8f0f8

def w217 : Nat := 0xf0faf0faf0faf0fa

def w218 : Nat := 0xf0fcf0fcf0fcf0fc

def w219 : Nat := 0xf2f2f2f2f2f2f2f2

def w220 : Nat := 0xf300f300f300f300

def w221 : Nat := 0xf330f330f330f330

def w222 : Nat := 0xf3f0f3f0f3f0f3f0

def w223 : Nat := 0xf500f500f500f500

def w224 : Nat := 0xf550f550f550f550

def w225 : Nat := 0xf5c4f5c4f5c4f5c4

def w226 : Nat := 0xf5ccf5ccf5ccf5cc

def w227 : Nat := 0xf888f888f888f888

def w228 : Nat := 0xf8f8f8f8f8f8f8f8

def w229 : Nat := 0xfaa0faa0faa0faa0

def w230 : Nat := 0xfaaafaaafaaafaaa

def w231 : Nat := 0xfaf0faf0faf0faf0

def w232 : Nat := 0xfaf2faf2faf2faf2

def w233 : Nat := 0xfafafafafafafafa

def w234 : Nat := 0xfc00fc00fc00fc00

def w235 : Nat := 0xfc54fc54fc54fc54

def w236 : Nat := 0xfcc0fcc0fcc0fcc0

def w237 : Nat := 0xfcccfcccfcccfccc

def w238 : Nat := 0xfcfcfcfcfcfcfcfc

def w239 : Nat := 0xfe2afe2afe2afe2a

def w240 : Nat := 0xfeaafeaafeaafeaa

def w241 : Nat := 0xfefefefefefefefe

def w242 : Nat := 0xff00000000000000

def w243 : Nat := 0xff0000000000ff00

def w244 : Nat := 0xff000000ff000000

def w245 : Nat := 0xff000000ff00ff00

def w246 : Nat := 0xff000000ffaaaaaa

def w247 : Nat := 0xff000f000f000f00

def w248 : Nat := 0xff00550055005500

def w249 : Nat := 0xff005500ff005500

def w250 : Nat := 0xff00aa00aa00aa00

def w251 : Nat := 0xff00aa00ff00aa00

def w252 : Nat := 0xff00cc00cc00cc00

def w253 : Nat := 0xff00cc00cc00ff00

def w254 : Nat := 0xff00f000f000f000

def w255 : Nat := 0xff00ff0000000000

def w256 : Nat := 0xff00ff00aa00aa00

def w257 : Nat := 0xff00ff00ff000000

def w258 : Nat := 0xff00ff00ff00ff00

def w259 : Nat := 0xff0aff0aff0aff0a

def w260 : Nat := 0xff0cff0cff0cff0c

def w261 : Nat := 0xff14ff14ff14ff14

def w262 : Nat := 0xff22ff22ff22ff22

def w263 : Nat := 0xff2aff2aff2aff2a

def w264 : Nat := 0xff3cff3cff3cff3c

def w265 : Nat := 0xff54ff54ff54ff54

def w266 : Nat := 0xff55555500000000

def w267 : Nat := 0xff555555ff000000

def w268 : Nat := 0xff66ff66ff66ff66

def w269 : Nat := 0xff88ff88ff88ff88

def w270 : Nat := 0xffa0ffa0ffa0ffa0

def w271 : Nat := 0xffa8ffa8ffa8ffa8

def w272 : Nat := 0xffaaaaaa00000000

def w273 : Nat := 0xffaaaaaaff000000

def w274 : Nat := 0xffaaaaaaffaaaaaa

def w275 : Nat := 0xffaaffaaaaaaaaaa

def w276 : Nat := 0xffaaffaaffaaffaa

def w277 : Nat := 0xffc0ffc0ffc0ffc0

def w278 : Nat := 0xffccffccffccffcc

def w279 : Nat := 0xfff0fff0fff0fff0

def w280 : Nat := 0xfffcfffcfffcfffc

def w281 : Nat := 0xffff000000000000

def w282 : Nat := 0xffff000000ff0000

def w283 : Nat := 0xffff00000f0f0000

def w284 : Nat := 0xffff000055550000

def w285 : Nat := 0xffff0000aaaa0000

def w286 : Nat := 0xffff0000ff00ff00

def w287 : Nat := 0xffff0000ffff0000

def w288 : Nat := 0xffff00ffaaaa00aa

def w289 : Nat := 0xffff0f000f000f00

def w290 : Nat := 0xffff300030003000

def w291 : Nat := 0xffff303030303030

def w292 : Nat := 0xffff330033000000

def w293 : Nat := 0xffff505050505050

def w294 : Nat := 0xffff550055005500

def w295 : Nat := 0xffff555500000000

def w296 : Nat := 0xffff5555aaaa0000

def w297 : Nat := 0xffff8888ffff8888

def w298 : Nat := 0xffffa0a0a0a0a0a0

def w299 : Nat := 0xffffaa00aa00aa00

def w300 : Nat := 0xffffaaaa00000000

def w301 : Nat := 0xffffaaaaaaaaaaaa

def w302 : Nat := 0xffffaaaaffffaaaa

def w303 : Nat := 0xffffcccccccccccc

def w304 : Nat := 0xffffcfcfcfcf0000

def w305 : Nat := 0xfffff000f000f000

def w306 : Nat := 0xfffff0f0f0f0f0f0

def w307 : Nat := 0xffffffff00000000

def w308 : Nat := 0xffffffff55550000

def w309 : Nat := 0xffffffffaaaa0000

def w310 : Nat := 0xffffffffaaaaaaaa

def w311 : Nat := 0xffffffffff000000

def w312 : Nat := 0xffffffffffff0000

def n5_T : Nat := 0x8e8e8e8e8e8e8e8e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x80]
def n5_QM : List Nat := [1,16,32,64]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d3_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0xe8e8e8e8e8e8e8e8
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,32,64,0x80]
def n6_QM : List Nat := [1,2,4,16]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d3_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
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

def n7_T : Nat := 0xe8eee8eee8eee8ee
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,2,3,5,6,7,11,13,14,15],[0,4,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,32,64,0x80,0x800,0x2000,0x4000,0x8000]
def n7_QM : List Nat := [1,16,0x100,0x200,0x400,0x1000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d4_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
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

def n13_T : Nat := 0x80a880a880a880a8
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n13_B n5_B n5_L (by decide +kernel)
def n13_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[3,5,7,15],[0,1,2,4,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,32,0x80,0x8000]
def n13_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d4_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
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

def n14_T : Nat := 0xa880a880a880a880
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n6_B n6_L (by decide +kernel)
def n14_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n14_s0
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [0x80,0x800,0x2000,0x8000]
def n14_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d4_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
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

def n15_T : Nat := 0xa880a8a8a880a8a8
def n15_R : List Nat := [0,1,2,3,4]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,19,27),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n15_B n7_B n7_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,2,3)]),(0,[]),(0,[(0,2,3)]),(0,[(1,2,3)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[3,5,7,11,13,15,23,27,29,31],[0,1,2,4,6,8,9,10,12,14,16,17,18,19,20,21,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,32,0x80,0x800,0x2000,0x8000,0x800000,0x8000000,0x20000000,0x80000000]
def n15_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 4 4 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d5_0 : List (List Nat) := [[w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe5555]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 1 = n15_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 :=
  lowSearch n15_B n15_l5 (by decide +kernel)

def n22_T : Nat := 0x2828282828282828
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,32]
def n22_QM : List Nat := [1,2,4,16,64,0x80]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 63 2 6 64 65 0xfff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d1_0 : List (List Nat) := [[w121,w128],[w49,w66]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l1_0 : LevelN true n22_T 1 n22_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 0) rfl rfl (by decide +kernel)
def n22_d1 : List (List Nat) := n22_d1_0
theorem n22_l1 : LevelN true n22_T 1 n22_d1 := n22_l1_0
def n22_x1 := toC16 n22_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len1 : 2 = n22_d1.length := by decide +kernel
def n22_d2_0 : List (List Nat) := [[w121,w154,w215],[w49,w154,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 2) (nx := n22_x1) (hintWords 2 64 [2]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 2 = n22_d2.length := by decide +kernel
def n22_d3_0 : List (List Nat) := [[w154,w185,w215]]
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

def n23_T : Nat := 0x9898989898989898
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,16,0x80]
def n23_QM : List Nat := [1,2,4,32,64]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 31 3 5 32 0x421 0x7fff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d1_0 : List (List Nat) := [[w75,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l1_0 : LevelN true n23_T 1 n23_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 0) rfl rfl (by decide +kernel)
def n23_d1 : List (List Nat) := n23_d1_0
theorem n23_l1 : LevelN true n23_T 1 n23_d1 := n23_l1_0
def n23_x1 := toC16 n23_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len1 : 1 = n23_d1.length := by decide +kernel
def n23_d2_0 : List (List Nat) := [[w154,w185,w233],[w74,w154,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 1) (nx := n23_x1) (hintWords 2 64 [0]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 2 = n23_d2.length := by decide +kernel
def n23_d3_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 2) (nx := n23_x2) (hintWords 4 32 [0x6c]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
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

def n24_T : Nat := 0x98f898f898f898f8
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[3,4,5,6,7,11,12,15],[0,1,2,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x8000]
def n24_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x2000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d4_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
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

def n26_T : Nat := 0x9888988898889888
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n26_B n23_B n23_L (by decide +kernel)
def n26_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,7,11,12,15],[0,1,2,4,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,0x80,0x800,0x1000,0x8000]
def n26_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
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

def n28_T : Nat := 0x2e2e2e2e2e2e2e2e
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,32]
def n28_QM : List Nat := [1,16,64,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 15 4 4 16 0x1111 0xffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d2_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 1) rfl rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 1 = n28_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 3 :=
  lowSearch n28_B n28_l2 (by decide +kernel)

def n30_T : Nat := 0xaea0aea0aea0aea
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n30_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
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

def n31_T : Nat := 0xacacacacacacacac
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,32,0x80]
def n31_QM : List Nat := [1,2,16,64]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 15 4 4 16 0x1111 0xffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d2_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 1) rfl rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 1 = n31_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 3 :=
  lowSearch n31_B n31_l2 (by decide +kernel)

def n32_T : Nat := 0x1818181818181818
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,16]
def n32_QM : List Nat := [1,2,4,32,64,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 63 2 6 64 65 0xfff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d2_0 : List (List Nat) := [[w121,w208,w215],[w154,w185,w219],[w154,w166,w185],[w154,w204,w215],[w71,w185,w215],[w133,w185,w215],[w75,w154,w215],[w49,w90,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 1) rfl rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 8 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w121,w154,w185,w215],[w154,w185,w208,w215],[w66,w154,w185,w215],[w128,w154,w185,w215],[w154,w185,w215,w233],[w49,w154,w185,w215],[w74,w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 8) (nx := n32_x2) (hintWords 16 16 [0xf76dc3a100]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 7 = n32_d3.length := by decide +kernel
def n32_d4_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 7) (nx := n32_x3) (hintWords 16 16 [0x6cbad5439210]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)

def n33_T : Nat := 0x7a207a207a207a2
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n33_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n33_B n28_B n28_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,3,2],false),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,32,0x80,0x100,0x200,0x400]
def n33_QM : List Nat := [1,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d5_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3206050401033032,0x817132321323]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0x7e7e7e7e7e7e7e7e
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16,32,64]
def n34_QM : List Nat := [1,0x80]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 3 6 2 4 0x555 0xfff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d2_0 : List (List Nat) := [[w121,w208,w215],[w154,w185,w219],[w124,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2_0 : LevelN true n34_T 2 n34_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 1) rfl rfl (by decide +kernel)
def n34_d2 : List (List Nat) := n34_d2_0
theorem n34_l2 : LevelN true n34_T 2 n34_d2 := n34_l2_0
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 3 = n34_d2.length := by decide +kernel
def n34_d3_0 : List (List Nat) := [[w121,w154,w185,w215],[w154,w185,w208,w215],[w49,w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 3) (nx := n34_x2) (hintWords 16 16 [0xb400]) n34_cfg n34_l2 n34_len2 rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 3 = n34_d3.length := by decide +kernel
def n34_d4_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 3) (nx := n34_x3) (hintWords 32 12 [0x8a1497088359420]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)

def n35_T : Nat := 0x78e078e078e078e
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n35_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n35_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n35_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n35_B n5_B n5_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xcccc,3,[3,2,0],true),(0xf0f,5,[0,1,3],false),(0xff,4,[0,1,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(0,0,1)]),(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1),(0,0,1)]),(2,[(0,0,1),(1,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,2,3)]),(2,[(1,0,2)]),(2,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[],[0]],[1,2,3,7,8,9,10],[0,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,0x80,0x100,0x200,0x400]
def n35_QM : List Nat := [1,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 12 12 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d2_0 : List (List Nat) := [[w33,w228,w278],[w121,w215,w268]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l2_0 : LevelN true n35_T 2 n35_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 1) rfl rfl (by decide +kernel)
def n35_d2 : List (List Nat) := n35_d2_0
theorem n35_l2 : LevelN true n35_T 2 n35_d2 := n35_l2_0
def n35_x2 := toC16 n35_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len2 : 2 = n35_d2.length := by decide +kernel
def n35_d3_0 : List (List Nat) := [[w121,w208,w228,w258],[w154,w228,w258,w278],[w33,w185,w228,w258],[w154,w185,w216,w258],[w114,w121,w215,w258],[w37,w121,w215,w258],[w33,w121,w215,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 2) (nx := n35_x2) (hintWords 16 16 [0xcdcc]) n35_cfg n35_l2 n35_len2 rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 7 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w121,w154,w185,w228,w258],[w154,w185,w228,w258],[w154,w185,w215,w258,w269],[w32,w154,w185,w215,w258],[w121,w208,w215,w258],[w121,w154,w215,w258,w278],[w33,w121,w185,w215,w258],[w37,w154,w185,w215,w258],[w154,w185,w215,w258,w262],[w154,w185,w215,w262],[w33,w83,w185,w215,w258],[w33,w154,w185,w215,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 7) (nx := n35_x3) (hintWords 32 12 [0x2b0301bead75183,0x8c9c21064d884c1,0x482448842]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4_1 : List (List Nat) := [[w140,w154,w185,w215,w258],[w139,w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_1 : LevelN true n35_T 4 n35_d4_1 :=
  levelStep_fast (nl := 7) (nx := n35_x3) (hintWords 4 32 [2]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := (n35_d4_0 ++ n35_d4_1)
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := (LevelN_append n35_l4_0 n35_l4_1)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 14 = n35_d4.length := by decide +kernel
def n35_d5_0 : List (List Nat) := [[w121,w154,w185,w215,w258],[w154,w185,w208,w215,w258],[w66,w154,w185,w215,w258],[w154,w185,w215,w258,w276],[w33,w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 14) (nx := n35_x4) (hintWords 64 10 [0x340303041082,0x9008110f3840c3,0x604400127c0001,0x43042041041402,0x41002053044047,0x825540820c2202,0x902202081042104,0x4104110128105f,0x281043081066944,0x2c39c208f104044,0x442cb5920410cb,0x10b117101]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 5 = n35_d5.length := by decide +kernel
def n35_d6_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 :=
  levelStep_fast (nl := 5) (nx := n35_x5) (hintWords 32 12 [0x241e418c639b9ac,0x20c642568418c63]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len6 : 1 = n35_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 7 :=
  lowSearch n35_B n35_l6 (by decide +kernel)

def n36_T : Nat := 0x2eec2eec2eec2eec
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n36_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n36_B n28_B n28_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,5,[1,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[2,3,5,6,7,9,10,11,13],[0,1,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n36_QM : List Nat := [1,2,16,0x100,0x1000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 8 8 127 9 7 128 0x102040810204081 0x7fffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d5_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x25612c2401200000,0x147e]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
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

def n37_T : Nat := 0x780078007800780
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n32_B n32_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [0x80,0x100,0x200,0x400]
def n37_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d5_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba9876543210]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0x77780e0077780e0
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,5,13),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x55555555,4,[4,1,2,3],false) :=
  mkSlice (w := 0) n38_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaaaaaa,6,[2,3,1,4],false) :=
  mkSlice (w := 1) n38_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0x33333333,4,[4,0,2,3],false) :=
  mkSlice (w := 0) n38_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xcccccccc,6,[2,3,0,4],false) :=
  mkSlice (w := 2) n38_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0xff00ff,6,[2,4,0,1],false) :=
  mkSlice (w := 0) n38_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s6 : SliceProp true n38_R n38_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s7 : SliceProp true n38_R n38_T (0xffff,5,[2,0,1,3],false) :=
  mkSlice (w := 0) n38_B n13_B n13_L (by decide +kernel)
def n38_Z : List SliceD := [(0x55555555,4,[4,1,2,3],false),(0xaaaaaaaa,6,[2,3,1,4],false),(0x33333333,4,[4,0,2,3],false),(0xcccccccc,6,[2,3,0,4],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xff00ff,6,[2,4,0,1],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,5,[2,0,1,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
  · exact n38_s4
  · exact n38_s5
  · exact n38_s6
  · exact n38_s7
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(7,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(3,[]),(6,[]),(5,[]),(4,[]),(4,[(0,0,1)]),(6,[(0,0,1)]),(4,[(0,0,1),(1,2,4)]),(3,[(1,1,2)]),(5,[(0,2,3)]),(3,[(2,1,2)]),(4,[(0,0,1),(2,2,4)]),(1,[(2,1,2),(3,2,3)]),(1,[(1,2,3)]),(4,[(0,0,1),(1,3,4)]),(4,[(0,0,1),(3,3,4)]),(1,[(3,2,3)]),(4,[(0,0,1),(2,0,3)]),(4,[(2,0,3),(0,0,1)]),(3,[(2,2,3)]),(6,[(2,0,3),(0,0,1)]),(4,[(0,1,3),(2,0,4)]),(4,[(0,0,3)]),(3,[(0,2,3)]),(5,[(0,1,2)]),(6,[(0,0,3)]),(4,[(2,1,3),(2,0,4)]),(1,[(2,2,3)]),(4,[(2,0,3)]),(6,[(2,0,3)]),(5,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[0]],[5,6,7,15,16,17,18,20,21,22,24,25,26],[0,1,2,3,4,8,9,10,11,12,13,14,19,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [32,64,0x80,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def n38_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 36 36 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d5_0 : List (List Nat) := [[w154,w185,w215,w269,w287,w297],[w117,w154,w185,w215,w269,w287],[w115,w154,w185,w215,w287,w297],[w115,w117,w154,w185,w215,w287],[w15,w20,w121,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0xc630c44010040]) n38_cfg (LevelN_nil true n38_T 4) rfl rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 5 = n38_d5.length := by decide +kernel
def n38_d6_0 : List (List Nat) := [[w121,w154,w185,w215,w269,w287],[w115,w121,w154,w185,w215,w287],[w121,w154,w185,w215,w258,w287,w297],[w154,w185,w215,w258,w287,w297],[w12,w154,w185,w215,w258,w287],[w117,w121,w154,w185,w215,w258,w287],[w15,w121,w185,w215,w258,w287],[w67,w154,w185,w215,w258,w287],[w15,w154,w184,w185,w215,w258,w287],[w151,w154,w185,w215,w258,w287],[w15,w20,w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 :=
  levelStep_fast (nl := 5) (nx := n38_x5) (hintWords 64 10 [0x2c0300300080000,0x102025024005,0x84342004004100,0x3c014400b2cc08d,0x10002000010382,0x142027026010,0x9a408f3c2005140,0x92080040483000,0xc20820c00c0000,0x2532534d34d30c2,0x800000001c81c8,0x1c7000500240,0x480052514480208,0x80540027942,0x580000186000003,0x4004000b,0x5d7a186586170c0,0x680240080040000,0x800c00c02001c0,0x1569a0c361a0c0,0x80040000001000,0x8002001c07c0240,0x208008000800c0,0x10860800407df,40]) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 11 = n38_d6.length := by decide +kernel
def n38_d7_0 : List (List Nat) := [[w121,w154,w185,w215,w258,w287],[w143,w154,w185,w215,w258,w287],[w15,w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_0 : LevelN true n38_T 7 n38_d7_0 :=
  levelStep_fast (nl := 11) (nx := n38_x6) (hintWords 64 10 [0x24a280041081180,0x1c790b20028a240,0x9e60c020894e1c0,0x1800410410e9a00,0x40041001280042,0x6a00104004b001,0x86182186086282,0x28e1b508618218b,0x2ce28a28a38a2cb,0x60c30010c02ce,0xc30090c30360c3,0xc80c30070c301b,0x16c00400400c3,0x3043040040041,0x79c75c6dc6c30c3,0x6de79b7430c30dc,0x30c30c30c30dd,0xe2c180198a000c3,0x200861240261840,0x10412231c01e2,0x100100104006a,0xc10c1043001001,0x603622623621621,0x8438e18a28630ee,0xe38830e1]) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7 : List (List Nat) := n38_d7_0
theorem n38_l7 : LevelN true n38_T 7 n38_d7 := n38_l7_0
def n38_x7 := toC16 n38_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len7 : 3 = n38_d7.length := by decide +kernel
def n38_d8_0 : List (List Nat) := [[w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_0 : LevelN true n38_T 8 n38_d8_0 :=
  levelStep_fast (nl := 3) (nx := n38_x7) (hintWords 64 10 [0x48049049046064,0x189189066065047,0x2481a91a8187188,0x1c82492492091c7,0x1c8]) n38_cfg n38_l7 n38_len7 rfl (by decide +kernel)
def n38_d8 : List (List Nat) := n38_d8_0
theorem n38_l8 : LevelN true n38_T 8 n38_d8 := n38_l8_0
def n38_x8 := toC16 n38_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len8 : 1 = n38_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 9 :=
  lowSearch n38_B n38_l8 (by decide +kernel)

def n39_T : Nat := 0x6e6e6e6e6e6e6e6e
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,32,64]
def n39_QM : List Nat := [1,16,0x80]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 7 5 3 8 0x1249 0x7fff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w132,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1_0 : LevelN true n39_T 1 n39_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_d1 : List (List Nat) := n39_d1_0
theorem n39_l1 : LevelN true n39_T 1 n39_d1 := n39_l1_0
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 1 = n39_d1.length := by decide +kernel
def n39_d2_0 : List (List Nat) := [[w128,w154,w185],[w49,w154,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 1) (nx := n39_x1) (hintWords 2 64 [1]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 2 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 2) (nx := n39_x2) (hintWords 4 32 [0xe4]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0x3dfc3dfc3dfc3dfc
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n40_B n23_B n23_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xff00,4,[1,2,0],true)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,4,5,6,7,8,10,11,12,13],[0,1,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def n40_QM : List Nat := [1,2,0x200,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d5_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x58c0010040001000,0x2492496]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)

def n41_T : Nat := 0x2ee42ee42ee42ee4
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n41_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n41_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xf0f,3,[3,1,0],false) :=
  mkSlice (w := 0) n41_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n41_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n41_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s5 : SliceProp true n41_R n41_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n41_B n28_B n28_L (by decide +kernel)
def n41_Z : List SliceD := [(0xaaaa,4,[2,3,1],false),(0xcccc,4,[2,3,0],true),(0xf0f,3,[3,1,0],false),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,1,0],false),(0xff00,3,[0,1,2],false)]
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
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[]),(0,[(0,0,2)]),(1,[(3,1,2)]),(0,[(0,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[2]],[2,5,6,7,9,10,11,13],[0,1,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,32,64,0x80,0x200,0x400,0x800,0x2000]
def n41_QM : List Nat := [1,2,8,16,0x100,0x1000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 9 9 255 8 8 256 0x101010101010101 0xffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w69,w182,w215,w258],[w154,w177,w215,w258],[w56,w154,w185,w279],[w141,w154,w185,w209],[w68,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 5 = n41_d3.length := by decide +kernel
def n41_d4_0 : List (List Nat) := [[w86,w154,w185,w215,w258],[w36,w137,w154,w185,w215],[w38,w137,w154,w185,w215],[w154,w178,w185,w215,w258],[w154,w178,w215,w258],[w33,w154,w181,w185,w215],[w33,w154,w185,w209,w215],[w69,w154,w185,w215,w258],[w69,w185,w215,w258],[w154,w169,w185,w258,w279],[w132,w154,w185,w215,w258],[w36,w64,w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 5) (nx := n41_x3) (hintWords 16 16 [0x198842805e661]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4_1 : List (List Nat) := [[w51,w154,w185,w215,w258],[w56,w154,w185,w215,w258],[w154,w185,w209,w279],[w141,w154,w185,w215,w258],[w154,w183,w185,w215,w258],[w129,w154,w185,w215,w258],[w154,w170,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_1 : LevelN true n41_T 4 n41_d4_1 :=
  levelStep_fast (nl := 5) (nx := n41_x3) (hintWords 16 16 [0xd0c21b12cba5]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := (n41_d4_0 ++ n41_d4_1)
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := (LevelN_append n41_l4_0 n41_l4_1)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 19 = n41_d4.length := by decide +kernel
def n41_d5_0 : List (List Nat) := [[w121,w154,w185,w215,w258],[w128,w154,w185,w215,w258],[w33,w154,w185,w215,w258],[w154,w169,w185,w215,w258],[w36,w154,w185,w215,w258],[w154,w185,w209,w215,w258],[w154,w185,w215,w258,w279],[w38,w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 :=
  levelStep_fast (nl := 19) (nx := n41_x4) (hintWords 64 10 [0x103042081000005,0x1410810050000c4,0x400c1101041701,0x1040c3781741041,0x4208181f104145,0x10e0c01031c0104,0x6406300100110f,0x101041081841186,0x40520410450c1,0x1040420810c3984,0x15040c510310a,0x561413c3881055,0x6010570c1081041,0x82644942480082,0x410820815c3045,0x41b81141b41001,0xc10419c110b081]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5 : List (List Nat) := n41_d5_0
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := n41_l5_0
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 8 = n41_d5.length := by decide +kernel
def n41_d6_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 :=
  levelStep_fast (nl := 8) (nx := n41_x5) (hintWords 32 12 [0x2c1204c0a01409,0xc41ee2b4b42d4ac]) n41_cfg n41_l5 n41_len5 rfl (by decide +kernel)
def n41_d6 : List (List Nat) := n41_d6_0
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := n41_l6_0
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 1 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 7 :=
  lowSearch n41_B n41_l6 (by decide +kernel)

def n42_T : Nat := 0xacecacecacecacec
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n42_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 4 :=
  lowSearch n42_B n42_l3 (by decide +kernel)

def n43_T : Nat := 0xafafa700afafa70
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaaaaaa,6,[1,3,4,2],false) :=
  mkSlice (w := 1) n43_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n43_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n43_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n43_B n26_B n26_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaaaaaa,6,[1,3,4,2],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,7,[0,2,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[4,5,6,9,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,2,3,7,8,10,16,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [16,32,64,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n43_QM : List Nat := [1,2,4,8,0x80,0x100,0x400,0x10000,0x40000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 12 12 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d7_0 : List (List Nat) := [[w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7_0 : LevelN true n43_T 7 n43_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x2222222002121111,0x1111131131001122,0xba98070605041113]) n43_cfg (LevelN_nil true n43_T 6) rfl rfl (by decide +kernel)
def n43_d7 : List (List Nat) := n43_d7_0
theorem n43_l7 : LevelN true n43_T 7 n43_d7 := n43_l7_0
def n43_x7 := toC16 n43_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len7 : 1 = n43_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 8 :=
  lowSearch n43_B n43_l7 (by decide +kernel)

def n44_T : Nat := 0x28e828e828e828e8
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n44_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n44_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n44_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s4 : SliceProp true n44_R n44_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n44_B n22_B n22_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
  · exact n44_s4
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(4,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[3,5,6,7,11,13],[0,1,2,4,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,32,64,0x80,0x800,0x2000]
def n44_QM : List Nat := [1,2,4,16,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w71,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w154,w169,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 1) (nx := n44_x3) (hintWords 8 21 [0x8ea]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 1) (nx := n44_x4) (hintWords 8 21 [0x461b0456db44a402,0x632d8]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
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

def n45_T : Nat := 0x88f088f088f088f0
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n45_B n31_B n31_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n45_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n46_T : Nat := 0xad80ad80ad80ad8
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n46_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n46_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n46_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n46_B n31_B n31_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,3,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xff,3,[1,2,0],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(2,0,1)]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [8,16,64,0x80,0x200,0x800]
def n46_QM : List Nat := [1,2,4,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d5_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1306020504031033,0x287213331213]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_d5 : List (List Nat) := n46_d5_0
theorem n46_l5 : LevelN true n46_T 5 n46_d5 := n46_l5_0
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)

def n48_T : Nat := 0x88fa88fa88fa88fa
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n48_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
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

def n49_T : Nat := 0x88b888b888b888b8
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n49_B n28_B n28_L (by decide +kernel)
def n49_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n49_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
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

def n51_T : Nat := 0xacfcacfcacfcacfc
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n51_B n28_B n28_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n51_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)

def n52_T : Nat := 0x88f0faf088f0faf0
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,25,27),(2,0,4),(3,1,9),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n52_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n52_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n52_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n52_B n45_B n45_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[4,5,6,7,9,11,12,13,14,15,20,21,22,23,27,31],[0,1,2,3,8,10,16,17,18,19,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def n52_QM : List Nat := [1,2,4,8,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 4 4 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d5_0 : List (List Nat) := [[w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5b910]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)

def n54_T : Nat := 0x6868686868686868
def n54_R : List Nat := [0,1,2]
def n54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := []
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by simp [n54_Z]
def n54_C : List (Nat × List (Nat × Nat × Nat)) := []
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [8,32,64]
def n54_QM : List Nat := [1,2,4,16,0x80]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 0 0 31 3 5 32 0x421 0x7fff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d1_0 : List (List Nat) := [[w121,w201],[w59,w114],[w126,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l1_0 : LevelN true n54_T 1 n54_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 0) rfl rfl (by decide +kernel)
def n54_d1 : List (List Nat) := n54_d1_0
theorem n54_l1 : LevelN true n54_T 1 n54_d1 := n54_l1_0
def n54_x1 := toC16 n54_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len1 : 3 = n54_d1.length := by decide +kernel
def n54_d2_0 : List (List Nat) := [[w154,w185,w215],[w121,w208,w215],[w133,w185,w215],[w59,w154,w185],[w121,w203,w215],[w80,w154,w185],[w121,w154,w201],[w80,w154,w169],[w80,w154,w238],[w121,w201,w208],[w121,w201,w215],[w121,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_0 : LevelN true n54_T 2 n54_d2_0 :=
  levelStep_fast (nl := 3) (nx := n54_x1) (hintWords 16 16 [0xa090]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_1 : List (List Nat) := [[w59,w121,w208],[w43,w154,w169],[w121,w128,w169],[w49,w154,w180],[w49,w162,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_1 : LevelN true n54_T 2 n54_d2_1 :=
  levelStep_fast (nl := 3) (nx := n54_x1) (hintWords 16 16 [0x53039b910]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2 : List (List Nat) := (n54_d2_0 ++ n54_d2_1)
theorem n54_l2 : LevelN true n54_T 2 n54_d2 := (LevelN_append n54_l2_0 n54_l2_1)
def n54_x2 := toC16 n54_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len2 : 17 = n54_d2.length := by decide +kernel
def n54_d3_0 : List (List Nat) := [[w121,w154,w185,w215],[w154,w185,w208,w215],[w49,w154,w185,w215],[w49,w128,w185,w215],[w118,w154,w185,w215],[w154,w185,w203,w215],[w48,w154,w185,w215],[w71,w154,w185,w215],[w121,w154,w208,w215],[w121,w208,w215],[w121,w128,w185,w215],[w49,w154,w169,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 17) (nx := n54_x2) (hintWords 128 9 [0x242a109000718081,0xc16284cc961ad46,0x68e4d64151]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_1 : List (List Nat) := [[w49,w154,w185,w233],[w133,w185,w215,w238],[w133,w154,w185,w215],[w133,w185,w215],[w154,w185,w215,w241],[w59,w154,w185,w208],[w59,w154,w185,w215],[w59,w154,w185],[w43,w154,w185,w215],[w154,w162,w185,w215],[w124,w154,w185,w215],[w49,w90,w154,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_1 : LevelN true n54_T 3 n54_d3_1 :=
  levelStep_fast (nl := 17) (nx := n54_x2) (hintWords 128 9 [0x397ac723c6c3c012,0xc8c0ca36c8c5f4a,0x270640682]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_2 : List (List Nat) := [[w49,w54,w154,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_2 : LevelN true n54_T 3 n54_d3_2 :=
  levelStep_fast (nl := 17) (nx := n54_x2) (hintWords 64 10 [0x10c83]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3 : List (List Nat) := (n54_d3_0 ++ (n54_d3_1 ++ n54_d3_2))
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := (LevelN_append n54_l3_0 (LevelN_append n54_l3_1 n54_l3_2))
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 25 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w121,w154,w185,w215],[w154,w185,w208,w215],[w49,w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 25) (nx := n54_x3) (hintWords 256 8 [0x6b0669044d4e1b1c,0x3c6f0a4e1c093a08,0x574d5725093a0888,0x121110737271251b,0x6114470619037813,0x180b7b170c031a0c]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 3 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 3) (nx := n54_x4) (hintWords 32 12 [0x8a1497088359420]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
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

def n55_T : Nat := 0x3dd43dd43dd43dd4
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n55_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xaaaa,6,[1,2,3],false) :=
  mkSlice (w := 1) n55_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n55_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n55_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n55_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s5 : SliceProp true n55_R n55_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n55_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s6 : SliceProp true n55_R n55_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n55_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s7 : SliceProp true n55_R n55_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n55_B n23_B n23_L (by decide +kernel)
def n55_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[2,3,0],true),(0xf0f,4,[1,3,0],false),(0xf0f0,4,[1,3,0],true),(0xff,4,[1,2,0],false),(0xff00,4,[1,2,0],true)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
  · exact n55_s4
  · exact n55_s5
  · exact n55_s6
  · exact n55_s7
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(6,[]),(3,[]),(5,[]),(7,[]),(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(1,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(1,[(0,0,2),(1,1,3)]),(1,[(3,0,1),(1,2,3)]),(1,[(1,0,1),(3,2,3)]),(1,[(3,0,1)]),(1,[(0,1,2),(1,0,3)]),(1,[(2,1,2),(1,0,3)]),(1,[(1,0,2)]),(1,[(1,1,2),(3,0,3)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[(0,0,1),(1,2,3)]),(0,[(0,0,2),(1,0,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,1,2)]),(1,[(0,1,2),(1,1,2)]),(0,[(1,1,2),(0,1,2)]),(1,[(1,1,2),(0,1,2)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(0,[(1,0,2),(0,0,2)]),(0,[(0,0,2)]),(0,[(2,1,2),(1,0,3)]),(0,[(1,0,2)]),(1,[(3,0,2)]),(1,[(3,1,2),(0,0,1)]),(1,[(0,0,1),(3,1,2)]),(1,[(2,1,2)]),(1,[(3,0,2),(2,1,3)]),(1,[(0,1,2),(2,0,3)]),(1,[(0,0,2)]),(1,[(1,1,2),(0,0,3)]),(3,[(3,0,2)]),(1,[(3,1,2),(2,0,3)]),(1,[(0,0,1),(2,2,3)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(3,[(3,1,2)]),(0,[(1,0,1),(0,0,1)]),(5,[(3,0,2)]),(1,[(1,0,1),(0,0,1)]),(7,[(3,0,2)]),(5,[(3,1,2)]),(7,[(3,1,2)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(1,2,3)]),(1,[(2,0,1),(2,2,3)]),(0,[(2,0,1),(2,2,3)]),(0,[(3,0,1),(2,2,3)]),(1,[(3,0,1),(2,2,3)]),(1,[(1,0,1),(0,2,3)]),(0,[(3,1,2),(2,0,3)]),(1,[(3,1,2)]),(5,[(1,1,2)]),(3,[(1,0,2)]),(3,[(1,0,2),(3,1,3)]),(1,[(0,0,1),(3,2,3)]),(1,[(0,0,1),(0,2,3)]),(1,[(3,0,1),(0,2,3)]),(5,[(1,0,2),(3,1,3)]),(3,[(1,1,2),(3,0,3)]),(1,[(2,0,2),(0,0,2)]),(3,[(1,1,2)]),(5,[(1,1,2),(3,0,3)]),(5,[(1,0,2)]),(1,[(2,0,2),(1,0,2)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,2),(2,1,3)]),(1,[(2,0,2),(1,1,3)]),(1,[(2,0,2),(2,1,3)]),(0,[(3,0,2)]),(1,[(2,0,2),(3,0,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[],[2],[1],[1,2],[2,1,2],[2,1]],[2,4,6,7,8,10,11,12,13],[0,1,3,5,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,16,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def n55_QM : List Nat := [1,2,8,32,0x200,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 89 89 127 9 7 128 0x102040810204081 0x7fffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d2_0 : List (List Nat) := [[w51,w56,w79],[w56,w190,w279],[w44,w169,w264],[w87,w183,w209],[w119,w169,w261],[w120,w169,w264]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l2_0 : LevelN true n55_T 2 n55_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [0x2848]) n55_cfg (LevelN_nil true n55_T 1) rfl rfl (by decide +kernel)
def n55_d2 : List (List Nat) := n55_d2_0
theorem n55_l2 : LevelN true n55_T 2 n55_d2 := n55_l2_0
def n55_x2 := toC16 n55_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len2 : 6 = n55_d2.length := by decide +kernel
def n55_d3_0 : List (List Nat) := [[w65,w154,w185,w227],[w65,w116,w154,w185],[w58,w154,w185,w209],[w169,w203,w235,w258],[w83,w185,w200,w209],[w72,w154,w185,w209],[w40,w80,w203,w258],[w65,w185,w229,w230],[w46,w169,w238,w258],[w56,w154,w191,w279],[w70,w154,w169,w258],[w65,w154,w185,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 6) (nx := n55_x2) (hintWords 128 9 [0x2437]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_1 : List (List Nat) := [[w51,w56,w191,w279],[w51,w56,w177,w279],[w51,w79,w185,w209],[w51,w55,w185,w279],[w51,w185,w221,w279],[w51,w56,w183,w279],[w40,w71,w81,w238],[w51,w65,w185,w224],[w169,w238,w239,w258],[w51,w168,w185,w279],[w154,w168,w237,w279],[w65,w154,w185,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_1 : LevelN true n55_T 3 n55_d3_1 :=
  levelStep_fast (nl := 6) (nx := n55_x2) (hintWords 128 9 [0x1ca6da9964fd9]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_2 : List (List Nat) := [[w65,w154,w185,w221],[w40,w80,w81,w154],[w65,w154,w189,w215],[w65,w154,w179,w215],[w65,w163,w185,w215],[w65,w131,w185,w215],[w65,w125,w185,w215],[w65,w87,w185,w215],[w62,w154,w185,w279],[w65,w154,w185,w229],[w40,w98,w133,w169],[w154,w169,w234,w264]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_2 : LevelN true n55_T 3 n55_d3_2 :=
  levelStep_fast (nl := 6) (nx := n55_x2) (hintWords 128 9 [0x1d2dcf]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_3 : List (List Nat) := [[w65,w185,w206,w209],[w44,w80,w169,w258],[w65,w154,w189,w209],[w65,w154,w179,w209],[w47,w127,w185,w209],[w65,w163,w185,w209],[w65,w131,w185,w209],[w55,w154,w194,w209],[w65,w125,w185,w209],[w65,w87,w185,w209],[w89,w154,w185,w209],[w53,w154,w185,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_3 : LevelN true n55_T 3 n55_d3_3 :=
  levelStep_fast (nl := 6) (nx := n55_x2) (hintWords 128 9 [0x2370e1bf7db]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_4 : List (List Nat) := [[w65,w154,w189,w279],[w65,w154,w179,w279],[w65,w163,w185,w279],[w65,w131,w185,w279],[w65,w125,w185,w279],[w65,w87,w185,w279],[w31,w154,w175,w238],[w60,w154,w185,w279],[w154,w176,w238,w258],[w61,w183,w185,w279],[w40,w44,w169,w258],[w169,w174,w238,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_4 : LevelN true n55_T 3 n55_d3_4 :=
  levelStep_fast (nl := 6) (nx := n55_x2) (hintWords 128 9 [76]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_5 : List (List Nat) := [[w154,w169,w234,w265],[w83,w102,w183,w209],[w63,w154,w183,w279],[w40,w82,w154,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_5 : LevelN true n55_T 3 n55_d3_5 :=
  levelStep_fast (nl := 6) (nx := n55_x2) (hintWords 128 9 [0x4d9810203]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3 : List (List Nat) := ((n55_d3_0 ++ (n55_d3_1 ++ n55_d3_2)) ++ (n55_d3_3 ++ (n55_d3_4 ++ n55_d3_5)))
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := (LevelN_append (LevelN_append n55_l3_0 (LevelN_append n55_l3_1 n55_l3_2)) (LevelN_append n55_l3_3 (LevelN_append n55_l3_4 n55_l3_5)))
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 64 = n55_d3.length := by decide +kernel
def n55_d4_0 : List (List Nat) := [[w154,w183,w204,w215,w258],[w154,w170,w204,w215,w258],[w40,w112,w154,w185,w215],[w86,w154,w188,w215,w258],[w154,w169,w202,w238,w258],[w65,w121,w154,w185,w215],[w94,w154,w169,w238,w258],[w65,w121,w154,w185,w209],[w65,w121,w154,w185,w279],[w45,w154,w181,w215,w258],[w56,w154,w186,w215,w258],[w154,w170,w186,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x5680204ac8001406,0x32d0100259]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_1 : List (List Nat) := [[w36,w154,w185,w215,w226],[w154,w178,w215,w237,w258],[w154,w178,w188,w215,w258],[w154,w169,w171,w238,w258],[w52,w154,w181,w215,w258],[w154,w169,w185,w235,w258],[w33,w80,w154,w185,w258],[w154,w169,w235,w238,w258],[w154,w169,w235,w258],[w33,w80,w154,w169,w258],[w33,w80,w154,w238,w258],[w36,w154,w185,w215,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_1 : LevelN true n55_T 4 n55_d4_1 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x56c0600050046002,0xd46a35008d46a03,0x28140a050d46c5c,0x495baf56c6d5d]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_2 : List (List Nat) := [[w36,w78,w154,w185,w215],[w65,w185,w230,w279],[w169,w203,w234,w238,w258],[w40,w169,w203,w238,w258],[w56,w154,w191,w215,w258],[w154,w169,w238,w258,w263],[w154,w177,w215,w237,w258],[w154,w169,w197,w238,w258],[w51,w56,w154,w185,w279],[w51,w65,w154,w185,w279],[w51,w191,w215,w237,w258],[w51,w56,w191,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_2 : LevelN true n55_T 4 n55_d4_2 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x1823e46008048c20,0xc45f239841646,0x18c060a000187162,0xe83e640207cc421,0xca01]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_3 : List (List Nat) := [[w51,w185,w191,w209,w279],[w51,w177,w215,w237,w258],[w51,w56,w177,w215,w258],[w51,w177,w185,w209,w279],[w51,w56,w185,w279],[w51,w185,w209,w224,w279],[w51,w183,w185,w209,w279],[w40,w71,w169,w238,w258],[w51,w65,w185,w279],[w51,w183,w185,w215,w258],[w40,w71,w185,w215,w258],[w56,w154,w185,w237,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_3 : LevelN true n55_T 4 n55_d4_3 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x19802060307c0265,0x84cc671d07c021e,0x1a4d00100998ca21,0x4b4d81f1d07e566a,0x2d23a351a0021e,0x1b8d06c1d084746b,0x400010312c0201,1]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_4 : List (List Nat) := [[w65,w154,w185,w237,w279],[w154,w169,w234,w238,w277],[w40,w154,w169,w238,w277],[w154,w169,w236,w238,w258],[w31,w154,w169,w238,w258],[w154,w183,w215,w237,w258],[w154,w185,w215,w236,w258],[w55,w154,w185,w209,w279],[w154,w169,w173,w238,w258],[w56,w154,w183,w209,w279],[w40,w81,w154,w169,w238],[w56,w65,w154,w185,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_4 : LevelN true n55_T 4 n55_d4_4 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x3001c0086f,0x783e0603dc0140b,0x1acd40400dc6d268,0x991c40872]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_5 : List (List Nat) := [[w154,w173,w185,w215,w258],[w40,w81,w154,w185,w215],[w50,w65,w154,w185,w215],[w65,w154,w165,w185,w215],[w47,w65,w154,w185,w215],[w65,w127,w154,w185,w215],[w55,w65,w154,w185,w215],[w65,w154,w185,w194,w215],[w31,w80,w154,w185,w258],[w65,w154,w168,w185,w215],[w65,w154,w185,w208,w215],[w65,w83,w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_5 : LevelN true n55_T 4 n55_d4_5 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 128 9 [0x2edd4082e9cc082,0x3e3b81]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_6 : List (List Nat) := [[w154,w169,w238,w258,w271],[w84,w154,w185,w209,w279],[w65,w141,w154,w185,w209],[w40,w133,w154,w169,w258],[w154,w169,w238,w258,w264],[w154,w168,w185,w209,w279],[w65,w154,w185,w230,w279],[w65,w102,w154,w185,w209],[w65,w154,w183,w185,w209],[w40,w80,w154,w169,w258],[w50,w65,w154,w185,w209],[w65,w154,w165,w185,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_6 : LevelN true n55_T 4 n55_d4_6 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x2cf4010fde40003,0x1b8007c0182c147b,0x1e88c040f1bc0204,0x4f8fb3c009904001,0xf4722fdc40070]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_7 : List (List Nat) := [[w47,w65,w154,w185,w209],[w65,w127,w154,w185,w209],[w55,w65,w154,w185,w209],[w65,w154,w185,w194,w209],[w31,w80,w154,w169,w258],[w65,w154,w168,w185,w209],[w65,w154,w185,w208,w209],[w65,w83,w154,w185,w209],[w50,w65,w154,w185,w279],[w65,w154,w165,w185,w279],[w47,w65,w154,w185,w279],[w65,w127,w154,w185,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_7 : LevelN true n55_T 4 n55_d4_7 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x20d048140991007f,0x21ee28642a110870,0x7a45224c888]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_8 : List (List Nat) := [[w55,w65,w154,w185,w279],[w65,w154,w185,w194,w279],[w31,w80,w154,w238,w258],[w65,w154,w168,w185,w279],[w65,w154,w185,w208,w279],[w65,w83,w154,w185,w279],[w169,w234,w238,w240,w258],[w44,w169,w234,w238,w258],[w44,w169,w238,w258],[w93,w154,w169,w234,w258],[w154,w169,w234,w238,w276],[w83,w154,w183,w209,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_8 : LevelN true n55_T 4 n55_d4_8 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 512 7 [0x23ee08e469c5188b,0x13c9e35c9545214f,0x2814351b2506a93,0x25414931a8d4fc35,0x1007972782b2c36,0x12c04]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_9 : List (List Nat) := [[w40,w154,w169,w234,w258],[w40,w154,w169,w238,w276],[w40,w98,w154,w169,w238],[w154,w183,w207,w215,w258],[w40,w111,w154,w185,w215],[w40,w44,w185,w215,w258],[w85,w154,w188,w215,w258],[w154,w170,w205,w215,w258],[w154,w170,w188,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_9 : LevelN true n55_T 4 n55_d4_9 :=
  levelStep_fast (nl := 64) (nx := n55_x3) (hintWords 256 8 [0x7b03984f03930300,0x19306]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4 : List (List Nat) := (((n55_d4_0 ++ n55_d4_1) ++ (n55_d4_2 ++ (n55_d4_3 ++ n55_d4_4))) ++ ((n55_d4_5 ++ n55_d4_6) ++ (n55_d4_7 ++ (n55_d4_8 ++ n55_d4_9))))
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := (LevelN_append (LevelN_append (LevelN_append n55_l4_0 n55_l4_1) (LevelN_append n55_l4_2 (LevelN_append n55_l4_3 n55_l4_4))) (LevelN_append (LevelN_append n55_l4_5 n55_l4_6) (LevelN_append n55_l4_7 (LevelN_append n55_l4_8 n55_l4_9))))
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 117 = n55_d4.length := by decide +kernel
def n55_d5_0 : List (List Nat) := [[w154,w169,w238,w258],[w154,w185,w204,w215,w258,w279],[w36,w154,w185,w215,w231,w258],[w86,w154,w185,w215,w258,w279],[w36,w92,w154,w185,w215,w258],[w121,w154,w185,w211,w215,w258],[w40,w121,w154,w185,w215,w258],[w121,w154,w185,w215,w222,w258],[w121,w154,w172,w185,w215,w258],[w154,w169,w185,w202,w215,w258],[w154,w185,w202,w215,w258],[w36,w128,w154,w181,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_0 : LevelN true n55_T 5 n55_d5_0 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 512 7 [0xc0000000000000,0x2c140b0500c0603,0xc0000,0xcb2010180c0603,0xc0003080140401,0x440004006e40801,0x2200018000600,0x51802000900005ba,0x50c02000a0000401,0xa15000180e01,0x1001bb025140a03,0x2a00038182e00,0x203403018068801,0x3400029740400,0x800080d0001005,0x80202010040400,0x1b008080000]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5_1 : List (List Nat) := [[w121,w154,w185,w209,w215,w279],[w121,w154,w185,w209,w279],[w94,w154,w185,w215,w238,w258],[w94,w154,w185,w215,w258],[w36,w128,w154,w185,w215,w278],[w36,w130,w154,w185,w215,w258],[w123,w154,w185,w215,w258],[w36,w128,w154,w185,w218,w258],[w121,w154,w188,w215,w258],[w36,w128,w154,w185,w210,w258],[w36,w77,w128,w154,w185,w215],[w154,w169,w185,w217,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_1 : LevelN true n55_T 5 n55_d5_1 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 512 7 [0x783c5e008100801,0x780220de0043e1e,0x783c1f0f6f80804,0x8c2600f8784021,0x400050180c0a5f,0x80200000040001,0x4480c060080603,0x40003008040601,0x200000040001,0x1c0a8000804,0x402031300c0601,0x1000001300c0a05,0x1852060000e9000,0x7040804040a80c08,0x100604018140a04,3]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5_2 : List (List Nat) := [[w154,w169,w185,w215,w258,w259],[w36,w154,w185,w215,w219,w258],[w36,w154,w185,w215,w223],[w154,w169,w185,w199,w215,w258],[w36,w154,w185,w196,w215,w258],[w154,w169,w171,w185,w215,w258],[w154,w171,w185,w215,w258],[w33,w54,w154,w169,w215,w258],[w33,w154,w169,w185,w238,w258],[w33,w154,w169,w238,w258],[w154,w185,w200,w215,w258,w279],[w154,w185,w200,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_2 : LevelN true n55_T 5 n55_d5_2 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 1024 6 [0x1400ab0050182b,0x1c3010040b000,0x180300c2d00004,0x194040100200806,0xb80200c0200802,0x2f0000800006,0xc0300c02abc02,0x4000c40000404,0x8050380000551,0x30140002032,0xc8000086800404,0x20320000800800,0xc000c80802032,0x4040100100003,0xde0000501400,0xc000280200404,0xd4351a80300003,0xd8680000a0286b,0xc0300c0a02800,0xe00b0286d1b00a,0x280a028350d436,0xdc370dc6f1b80b,0x882256ab972c03,0x37010000bc22,0xe4370dc0400022,0x4030000300039,0x4010080100802,0xae55a7323e72402]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5_3 : List (List Nat) := [[w33,w54,w154,w185,w238,w258],[w36,w52,w154,w185,w215,w258],[w52,w154,w185,w215,w258],[w33,w54,w154,w185,w215,w260],[w33,w54,w154,w185,w215,w220],[w33,w154,w185,w192,w215],[w33,w54,w74,w154,w185,w258],[w33,w154,w185,w215,w237,w258],[w33,w56,w154,w185,w215,w258],[w33,w154,w185,w193,w215,w258],[w33,w154,w170,w185,w215,w258],[w185,w203,w215,w258,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_3 : LevelN true n55_T 5 n55_d5_3 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 1024 6 [0x1a4040083639403,0x4000000100803,0x10000000300c00,0x80300c0200004,0x914690ec3b,0x20f83d00004,0x8051003f01000,0x4021040300c02,0x841008350d401,0x1ac013984110802,0x10c0300c0036c03,0x30fc000d435,0x8020180700063,0x1080300c0037003,0x20080701835,0x1c001900000c32,0x11006,0x1c1a0681a00000,0x4010040101c08,0x401]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5_4 : List (List Nat) := [[w56,w185,w215,w230,w258],[w169,w203,w238,w258],[w154,w169,w185,w215,w258,w263],[w154,w169,w185,w197,w215,w258],[w51,w154,w185,w215,w237,w258],[w51,w56,w154,w185,w215,w258],[w51,w154,w185,w209,w279],[w51,w185,w191,w209,w215,w258],[w51,w177,w185,w209,w215,w258],[w51,w185,w215,w237,w258],[w51,w56,w185,w215,w258],[w51,w185,w209,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_4 : LevelN true n55_T 5 n55_d5_4 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 1024 6 [0x4010040100401,0x8020b40701c18,0xb42d0040100802,0x380000000802,0x91800,0x2c0b02c4711c0b,0x11c7411c7302c0b,0x2490140001849,0x184a1d80900005,0x8000240002000,0x10780000300a4b,0xc030007700c01,0x190181901819,0x18001d40000c19,0x4011e40606419,0x42075c1e7541e,0x7c1e07c040101e,0x7c010800107c1e,0x7c3a0e81e00401,0x1ec4b1e8011e401,0x1f401064190047c,0x4190640112818,0x1fc7e0081900419,0x18190187e1ec80,0x8010040100419,0x8010040100402,0x18190180200802,0x4010047f1f019,0x8020080100401,0x4020080100402,0x1f41e0040120402,0x7801084012001e,0x401004820e83a,0xe83a20c0120401,0x21401005e3]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5_5 : List (List Nat) := [[w51,w185,w215,w238,w258],[w36,w51,w185,w215,w258],[w51,w185,w215,w258,w279],[w56,w154,w185,w215,w237,w258],[w154,w169,w238,w258,w277],[w154,w185,w215,w237,w258,w279],[w56,w154,w185,w209,w279],[w56,w154,w185,w215,w258,w279],[w65,w154,w185,w215,w258],[w154,w169,w185,w215,w234,w258],[w40,w154,w169,w185,w215,w258],[w65,w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_5 : LevelN true n55_T 5 n55_d5_5 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 1024 6 [0x4010303a0e806,0x401004010e801,0xec020ec3a0083a,0x402008060ec0e,0xec020ec010e83a,0xec020083b00802,0x18020ec010e802,0x83a004220e83a,0x5e60e83a2183b,0x8010080100401,0x220010040100401,0x2c0a02c0a00000,0x97400,0x2308b22a5c0025c,0x4000000323403,0x8010040323802,0x7c1e00c0000c8f,0x488004010781f,0x4017c00401090,0x4880048100479,0x494005f224801,0x1f40000300002,0x180701c06005f5,0x4010000300c00,0x4010040200402,0x4010040100401,0x4040100100401,0x10010080501402,0x8050140200404,0x10020040100401,0x968430080100401,0x80023c0002009,0x30040300a62,0x4000149500004,0xc960148704800,0x2709b2689926097,0x40400401279fc,0x281ca27c5e00401,0x4010040100401,0x401]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5_6 : List (List Nat) := [[w133,w154,w169,w238,w258],[w65,w154,w185,w209,w279],[w65,w154,w185,w209],[w65,w154,w185,w279],[w154,w169,w234,w238,w258],[w40,w154,w169,w238,w258],[w57,w154,w185,w215,w258],[w154,w185,w187,w215,w258],[w154,w185,w207,w215,w258,w279],[w84,w154,w185,w215,w258,w279],[w133,w154,w185,w215,w234,w258],[w40,w133,w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_6 : LevelN true n55_T 5 n55_d5_6 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 1024 6 [0x360e00000c03,0x9d80a2840a00c0a,0x280300c030d838,0x2900300e770e00a,0x810900781f07c1e,0x1c80129c01299ec,0x10a3004850047a,0x494224012a004,0x2b0ab82404010a9,0x2ca102c0af2b8ad,0x734b31800101001,0x40100401004b4,0x2d4010040100401,0x868ba2e4b82dcb6,0x2f46100401004bc,0x1004010042f9ce,0x95c730100401004,0x3000a02cbf02c0a,0xa60c33080302cc1,0xe7d9900023000,0xc0300cc59988a,0x28033140300c03,0x234910000a02c0b,0x1d00300c0331400,0x2a8c73180329084,0xc033149322c03,0x601c0701803,0x40000401,0x40000c0300001,0x18010040100404,0x10000701807,0x40200801,0x8000040100001,0xcc81445101002,0xc230140201001,0x30020000c00,0x340228a2800023,0x180d00a9c00805,0x34020140d01443,0xa4048c901406]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5_7 : List (List Nat) := [[w183,w185,w206,w215,w258,w279],[w44,w185,w215,w234,w238,w258],[w44,w185,w215,w238,w258],[w40,w154,w185,w215,w234,w258],[w122,w154,w185,w215,w222,w258],[w122,w154,w172,w185,w215,w258],[w36,w154,w185,w215,w232,w258],[w36,w91,w154,w185,w215,w258],[w154,w170,w185,w193,w215,w258],[w36,w154,w185,w215,w222,w258],[w36,w154,w172,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_7 : LevelN true n55_T 5 n55_d5_7 :=
  levelStep_fast (nl := 117) (nx := n55_x4) (hintWords 1024 6 [0x13e1e0005105c37,0xd40600835328c0,0xe8350d40c03035,0xe8350d4350d4c1,0x23283500835,0x1003314ca04803,0x14c28010040062a,0x4040a0010a006,0x105401828005b6,0xf000040022b,0x6d4010000f00003,0x4020080500001,0x40022c01002,0x254000000200df4,0x3005b700400,3]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5 : List (List Nat) := (((n55_d5_0 ++ n55_d5_1) ++ (n55_d5_2 ++ n55_d5_3)) ++ ((n55_d5_4 ++ n55_d5_5) ++ (n55_d5_6 ++ n55_d5_7)))
theorem n55_l5 : LevelN true n55_T 5 n55_d5 := (LevelN_append (LevelN_append (LevelN_append n55_l5_0 n55_l5_1) (LevelN_append n55_l5_2 n55_l5_3)) (LevelN_append (LevelN_append n55_l5_4 n55_l5_5) (LevelN_append n55_l5_6 n55_l5_7)))
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 95 = n55_d5.length := by decide +kernel
def n55_d6_0 : List (List Nat) := [[w154,w169,w185,w215,w258],[w154,w185,w215,w238,w258],[w36,w154,w185,w215,w258],[w154,w185,w204,w215,w258],[w86,w154,w185,w215,w258],[w121,w154,w185,w215,w238,w258],[w36,w137,w154,w185,w215,w258],[w121,w154,w185,w209,w215,w258],[w121,w154,w185,w215,w258,w279],[w36,w128,w154,w185,w215,w258],[w154,w185,w186,w215,w258],[w154,w178,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 95) (nx := n55_x5) (hintWords 1024 6 [0x1c0001c0000000,0x180001800,0x4010000000000,0x24080240800401,0x4000000000000,0x140000000,0x164010000000800,0,0x4010040100000,0x10010000300c00,0xc030180300404,0x340c01c0300c03,0x16401000000340c,0x4010040100000,0x30000300001,0x10010100100000,0x140300c0300803,0x1c000000000803,0x180000000,0x40000000000,0xc000000100000,0x3c0e0000000000,0x8050140203c0e,0,0x8020000000000,0xc0600c0201405,0xc0600c0300c03,0x40000c0300c03,0x18010180603406,0x4010040601806,0x40100c0300401,0x40100c0300c03,0x4010000300c03,0x140300c0300803,0x8d8011680100803,0xc0000000,0x1800,0x400000,0x30000000001,0x200000,0x18060180001800,0x20180600806,0,0x46c5c0080200000,0x300002,0x4c030000100004,0x3760008d400,0x300300c0600000,0x30000000000,0x2f4000000300003,0x58020140317c03,0x8020180503805,0x8057740577005,0x200c0001402,0x8021740216c02,0x14020080200805,0x60180080500802,0x60000040006418,0x6000060006017f,0x4040100100401,0x64180080501402,0x1c190600606018,0xc000600606006,0x763f0712200c00,0x8a3f4886631065,0x10040042308822,0x20140500801,0x40102200022,0x89856102200004,0x18220182208823,0x708c2201822,0x198c41940300003,0x49c1c9101d91127,0x4a40e1a80000400,0x4010380003800,0x94640180e03806,0x1b8044ac041b001,0x380e09c6900401,0x3c0e0000300c00,0x3c0e0080501402,0x7ac6f1a4640380e,0xc0300c0301803,0x80300c0301803,0x18280180600003,0x18050140601806,0xd2e00c0300c03,0xc0300c0300c03,0xc0100c0301403,0xc0100c0400c03,0xc0500c0300c00,0x24d0140563802,0x18000000300000,0x1800,0x18000180000000,0x18060100401800,0x601806,0x100000000,0x14000000000400,0x80000000,4,0x11917bc0000000,0x1133]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_d6_1 : List (List Nat) := [[w33,w154,w169,w185,w215,w258],[w33,w154,w185,w215,w238,w258],[w33,w54,w154,w185,w215,w258],[w33,w154,w181,w185,w215,w258],[w33,w64,w154,w185,w215,w258],[w169,w185,w203,w215,w258],[w51,w154,w185,w209,w215,w258],[w51,w185,w209,w215,w258],[w51,w185,w215,w258],[w36,w154,w181,w215,w258],[w154,w167,w185,w215,w258],[w154,w169,w185,w215,w258,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_1 : LevelN true n55_T 6 n55_d6_1 :=
  levelStep_fast (nl := 95) (nx := n55_x5) (hintWords 1024 6 [0x20000000502008,0x2005020051dc76,0x4b8030200000000,0x20010000002003,0x401020041c004,0x1c090200602408,0x20090200602006,0x24080200802009,0x14020d1360cc78,0x1e07a4dc7900805,0xc030000c03136,0x14010100400400,0x140300c0c0140c,0x31f87dc0c00c03,0x183a0e8350d40d,0x1835018070d40c,0x1e40d0300c0300c,0x4ec344ec7d1e937,0x805014021f433,0x378dd0cc0000005,0xcc050cc05,0x300c000cc33,0xcc04010040cc01,0xf0060f03334801,0x18060cc3301c33,0x200020307d02078,0x500022040501405,0xcc330e83a0cc3c,0x504831f4780f033,0x280080500802,0x14d00140000c03,0x825008020164f,0xb8020180201807,0x805008250b825,0x508020140200802,0x8050080250c02,0x14020140200805,0x934050080206402,0x4040100194005,0x74020080200805,0x218020180200802,0x8020140221c02,0x14020e83a07445,0x8020140200802,0x805,0x4000000602400,0x2200000000,0x81400,0x2280100000,0,0x24090040100401,0x4010040102409,0x6a4186a01800401,0x4010040700418,0x60020080200801,0x4010041906019,0x4010041900418,0x8020040100401,0x48e2340100802,0x8010080100401,0x6090060010048f,0x4070041900491,0x8020080100401,0x4920040100402,0x4010040100493,0x4020080200801,0x4020040100401,0x4010049400801,0x4060180601801,0x18060080101806,0x8013d49500402,0x49700402258f4,2,0x600000,0xb80080000000,0x190000000000000,0x8020084e35c4e,2,0x8020080200800,0x1c0001c0000000,0x180001800,0x4010000000000,0x8020080200401,0x4000000000000,0x200000,0x4000000000000,0x1a0000100401,0x20008380082488,0x902009,1,0x28500085000,0x26401,0x4010000000000,0x40100401]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_d6_2 : List (List Nat) := [[w154,w185,w215,w237,w258],[w35,w154,w185,w215,w258],[w56,w154,w185,w209,w215,w258],[w56,w154,w185,w215,w258],[w154,w169,w185,w215,w238,w258],[w154,w169,w185,w238,w258],[w154,w169,w238,w258],[w154,w169,w185,w215,w258,w278],[w36,w154,w185,w209,w215,w258],[w133,w154,w185,w215,w238,w258],[w36,w154,w185,w215,w278],[w36,w154,w185,w215,w238,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_2 : LevelN true n55_T 6 n55_d6_2 :=
  levelStep_fast (nl := 95) (nx := n55_x5) (hintWords 1024 6 [0x500100c0300c03,0xc0301803004e3,0x500201c0300c03,0xc030040100884,0x8010040100401,0x4020080300c02,0xc010040300c01,0x8020049a00400,0x80000c0300c02,0x1c000000000002,0x18000000000007,6,0x140000001,0x4010040100000,0x140501405,0,0x64180040100401,0x4980040106019,0x8010040100403,0x42d0040200802,0x124c0123889,0x4010049800001,0x4010080200401,0x49b0080100801,0x70000000001,0x600000,0xc0000000,0xc000000000400,0x80000000,0x4e40b40100000,0x8850b402,0x40000000,0x270010080000000,0x34000340000801,0xc00002130000c,0x4040100100003,0x240300c08,0x21900c0000400,0x21800216,0x10000100400,0x4000000300003,0x27c032780400404,3,0x30000000000,0xc0300c0000003,0xb1e40b90003,0x9ec030000000000,0,0x30000000001,0xc0300c0300000,0x8420b2283800003,0x7880b00c0328400,0x8821f8780b1e80b,0xca585c0026400,0x58000580000ca6,0xc000027000027,0x240300c08,0x8000140000c00,0xc030028200c00,0,0x4030040300003,0x14190140000004,0x598020140200818,0x8050040401001,0x80e03c0203c02,0xc000080500896,0x8020140200800,0x8050080201402,0x300c0200805,0x40040000403,0x8940c01c0303001,0x100400c038980c,0xc0300c0300c03,0x2840400c0d0300c,0xc0400c0300c03,0xcac00cab,0x2e0000000000000,0,0x1803,0xc03148dc14869,0xc03,0xc0300c0300000,0xc0000d00003,0x10000400000,0xc0e00c0089003,0x3c03,0x300003,0x14030080000003,2]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_d6_3 : List (List Nat) := [[w154,w183,w185,w215,w258,w279],[w154,w183,w185,w215,w258],[w154,w185,w215,w258,w280],[w40,w154,w185,w215,w238,w258],[w40,w154,w185,w215,w258],[w30,w154,w185,w215,w258],[w36,w139,w154,w185,w215,w258],[w36,w154,w185,w215,w218,w258],[w154,w185,w188,w215,w258],[w36,w154,w185,w210,w215,w258],[w154,w170,w185,w215,w258],[w36,w64,w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_3 : LevelN true n55_T 6 n55_d6_3 :=
  levelStep_fast (nl := 95) (nx := n55_x5) (hintWords 1024 6 [0x72c2208cad08c22,0x11c80bc2f08dcc,0x1001010040bc04,0x8010140200402,0x140401003011cd,0x10000100401005,0x11c20140473400,0x40140401004,0x70000700000,0x600006,0x47000000000bc00,0x14058e42f01004,47,0x4000000001000,0x140000000,0x40000000800,0x50000000000,0x1005011bb00000,0x100400c0300c03,0x14050140501004,0xc030180301803,0x1c0301c0300c03,0xc0300c0300c03,0x100300c0300c03,0xc0400c0401004,0x340d0300301403,0x400004030000c,0x8032c00100004,0x480300cac00c03,0xca60100304812,0x100300c0300c03,0xc032c00401003,0x140500c0300c03,0x18050140501c05,0x40300c0300005,0x10040040500005,0xc030040500004,0x4741200c0317c03,0x14050141201004,0x100327c1201405,0xc0500c0301403,0x10050100401403,0x70000000004,0x600000,0x14000000400000,0x10040000000000,0x14050140501004,0,0x10040100400000,0x703800,14,0x14008b8008b400,0,0x14022d00e2cc0e,0x380f0000000803,0x14000000001405,0x8b40015400,0,0x1400005d2001d2,0x3c0e03c0e37c6c,0,0x140000000,0x80500c0201405,0xc0300c031b403,0xc0300c0301803,0x4e50540101c03,0x401054050163b,0x40300c0100401,0x140300c0300c01,0xc0300c0100403,0xc0000c0100400,0x40200c0500c03,0x560029100405,0x11d2000000022e,0x7480000000,0x380f0380500000,0xe01b80f,0,0xc050080000005,0x501402,0x600007,0x47c0067c0000000,0x21c310083101004,2,0x4000000001000,0xc0000000,0x40000000800,0,0x9750100200800,0x14450150600805,0x1004004020081d,0x80f0080201401,0x800008030000e,0x8050080200805,0x14020080200805,2]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_d6_4 : List (List Nat) := [[w36,w77,w154,w185,w215,w258],[w36,w77,w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_4 : LevelN true n55_T 6 n55_d6_4 :=
  levelStep_fast (nl := 95) (nx := n55_x5) (hintWords 1024 6 [0x280015b00800,0x2320000000057,0x80f0080200233,0x8b6008000080e,0xc0300000000b7,0x20140500800,0x300003,0x14050080300800,0x15e00c0000002,0,0xc020000000000,0x80000c0000c02,0x300803,0x58388581bc00,0]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_d6 : List (List Nat) := ((n55_d6_0 ++ n55_d6_1) ++ (n55_d6_2 ++ (n55_d6_3 ++ n55_d6_4)))
theorem n55_l6 : LevelN true n55_T 6 n55_d6 := (LevelN_append (LevelN_append n55_l6_0 n55_l6_1) (LevelN_append n55_l6_2 (LevelN_append n55_l6_3 n55_l6_4)))
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 50 = n55_d6.length := by decide +kernel
def n55_d7_0 : List (List Nat) := [[w121,w154,w185,w215,w258],[w33,w154,w185,w215,w258],[w154,w169,w185,w215,w258],[w154,w185,w215,w238,w258],[w36,w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l7_0 : LevelN true n55_T 7 n55_d7_0 :=
  levelStep_fast (nl := 50) (nx := n55_x6) (hintWords 512 7 [0xe06000180c06,0x3cc0c06003000c06,0x180c00ab0180c00,0xc06038180d25,0x180c06030180c06,0x1ea002f0000c06,0x5718c613049c0090,0x18c0c06028180c06,0x180c054b0180c05,0x180afa030180ac7,0x180c06038180c07,0x180c060301c0c06,0x1940e06030180a06,0x3340a053432cce66,0x240c00348140acc,0x4d668069981cd407,0x400fe048000e00,0x24ca09940053409,0x1e30400a354000,0x4f27672004e4e06f,0x540003bb68ec75,0x3700341001e00104,0x3081a030197ae601,0x1c06063d0340804,0x1981b29038340c03,0x2b408776d1d8ea0d,0xd55117880e2203,0x121cad46810067c,0x200fe03a351408e0,0x1c1e06005280681,0x22cdc000320c0e00,0x219040074a10e400,0x3fc1e00461ec0b1d,0x14be0f4c83cc400,0x23c003e0001e05,0x1e6a48a449ec0a6e,0x2200a05]) n55_cfg n55_l6 n55_len6 rfl (by decide +kernel)
def n55_d7 : List (List Nat) := n55_d7_0
theorem n55_l7 : LevelN true n55_T 7 n55_d7 := n55_l7_0
def n55_x7 := toC16 n55_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len7 : 5 = n55_d7.length := by decide +kernel
def n55_d8_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l8_0 : LevelN true n55_T 8 n55_d8_0 :=
  levelStep_fast (nl := 5) (nx := n55_x7) (hintWords 128 9 [0x6d0f7c3e30fa43d9,0x61c1b315cb61ed07,0x3b67d7ab8dd]) n55_cfg n55_l7 n55_len7 rfl (by decide +kernel)
def n55_d8 : List (List Nat) := n55_d8_0
theorem n55_l8 : LevelN true n55_T 8 n55_d8 := n55_l8_0
def n55_x8 := toC16 n55_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len8 : 1 = n55_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 9 :=
  lowSearch n55_B n55_l8 (by decide +kernel)

def n56_T : Nat := 0x2c2c2c2c2c2c2c2c
def n56_R : List Nat := [0,1,2]
def n56_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
def n56_Z : List SliceD := []
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by simp [n56_Z]
def n56_C : List (Nat × List (Nat × Nat × Nat)) := []
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [4,8,32]
def n56_QM : List Nat := [1,2,16,64,0x80]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 0 0 31 3 5 32 0x421 0x7fff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d1_0 : List (List Nat) := [[w185,w201],[w198,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l1_0 : LevelN true n56_T 1 n56_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n56_cfg (LevelN_nil true n56_T 0) rfl rfl (by decide +kernel)
def n56_d1 : List (List Nat) := n56_d1_0
theorem n56_l1 : LevelN true n56_T 1 n56_d1 := n56_l1_0
def n56_x1 := toC16 n56_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len1 : 2 = n56_d1.length := by decide +kernel
def n56_d2_0 : List (List Nat) := [[w185,w208,w215],[w66,w185,w215],[w128,w185,w215],[w90,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l2_0 : LevelN true n56_T 2 n56_d2_0 :=
  levelStep_fast (nl := 2) (nx := n56_x1) (hintWords 2 64 [2]) n56_cfg n56_l1 n56_len1 rfl (by decide +kernel)
def n56_d2 : List (List Nat) := n56_d2_0
theorem n56_l2 : LevelN true n56_T 2 n56_d2 := n56_l2_0
def n56_x2 := toC16 n56_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len2 : 4 = n56_d2.length := by decide +kernel
def n56_d3_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 4) (nx := n56_x2) (hintWords 4 32 [0xe4]) n56_cfg n56_l2 n56_len2 rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 1 = n56_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 4 :=
  lowSearch n56_B n56_l3 (by decide +kernel)

def n60_T : Nat := 0xaf2f2700af2f270
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xaaaaaaaa,9,[1,2,3,4],false) :=
  mkSlice (w := 1) n60_B n55_B n55_L (by decide +kernel)
def n60_Z : List SliceD := [(0xaaaaaaaa,9,[1,2,3,4],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[4,5,6,9,12,13,14,15,17,20,21,22,23,25,27],[0,1,2,3,7,8,10,11,16,18,19,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [16,32,64,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n60_QM : List Nat := [1,2,4,8,0x80,0x100,0x400,0x800,0x10000,0x40000,0x80000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 25 25 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d9_0 : List (List Nat) := [[w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l9_0 : LevelN true n60_T 9 n60_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0,0x1b04b0a80000000,0x3d2662ca3023dcd,0x3174daa8]) n60_cfg (LevelN_nil true n60_T 8) rfl rfl (by decide +kernel)
def n60_d9 : List (List Nat) := n60_d9_0
theorem n60_l9 : LevelN true n60_T 9 n60_d9 := n60_l9_0
def n60_x9 := toC16 n60_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len9 : 1 = n60_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 10 :=
  lowSearch n60_B n60_l9 (by decide +kernel)

def n69_T : Nat := 0xaa20aa20aa20aa2
def n69_R : List Nat := [0,1,2,3]
def n69_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n69_B n23_B n23_L (by decide +kernel)
def n69_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n69_s0
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [2,32,0x80,0x200,0x800]
def n69_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d4_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_0 : LevelN true n69_T 4 n69_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n69_cfg (LevelN_nil true n69_T 3) rfl rfl (by decide +kernel)
def n69_d4 : List (List Nat) := n69_d4_0
theorem n69_l4 : LevelN true n69_T 4 n69_d4 := n69_l4_0
def n69_x4 := toC16 n69_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len4 : 1 = n69_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 5 :=
  lowSearch n69_B n69_l4 (by decide +kernel)

def n73_T : Nat := 0x8a8a0a008a8a0a
def n73_R : List Nat := [0,1,2,3,4]
def n73_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,1,5),(3,7,15),(4,7,23)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n73_B n69_B n69_L (by decide +kernel)
def n73_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n73_s0
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[],[1,3,9,11,15,17,19,23],[0,2,4,5,6,7,8,10,12,13,14,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [2,8,0x200,0x800,0x8000,0x20000,0x80000,0x800000]
def n73_QM : List Nat := [1,4,16,32,64,0x80,0x100,0x400,0x1000,0x2000,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 7 7 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d5_0 : List (List Nat) := [[w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xd63440]) n73_cfg (LevelN_nil true n73_T 4) rfl rfl (by decide +kernel)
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

def n74_T : Nat := 0x606060606060606
def n74_R : List Nat := [0,1,2]
def n74_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
def n74_Z : List SliceD := []
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by simp [n74_Z]
def n74_C : List (Nat × List (Nat × Nat × Nat)) := []
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [2,4]
def n74_QM : List Nat := [1,8,16,32,64,0x80]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 0 0 63 2 6 64 65 0xfff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d1_0 : List (List Nat) := [[w233,w238],[w49,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l1_0 : LevelN true n74_T 1 n74_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n74_cfg (LevelN_nil true n74_T 0) rfl rfl (by decide +kernel)
def n74_d1 : List (List Nat) := n74_d1_0
theorem n74_l1 : LevelN true n74_T 1 n74_d1 := n74_l1_0
def n74_x1 := toC16 n74_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len1 : 2 = n74_d1.length := by decide +kernel
def n74_d2_0 : List (List Nat) := [[w154,w215,w238],[w49,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l2_0 : LevelN true n74_T 2 n74_d2_0 :=
  levelStep_fast (nl := 2) (nx := n74_x1) (hintWords 2 64 [2]) n74_cfg n74_l1 n74_len1 rfl (by decide +kernel)
def n74_d2 : List (List Nat) := n74_d2_0
theorem n74_l2 : LevelN true n74_T 2 n74_d2 := n74_l2_0
def n74_x2 := toC16 n74_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len2 : 2 = n74_d2.length := by decide +kernel
def n74_d3_0 : List (List Nat) := [[w154,w185,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_0 : LevelN true n74_T 3 n74_d3_0 :=
  levelStep_fast (nl := 2) (nx := n74_x2) (hintWords 4 32 [0xc6]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3 : List (List Nat) := n74_d3_0
theorem n74_l3 : LevelN true n74_T 3 n74_d3 := n74_l3_0
def n74_x3 := toC16 n74_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len3 : 1 = n74_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 4 :=
  lowSearch n74_B n74_l3 (by decide +kernel)

def n75_T : Nat := 0xbb00bb00bb00bb0
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n75_B n74_B n74_L (by decide +kernel)
def n75_Z : List SliceD := [(0x5555,4,[2,3,1],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n75_s0
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[],[4,5,7,8,9,11],[0,1,2,3,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [16,32,0x80,0x100,0x200,0x800]
def n75_QM : List Nat := [1,2,4,8,64,0x400,0x1000,0x2000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d4_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_0 : LevelN true n75_T 4 n75_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n75_cfg (LevelN_nil true n75_T 3) rfl rfl (by decide +kernel)
def n75_d4 : List (List Nat) := n75_d4_0
theorem n75_l4 : LevelN true n75_T 4 n75_d4 := n75_l4_0
def n75_x4 := toC16 n75_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len4 : 1 = n75_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 5 :=
  lowSearch n75_B n75_l4 (by decide +kernel)

def n76_T : Nat := 0x24a024a024a024a
def n76_R : List Nat := [0,1,2,3]
def n76_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n76_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n76_B n56_B n56_L (by decide +kernel)
def n76_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff,4,[1,0,2],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n76_s0
  · exact n76_s1
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [2,8,64,0x200]
def n76_QM : List Nat := [1,4,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d3_0 : List (List Nat) := [[w88,w154,w215,w258],[w154,w185,w215,w270],[w154,w180,w215,w258],[w39,w154,w185,w215],[w49,w90,w185,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l3_0 : LevelN true n76_T 3 n76_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n76_cfg (LevelN_nil true n76_T 2) rfl rfl (by decide +kernel)
def n76_d3 : List (List Nat) := n76_d3_0
theorem n76_l3 : LevelN true n76_T 3 n76_d3 := n76_l3_0
def n76_x3 := toC16 n76_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len3 : 5 = n76_d3.length := by decide +kernel
def n76_d4_0 : List (List Nat) := [[w128,w154,w185,w215,w258],[w154,w185,w215,w233,w258],[w49,w154,w185,w215,w258],[w90,w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_0 : LevelN true n76_T 4 n76_d4_0 :=
  levelStep_fast (nl := 5) (nx := n76_x3) (hintWords 8 21 [0x36a442d0]) n76_cfg n76_l3 n76_len3 rfl (by decide +kernel)
def n76_d4 : List (List Nat) := n76_d4_0
theorem n76_l4 : LevelN true n76_T 4 n76_d4 := n76_l4_0
def n76_x4 := toC16 n76_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len4 : 4 = n76_d4.length := by decide +kernel
def n76_d5_0 : List (List Nat) := [[w154,w185,w215,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_0 : LevelN true n76_T 5 n76_d5_0 :=
  levelStep_fast (nl := 4) (nx := n76_x4) (hintWords 8 21 [0x249b1a000,0x1248]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5 : List (List Nat) := n76_d5_0
theorem n76_l5 : LevelN true n76_T 5 n76_d5 := n76_l5_0
def n76_x5 := toC16 n76_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len5 : 1 = n76_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 6 :=
  lowSearch n76_B n76_l5 (by decide +kernel)

def n79_T : Nat := 0x8adf00008adf00
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,9,13),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n79_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s1 : SliceProp true n79_R n79_T (0x33333333,6,[3,0,4,2],false) :=
  mkSlice (w := 0) n79_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s2 : SliceProp true n79_R n79_T (0xc0c0c0c,4,[0,3,4],false) :=
  mkSlice (w := 2) n79_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s3 : SliceProp true n79_R n79_T (0x3030303,4,[0,3,4],false) :=
  mkSlice (w := 0) n79_B n56_B n56_L (by decide +kernel)
def n79_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[3,0,4,2],false),(0xc0c0c0c,4,[0,3,4],false),(0x3030303,4,[0,3,4],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n79_s0
  · exact n79_s1
  · exact n79_s2
  · exact n79_s3
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[8,9,10,11,12,14,15,17,19,23],[0,1,2,3,4,5,6,7,13,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x20000,0x80000,0x800000]
def n79_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 8 8 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d6_0 : List (List Nat) := [[w154,w185,w215,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l6_0 : LevelN true n79_T 6 n79_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x492492080000008,0x600000,0x1f5800]) n79_cfg (LevelN_nil true n79_T 5) rfl rfl (by decide +kernel)
def n79_d6 : List (List Nat) := n79_d6_0
theorem n79_l6 : LevelN true n79_T 6 n79_d6 := n79_l6_0
def n79_x6 := toC16 n79_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len6 : 1 = n79_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 7 :=
  lowSearch n79_B n79_l6 (by decide +kernel)

def n93_T : Nat := 0x5500cfaacfaa0aaa
def n93_R : List Nat := [0,1,2,3,4,5]
def n93_E : List (Nat × Nat × Nat) := [(0,0,1),(1,28,30),(2,9,13),(3,5,13),(4,8,24),(5,8,40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_B : baseOK n93_T n93_R n93_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s0 : SliceProp true n93_R n93_T (0x5555555555555555,6,[3,4,5,1,2],false) :=
  mkSlice (w := 0) n93_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s1 : SliceProp true n93_R n93_T (0x3333333333333333,9,[4,5,3,2,0],false) :=
  mkSlice (w := 0) n93_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s2 : SliceProp true n93_R n93_T (0xcccccccccccccccc,8,[3,2,0,4,5],false) :=
  mkSlice (w := 2) n93_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s3 : SliceProp true n93_R n93_T (0xffff0000ffff,6,[5,1,0,3,2],false) :=
  mkSlice (w := 0) n93_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s4 : SliceProp true n93_R n93_T (0xffffffff,6,[4,1,0,3,2],false) :=
  mkSlice (w := 0) n93_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s5 : SliceProp true n93_R n93_T (0x9999999999999999,10,[3,2,0,4,5],false) :=
  mkEqSlice (src := 0) (dst := 1) n93_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s6 : SliceProp true n93_R n93_T (0x1111111111111111,5,[3,4,5,2],false) :=
  mkSlice (w := 0) n93_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s7 : SliceProp true n93_R n93_T (0x8888888888888888,5,[4,5,2,3],true) :=
  mkSlice (w := 3) n93_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s8 : SliceProp true n93_R n93_T (0x5050505050505050,5,[3,1,4,5],false) :=
  mkSlice (w := 4) n93_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s9 : SliceProp true n93_R n93_T (0xa0a0a0a0a0a0a0a0,5,[4,5,3,1],true) :=
  mkSlice (w := 5) n93_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s10 : SliceProp true n93_R n93_T (0xaa55aa55aa55aa55,6,[0,1,2,4,5],false) :=
  mkEqSlice (src := 0) (dst := 3) n93_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s11 : SliceProp true n93_R n93_T (0x5500550055005500,5,[4,5,1,2],false) :=
  mkSlice (w := 8) n93_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s12 : SliceProp true n93_R n93_T (0xaa00aa00aa00aa00,5,[4,5,2,1],true) :=
  mkSlice (w := 9) n93_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s13 : SliceProp true n93_R n93_T (0xaaaa5555aaaa5555,7,[3,1,2,0,5],false) :=
  mkEqSlice (src := 0) (dst := 4) n93_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s14 : SliceProp true n93_R n93_T (0xaaaaaaaa55555555,7,[3,1,2,0,4],false) :=
  mkEqSlice (src := 0) (dst := 5) n93_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s15 : SliceProp true n93_R n93_T (0xc0c0c0c0c0c0c0c,6,[3,0,4,5],false) :=
  mkSlice (w := 2) n93_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s16 : SliceProp true n93_R n93_T (0x3030303030303030,6,[4,5,3,0],false) :=
  mkSlice (w := 4) n93_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s17 : SliceProp true n93_R n93_T (0xc0c0c0c0c0c0c0c0,7,[3,0,4,5],false) :=
  mkSlice (w := 6) n93_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s18 : SliceProp true n93_R n93_T (0x3300330033003300,7,[4,5,2,0],false) :=
  mkSlice (w := 8) n93_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s19 : SliceProp true n93_R n93_T (0xcc00cc00cc00cc00,6,[2,4,5,0],false) :=
  mkSlice (w := 10) n93_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s20 : SliceProp true n93_R n93_T (0x333300003333,4,[0,5,3,2],false) :=
  mkSlice (w := 0) n93_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s21 : SliceProp true n93_R n93_T (0xcccc0000cccc,4,[5,0,3,2],false) :=
  mkSlice (w := 2) n93_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s22 : SliceProp true n93_R n93_T (0x3333000033330000,6,[3,2,5,0],false) :=
  mkSlice (w := 16) n93_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s23 : SliceProp true n93_R n93_T (0xc0c00000c0c0000,3,[3,0,5],false) :=
  mkSlice (w := 18) n93_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s24 : SliceProp true n93_R n93_T (0x33333333,4,[0,4,3,2],false) :=
  mkSlice (w := 0) n93_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s25 : SliceProp true n93_R n93_T (0xcccccccc,4,[4,0,3,2],false) :=
  mkSlice (w := 2) n93_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s26 : SliceProp true n93_R n93_T (0x3333333300000000,6,[3,2,4,0],false) :=
  mkSlice (w := 32) n93_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s27 : SliceProp true n93_R n93_T (0xc0c0c0c00000000,3,[3,0,4],false) :=
  mkSlice (w := 34) n93_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s28 : SliceProp true n93_R n93_T (0x300030003000300,5,[0,4,5],false) :=
  mkSlice (w := 8) n93_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s29 : SliceProp true n93_R n93_T (0xf000f000f000f000,6,[1,4,5,0],false) :=
  mkSlice (w := 12) n93_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s30 : SliceProp true n93_R n93_T (0xf0f00000f0f0,4,[1,5,0,3],false) :=
  mkSlice (w := 4) n93_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s31 : SliceProp true n93_R n93_T (0x303000003030000,3,[3,0,5],false) :=
  mkSlice (w := 16) n93_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s32 : SliceProp true n93_R n93_T (0xf0f00000f0f00000,6,[3,1,0,5],false) :=
  mkSlice (w := 20) n93_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s33 : SliceProp true n93_R n93_T (0xf0f0f0f0,4,[1,4,0,3],false) :=
  mkSlice (w := 4) n93_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s34 : SliceProp true n93_R n93_T (0x303030300000000,3,[3,0,4],false) :=
  mkSlice (w := 32) n93_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s35 : SliceProp true n93_R n93_T (0xf0f0f0f000000000,6,[3,1,0,4],false) :=
  mkSlice (w := 36) n93_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s36 : SliceProp true n93_R n93_T (0xff000000ff00,4,[5,1,0,2],false) :=
  mkSlice (w := 8) n93_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s37 : SliceProp true n93_R n93_T (0xff000000ff000000,4,[0,5,2,1],true) :=
  mkSlice (w := 24) n93_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s38 : SliceProp true n93_R n93_T (0xff00ff00,4,[4,1,0,2],false) :=
  mkSlice (w := 8) n93_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s39 : SliceProp true n93_R n93_T (0xff00ff0000000000,4,[0,4,2,1],true) :=
  mkSlice (w := 40) n93_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s40 : SliceProp true n93_R n93_T (0xffff0000,4,[1,0,3,2],false) :=
  mkSlice (w := 16) n93_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s41 : SliceProp true n93_R n93_T (0xffff00000000,4,[1,0,3,2],false) :=
  mkSlice (w := 32) n93_B n51_B n51_L (by decide +kernel)
def n93_Z : List SliceD := [(0x5555555555555555,6,[3,4,5,1,2],false),(0x3333333333333333,9,[4,5,3,2,0],false),(0xcccccccccccccccc,8,[3,2,0,4,5],false),(0xffff0000ffff,6,[5,1,0,3,2],false),(0xffffffff,6,[4,1,0,3,2],false),(0x9999999999999999,10,[3,2,0,4,5],false),(0x1111111111111111,5,[3,4,5,2],false),(0x8888888888888888,5,[4,5,2,3],true),(0x5050505050505050,5,[3,1,4,5],false),(0xa0a0a0a0a0a0a0a0,5,[4,5,3,1],true),(0xaa55aa55aa55aa55,6,[0,1,2,4,5],false),(0x5500550055005500,5,[4,5,1,2],false),(0xaa00aa00aa00aa00,5,[4,5,2,1],true),(0xaaaa5555aaaa5555,7,[3,1,2,0,5],false),(0xaaaaaaaa55555555,7,[3,1,2,0,4],false),(0xc0c0c0c0c0c0c0c,6,[3,0,4,5],false),(0x3030303030303030,6,[4,5,3,0],false),(0xc0c0c0c0c0c0c0c0,7,[3,0,4,5],false),(0x3300330033003300,7,[4,5,2,0],false),(0xcc00cc00cc00cc00,6,[2,4,5,0],false),(0x333300003333,4,[0,5,3,2],false),(0xcccc0000cccc,4,[5,0,3,2],false),(0x3333000033330000,6,[3,2,5,0],false),(0xc0c00000c0c0000,3,[3,0,5],false),(0x33333333,4,[0,4,3,2],false),(0xcccccccc,4,[4,0,3,2],false),(0x3333333300000000,6,[3,2,4,0],false),(0xc0c0c0c00000000,3,[3,0,4],false),(0x300030003000300,5,[0,4,5],false),(0xf000f000f000f000,6,[1,4,5,0],false),(0xf0f00000f0f0,4,[1,5,0,3],false),(0x303000003030000,3,[3,0,5],false),(0xf0f00000f0f00000,6,[3,1,0,5],false),(0xf0f0f0f0,4,[1,4,0,3],false),(0x303030300000000,3,[3,0,4],false),(0xf0f0f0f000000000,6,[3,1,0,4],false),(0xff000000ff00,4,[5,1,0,2],false),(0xff000000ff000000,4,[0,5,2,1],true),(0xff00ff00,4,[4,1,0,2],false),(0xff00ff0000000000,4,[0,4,2,1],true),(0xffff0000,4,[1,0,3,2],false),(0xffff00000000,4,[1,0,3,2],false)]
theorem n93_Z_ok : ∀ s ∈ n93_Z, SliceProp true n93_R n93_T s := by
  simp only [n93_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n93_s0
  · exact n93_s1
  · exact n93_s2
  · exact n93_s3
  · exact n93_s4
  · exact n93_s5
  · exact n93_s6
  · exact n93_s7
  · exact n93_s8
  · exact n93_s9
  · exact n93_s10
  · exact n93_s11
  · exact n93_s12
  · exact n93_s13
  · exact n93_s14
  · exact n93_s15
  · exact n93_s16
  · exact n93_s17
  · exact n93_s18
  · exact n93_s19
  · exact n93_s20
  · exact n93_s21
  · exact n93_s22
  · exact n93_s23
  · exact n93_s24
  · exact n93_s25
  · exact n93_s26
  · exact n93_s27
  · exact n93_s28
  · exact n93_s29
  · exact n93_s30
  · exact n93_s31
  · exact n93_s32
  · exact n93_s33
  · exact n93_s34
  · exact n93_s35
  · exact n93_s36
  · exact n93_s37
  · exact n93_s38
  · exact n93_s39
  · exact n93_s40
  · exact n93_s41
def n93_C : List (Nat × List (Nat × Nat × Nat)) := [(30,[]),(21,[]),(36,[]),(31,[]),(23,[]),(0,[]),(37,[]),(25,[]),(39,[]),(8,[]),(11,[]),(33,[]),(38,[]),(6,[]),(7,[]),(3,[]),(4,[]),(5,[(0,1,2)]),(5,[(2,1,2)]),(5,[(0,0,2)]),(5,[(2,0,2)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(5,[(2,1,3)]),(5,[(2,1,4)]),(5,[(2,0,3)]),(5,[(2,0,4)]),(5,[(1,3,4)]),(5,[]),(5,[(1,1,2)]),(5,[(3,1,2)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(5,[(0,2,3)]),(5,[(1,2,3)]),(5,[(2,2,3)]),(5,[(3,2,3)]),(5,[(0,2,4)]),(5,[(1,2,4)]),(5,[(2,2,4)]),(5,[(3,0,1)]),(5,[(0,1,3)]),(5,[(3,1,3)]),(5,[(0,1,4)]),(5,[(1,1,4)]),(5,[(0,0,3)]),(5,[(3,0,3)]),(5,[(0,0,4)]),(5,[(1,0,4)]),(5,[(0,3,4)]),(5,[(2,3,4)]),(5,[(3,3,4)]),(16,[]),(28,[]),(9,[]),(22,[]),(41,[]),(26,[]),(17,[]),(0,[(3,3,4)]),(5,[(0,1,2),(2,1,2)]),(11,[(3,2,3)]),(5,[(2,1,2),(3,1,2)]),(32,[]),(35,[]),(5,[(0,3,4),(2,1,2)]),(20,[]),(16,[(0,0,1)]),(28,[(0,1,2)]),(32,[(2,1,3)]),(32,[(1,2,3)]),(40,[(3,0,3)]),(41,[(3,0,3)]),(27,[]),(15,[(0,2,3)]),(40,[]),(5,[(0,1,2),(0,3,4)]),(15,[]),(12,[]),(5,[(0,3,4),(0,1,2)]),(32,[(2,2,3)]),(5,[(2,1,2),(0,3,4)]),(10,[]),(18,[(2,0,3)]),(12,[(2,2,3)]),(28,[(3,0,1)]),(18,[]),(16,[(0,2,3)]),(32,[(0,0,2)]),(35,[(0,0,2)]),(2,[(0,0,2)]),(5,[(0,3,4),(2,0,2)]),(18,[(0,0,1),(1,3,4)]),(18,[(0,0,1)]),(5,[(0,0,2),(0,3,4)]),(17,[(0,0,1)]),(15,[(0,0,1)]),(26,[(0,0,3)]),(5,[(0,0,2),(2,3,4)]),(22,[(0,0,3)]),(5,[(0,0,2),(3,3,4)]),(22,[(2,0,3)]),(18,[(0,0,1),(1,0,1)]),(16,[(1,0,1)]),(5,[(1,3,4),(2,0,2)]),(18,[(1,0,1)]),(5,[(0,0,2),(1,3,4)]),(18,[(2,0,1)]),(34,[]),(5,[(2,3,4),(2,0,2)]),(5,[(2,3,4),(0,0,2)]),(18,[(0,0,3)]),(28,[(0,0,1)]),(7,[(0,2,3)]),(32,[(2,0,2)]),(35,[(2,0,2)]),(16,[(2,2,3)]),(29,[]),(5,[(3,1,2),(2,0,5)]),(5,[(0,0,1),(1,0,2)]),(2,[(3,1,2),(2,0,5)]),(32,[(2,0,1),(1,3,4)]),(32,[(2,0,1)]),(6,[(0,0,3)]),(22,[(0,0,1),(2,0,3)]),(10,[(0,0,2)]),(29,[(0,1,2)]),(0,[(0,0,4)]),(15,[(2,0,1)]),(18,[(0,0,1),(1,2,4)]),(26,[(2,0,3),(0,0,1)]),(22,[(2,0,3),(0,0,1)]),(29,[(0,1,2),(1,1,2)]),(29,[(1,1,2)]),(29,[(2,1,2)]),(5,[(0,3,4),(0,0,2)]),(18,[(0,0,1),(2,3,4)]),(5,[(2,0,2),(0,3,4)]),(17,[(2,0,1)]),(19,[]),(26,[(2,0,3)]),(5,[(2,0,2),(2,3,4)]),(5,[(2,0,2),(3,3,4)]),(18,[(1,0,1),(0,0,1)]),(5,[(1,3,4),(0,0,2)]),(5,[(2,0,2),(1,3,4)]),(18,[(0,1,3)]),(28,[(0,0,2)]),(2,[(0,2,4),(2,0,5)]),(11,[(0,2,3)]),(32,[(0,2,3),(2,0,4)]),(0,[(2,0,3)]),(8,[(2,0,1)]),(29,[(0,2,3)]),(0,[(2,0,3),(0,4,5)]),(26,[(0,0,1),(2,0,3)]),(15,[(0,1,3),(2,0,4)]),(35,[(0,2,3),(2,0,4)]),(0,[(2,0,2)]),(26,[(0,2,3),(2,0,4)]),(5,[(0,3,4),(2,2,5)]),(5,[(0,2,4),(1,3,5)]),(24,[]),(18,[(0,0,3),(2,1,4)]),(1,[(0,1,4),(2,0,5)]),(8,[(0,0,1)]),(35,[(3,2,3)]),(18,[(0,1,3),(2,0,4)]),(29,[(0,2,3),(2,1,4)]),(0,[(2,0,4)]),(7,[(3,2,3)]),(6,[(2,0,3)]),(26,[(2,2,3)]),(13,[]),(1,[(0,0,4)]),(2,[(0,2,3)]),(16,[(0,0,3)]),(26,[(2,0,1)]),(0,[(3,3,4),(2,0,5)]),(22,[(2,0,1)]),(39,[(2,2,3)]),(37,[(2,2,3)]),(32,[(3,2,3)]),(8,[(0,0,2)]),(0,[(3,3,4),(0,0,1)]),(8,[(2,0,2)]),(8,[(0,0,3)]),(35,[(0,2,3)]),(29,[(0,1,3)]),(22,[(0,0,1)]),(5,[(0,0,1),(2,2,3)]),(26,[(0,0,1)]),(15,[(0,1,2)]),(5,[(2,0,1),(2,2,3)]),(2,[(2,0,1),(0,2,3)]),(26,[(0,2,3)]),(0,[(0,0,1)]),(5,[(1,0,2),(0,3,5)]),(6,[(2,0,2)]),(8,[(2,0,3)]),(18,[(0,1,3),(1,0,4)]),(0,[(0,0,2)]),(16,[(3,1,2)]),(9,[(2,2,3)]),(35,[(2,0,1)]),(32,[(0,0,1)]),(29,[(1,1,3)]),(35,[(0,0,1)]),(5,[(0,0,1),(3,2,3)]),(26,[(0,0,2)]),(35,[(0,0,3)]),(22,[(0,0,2)]),(32,[(0,0,3)]),(26,[(1,2,3)]),(22,[(1,2,3)]),(22,[(2,0,2)]),(32,[(2,0,3)]),(5,[(0,2,3),(1,4,5)]),(29,[(3,1,3)]),(14,[]),(6,[(0,0,1)]),(5,[(3,2,3),(1,4,5)]),(28,[(2,0,2)]),(14,[(2,0,1)]),(5,[(0,0,1),(0,2,4)]),(14,[(0,0,2)]),(29,[(3,2,3)]),(16,[(3,0,2)]),(22,[(3,2,3)]),(0,[(2,0,1)]),(26,[(2,0,2)]),(6,[(0,0,2)]),(18,[(2,1,3)]),(28,[(3,0,2)]),(5,[(0,3,4),(1,2,5)]),(18,[(2,0,3),(2,1,4)]),(1,[(2,1,4),(2,0,5)]),(28,[(3,0,2),(2,1,3)]),(29,[(2,2,3),(2,1,4)]),(28,[(3,0,1),(2,2,3)]),(18,[(2,1,3),(2,0,4)]),(1,[(2,0,4)]),(16,[(2,0,3)]),(9,[(0,2,3)]),(13,[(3,1,2),(2,0,5)]),(13,[(3,1,2)]),(12,[(0,2,3)]),(29,[(2,1,3)]),(7,[(3,1,2)]),(13,[(2,0,1)]),(5,[(0,0,1),(1,2,3)]),(13,[(0,0,2)]),(5,[(2,0,1),(1,2,3)]),(13,[(2,0,2)]),(18,[(2,1,3),(1,0,4)]),(1,[]),(2,[]),(5,[(2,1,2),(2,0,5)]),(5,[(0,0,1),(0,2,5)]),(5,[(0,0,2),(2,1,5)]),(5,[(0,0,1),(3,2,5)]),(5,[(0,0,1),(2,1,2)]),(5,[(2,1,2),(2,0,1)]),(29,[(0,1,2),(2,0,4)]),(7,[(3,0,2)]),(5,[(2,1,2),(1,1,4)]),(5,[(2,1,4),(2,1,2)]),(16,[(0,0,2)]),(5,[(0,0,3),(2,1,2)]),(5,[(0,0,3),(0,1,2)]),(5,[(2,1,2),(0,0,3)]),(5,[(2,1,2),(2,0,3)]),(5,[(2,1,2),(3,0,3)]),(28,[(2,1,2)]),(2,[(0,3,4)]),(35,[(2,1,3)]),(2,[(0,3,4),(2,2,5)]),(5,[(2,1,2),(2,3,4)]),(5,[(2,1,2),(3,3,4)]),(17,[(0,2,3)]),(28,[(0,1,2),(1,1,2)]),(2,[(1,3,4),(0,3,4)]),(28,[(1,1,2)]),(22,[(0,0,1),(1,2,4)]),(26,[(0,0,1),(1,2,4)]),(28,[(1,1,2),(0,1,2)]),(29,[(1,1,2),(0,1,2)]),(29,[(1,1,2),(0,0,4)]),(5,[(0,0,1),(0,3,4)]),(29,[(0,1,2),(1,0,4)]),(5,[(0,3,4),(2,0,1)]),(5,[(0,0,1),(2,3,4)]),(5,[(0,0,1),(3,3,4)]),(5,[(1,3,4),(2,0,1)]),(5,[(0,0,1),(1,3,4)]),(5,[(2,3,4),(2,0,1)]),(2,[(2,0,1)]),(5,[(0,3,4),(0,0,1)]),(22,[(2,0,1),(1,2,4)]),(5,[(2,0,1),(0,3,4)]),(17,[(0,2,3),(2,1,4)]),(2,[(2,0,1),(0,3,4)]),(5,[(2,0,1),(2,3,4)]),(5,[(2,0,1),(3,3,4)]),(5,[(1,1,2),(3,4,5)]),(5,[(3,1,2),(1,3,5)]),(5,[(0,3,4),(2,1,5)]),(5,[(3,1,3),(1,4,5)]),(18,[(1,0,3)]),(18,[(3,1,3)]),(2,[(0,0,3)]),(5,[(0,3,4),(2,0,5)]),(5,[(0,0,3),(3,3,4)]),(5,[(0,0,4),(1,3,5)]),(5,[(0,0,4),(2,3,4)]),(5,[(2,3,4),(2,0,5)]),(5,[(0,3,4),(2,0,3)]),(5,[(1,0,4),(0,3,5)]),(5,[(2,3,4),(0,0,4)]),(5,[(2,3,4),(2,0,4)]),(5,[(1,0,2),(3,4,5)]),(5,[(3,0,2),(1,3,5)]),(5,[(3,0,3),(1,4,5)]),(22,[(1,0,2)]),(32,[(1,0,3)]),(5,[(2,0,4),(0,3,4)]),(22,[(3,2,3),(2,1,2)]),(35,[(1,1,3)]),(22,[(2,1,2)]),(26,[(2,1,2)]),(5,[(2,0,4),(2,3,4)]),(1,[(0,0,1),(1,4,5)]),(1,[(0,0,1),(2,4,5)]),(32,[(2,2,3),(1,1,3)]),(30,[(0,0,1)]),(22,[(2,1,2),(3,2,3)]),(1,[(0,0,1)]),(32,[(1,1,3)]),(32,[(1,1,3),(0,0,4)]),(2,[(0,3,4),(1,3,4)]),(19,[(0,1,2),(1,1,2)]),(1,[(0,0,1),(1,3,5)]),(2,[(0,3,4),(1,1,5)]),(22,[(1,1,2)]),(19,[(0,1,2),(1,0,4)]),(22,[(1,1,2),(0,0,4)]),(1,[(0,0,1),(2,3,5)]),(22,[(2,1,2),(2,0,4)]),(5,[(0,3,4),(1,1,5)]),(5,[(0,3,4),(2,0,4)]),(2,[(0,3,4),(2,0,5)]),(22,[(2,0,2),(1,3,4)]),(32,[(2,0,1),(3,3,4)]),(22,[(2,0,1),(3,2,4)]),(5,[(0,3,4),(1,3,4)]),(19,[(1,1,2),(0,1,2)]),(5,[(1,3,4),(0,2,5)]),(5,[(3,2,4),(1,3,5)]),(5,[(1,3,4),(3,2,5)]),(5,[(1,3,4),(0,0,5)]),(5,[(2,0,3),(3,4,5)]),(5,[(0,0,3),(1,4,5)]),(5,[(1,2,3),(3,4,5)]),(5,[(2,2,4),(1,3,5)]),(5,[(3,3,4),(2,0,5)]),(18,[(3,0,1)]),(5,[(2,0,4),(1,3,5)])]
def n93_t : Tabs := (n93_C.map (mkCut true n93_Z),[],[[],[4]],[1,3,5,7,9,11,17,19,21,23,24,25,26,27,30,31,33,35,37,39,40,41,42,43,46,47,56,58,60,62],[0,2,4,6,8,10,12,13,14,15,16,18,20,22,28,29,32,34,36,38,44,45,48,49,50,51,52,53,54,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_tp : TabsP true n93_R n93_T n93_t :=
  mkTabsP (cutsGood n93_Z_ok (by decide +kernel)) (by decide +kernel)
def n93_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x40000000,0x80000000,0x200000000,0x800000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n93_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x10000000,0x20000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n93_C16 := toC16 n93_t.cuts
def n93_K16 := toC16 (n93_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_cfg : DagCfg true n93_R n93_T n93_E n93_t 367 367 17179869183 30 34 17179869184 0x4000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n93_PM n93_QM n93_C16 n93_K16 := mkDagCfg n93_B n93_tp (by decide +kernel)
def n93_d4_0 : List (List Nat) := [[w17,w137,w215,w257,w303],[w17,w25,w137,w185,w257],[w98,w154,w195,w209,w281],[w17,w98,w209,w303,w312],[w17,w24,w98,w185,w312],[w29,w154,w213,w258,w281],[w154,w209,w257,w281,w290],[w23,w154,w209,w258,w281],[w51,w154,w195,w258,w281],[w154,w195,w258,w281,w305],[w17,w154,w209,w257,w303],[w17,w24,w154,w185,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l4_0 : LevelN true n93_T 4 n93_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0x7ab5047a]) n93_cfg (LevelN_nil true n93_T 3) rfl rfl (by decide +kernel)
def n93_d4_1 : List (List Nat) := [[w76,w154,w257,w281,w305],[w27,w154,w185,w257,w305],[w159,w185,w209,w257,w281],[w148,w185,w209,w257,w281],[w17,w25,w154,w258,w304],[w27,w154,w215,w253,w281],[w27,w154,w215,w258,w292]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l4_1 : LevelN true n93_T 4 n93_d4_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 512 7 [0x14e]) n93_cfg (LevelN_nil true n93_T 3) rfl rfl (by decide +kernel)
def n93_d4 : List (List Nat) := (n93_d4_0 ++ n93_d4_1)
theorem n93_l4 : LevelN true n93_T 4 n93_d4 := (LevelN_append n93_l4_0 n93_l4_1)
def n93_x4 := toC16 n93_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len4 : 19 = n93_d4.length := by decide +kernel
def n93_d5_0 : List (List Nat) := [[w154,w258,w287,w291,w298,w307],[w154,w185,w215,w257,w281,w299],[w13,w154,w185,w215,w257,w281],[w137,w185,w215,w257,w281,w301],[w17,w137,w215,w258,w303,w312],[w17,w25,w137,w185,w258,w312],[w17,w137,w185,w215,w257,w281],[w137,w154,w215,w257,w281,w303],[w25,w137,w154,w185,w257,w281],[w76,w137,w154,w215,w257,w281],[w98,w154,w209,w287,w290,w307],[w73,w98,w154,w209,w281,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_0 : LevelN true n93_T 5 n93_d5_0 :=
  levelStep_fast (nl := 19) (nx := n93_x4) (hintWords 512 7 [0x1e6e16fb85bee16f,0xf571]) n93_cfg n93_l4 n93_len4 rfl (by decide +kernel)
def n93_d5_1 : List (List Nat) := [[w98,w154,w195,w209,w287,w307],[w98,w185,w287,w301,w305,w307],[w24,w98,w185,w287,w301,w307],[w98,w185,w209,w281,w301,w312],[w17,w98,w209,w287,w303,w307],[w17,w98,w185,w287,w305,w307],[w17,w24,w98,w185,w287,w307],[w17,w98,w185,w209,w281,w312],[w98,w154,w287,w303,w305,w307],[w98,w154,w209,w281,w303,w312],[w98,w154,w185,w281,w305,w312],[w24,w98,w154,w185,w281,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_1 : LevelN true n93_T 5 n93_d5_1 :=
  levelStep_fast (nl := 19) (nx := n93_x4) (hintWords 512 7 [0x5cee573b95c4f67a,0x2e772]) n93_cfg n93_l4 n93_len4 rfl (by decide +kernel)
def n93_d5_2 : List (List Nat) := [[w29,w98,w154,w185,w209,w281],[w154,w215,w258,w294,w303,w312],[w154,w185,w254,w287,w294,w307],[w25,w154,w185,w258,w294,w312],[w17,w98,w215,w258,w303,w312],[w17,w25,w98,w185,w258,w312],[w17,w28,w98,w185,w215,w312],[w107,w154,w192,w209,w287,w307],[w147,w154,w192,w209,w287,w307],[w17,w25,w77,w154,w258,w312],[w7,w17,w154,w215,w258,w312],[w21,w29,w154,w215,w258,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_2 : LevelN true n93_T 5 n93_d5_2 :=
  levelStep_fast (nl := 19) (nx := n93_x4) (hintWords 512 7 [0x4ba5cee772]) n93_cfg n93_l4 n93_len4 rfl (by decide +kernel)
def n93_d5_3 : List (List Nat) := [[w154,w209,w258,w281,w290,w312],[w154,w195,w209,w258,w281],[w73,w154,w209,w257,w281],[w29,w73,w154,w209,w258,w281],[w154,w185,w209,w257,w281,w301],[w154,w209,w248,w287,w303,w307],[w154,w185,w248,w287,w305,w307],[w24,w154,w185,w248,w287,w307],[w154,w185,w209,w248,w281,w312],[w17,w154,w209,w258,w303,w312],[w17,w24,w154,w185,w258,w312],[w17,w154,w185,w209,w257,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_3 : LevelN true n93_T 5 n93_d5_3 :=
  levelStep_fast (nl := 19) (nx := n93_x4) (hintWords 512 7 [0x5c63b77025daea04,0x1008432181008b5,0x1009783d012ec04,0x5d486cd020100804,0x123cb55ac780804,0x5e6f573bcdc99b76,0x17a]) n93_cfg n93_l4 n93_len4 rfl (by decide +kernel)
def n93_d5_4 : List (List Nat) := [[w154,w209,w257,w281,w303],[w154,w185,w257,w281,w305],[w24,w154,w185,w257,w281],[w136,w154,w185,w209,w257,w281],[w97,w154,w185,w209,w257,w281],[w76,w154,w209,w257,w281],[w27,w154,w185,w209,w257,w281],[w8,w29,w154,w209,w258,w281],[w154,w185,w215,w250,w257,w281],[w17,w154,w215,w252,w258,w312],[w17,w154,w215,w257,w258,w303],[w5,w17,w25,w154,w258,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_4 : LevelN true n93_T 5 n93_d5_4 :=
  levelStep_fast (nl := 19) (nx := n93_x4) (hintWords 512 7 [0x19808040100af202,0x8057b8d8100404,0x100802be00a3d1b,0x5e80402020100804,0x100883010080803,0x5f4097b0223c0c04,0x5e6de03be010077e,0x17f]) n93_cfg n93_l4 n93_len4 rfl (by decide +kernel)
def n93_d5_5 : List (List Nat) := [[w17,w154,w185,w247,w258,w312],[w17,w25,w154,w185,w257,w258],[w17,w28,w154,w185,w215,w257],[w25,w154,w258,w281,w304],[w25,w76,w154,w257,w258,w281],[w27,w159,w185,w215,w258,w281],[w27,w148,w185,w215,w258,w281],[w6,w27,w154,w215,w258,w281],[w28,w76,w154,w215,w257,w281],[w27,w76,w154,w215,w258,w281],[w159,w185,w215,w257,w258,w281],[w148,w185,w215,w257,w258,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_5 : LevelN true n93_T 5 n93_d5_5 :=
  levelStep_fast (nl := 19) (nx := n93_x4) (hintWords 512 7 [0x538094e025eae17a,0x462fe0102538034e,0x602be03020100204,0x5f6bf81330100781,0x17e]) n93_cfg n93_l4 n93_len4 rfl (by decide +kernel)
def n93_d5_6 : List (List Nat) := [[w29,w154,w215,w253,w258,w281],[w8,w27,w154,w215,w258,w281],[w29,w159,w185,w215,w258,w281],[w29,w148,w185,w215,w258,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_6 : LevelN true n93_T 5 n93_d5_6 :=
  levelStep_fast (nl := 19) (nx := n93_x4) (hintWords 512 7 [0x57f0180]) n93_cfg n93_l4 n93_len4 rfl (by decide +kernel)
def n93_d5 : List (List Nat) := ((n93_d5_0 ++ (n93_d5_1 ++ n93_d5_2)) ++ ((n93_d5_3 ++ n93_d5_4) ++ (n93_d5_5 ++ n93_d5_6)))
theorem n93_l5 : LevelN true n93_T 5 n93_d5 := (LevelN_append (LevelN_append n93_l5_0 (LevelN_append n93_l5_1 n93_l5_2)) (LevelN_append (LevelN_append n93_l5_3 n93_l5_4) (LevelN_append n93_l5_5 n93_l5_6)))
def n93_x5 := toC16 n93_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len5 : 76 = n93_d5.length := by decide +kernel
def n93_d6_0 : List (List Nat) := [[w128,w154,w258,w281,w287,w291,w307],[w74,w154,w258,w281,w287,w298,w307],[w98,w137,w154,w185,w215,w281,w312],[w154,w215,w258,w287,w299,w303,w307],[w154,w185,w258,w287,w299,w306,w307],[w25,w154,w185,w258,w287,w299,w307],[w154,w185,w215,w258,w281,w299,w312],[w13,w154,w215,w258,w287,w303,w307],[w13,w25,w154,w185,w258,w287,w307],[w13,w154,w185,w215,w258,w281,w312],[w25,w137,w185,w258,w287,w301,w307],[w137,w185,w215,w258,w281,w301,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_0 : LevelN true n93_T 6 n93_d6_0 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x10896f22810896f,0x172b8dc00246]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_1 : List (List Nat) := [[w17,w137,w215,w258,w287,w303,w307],[w17,w25,w137,w185,w258,w287,w307],[w17,w137,w185,w215,w258,w281,w312],[w137,w154,w215,w258,w281,w303,w312],[w25,w137,w154,w185,w258,w281,w312],[w137,w154,w185,w215,w257,w281],[w29,w137,w154,w185,w215,w258,w281],[w76,w137,w154,w215,w257,w287,w307],[w74,w98,w154,w209,w281,w287,w307],[w28,w74,w98,w154,w215,w287,w307],[w73,w98,w154,w209,w281,w287,w307],[w73,w98,w154,w209,w287,w307,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_1 : LevelN true n93_T 6 n93_d6_1 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x5d2e601ba006e601,0x80577ba5dae775,0x1ae370030180804,0x5e0c65831dd6e406,0x1d2f006bb960c776,0x1c86a75049c40071,0xf4e27a38de46a01,0x1c4f57b38de86a75,0xbd1f0f83d]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_2 : List (List Nat) := [[w3,w73,w98,w154,w209,w287,w307],[w98,w185,w209,w281,w287,w301,w307],[w17,w98,w185,w209,w281,w287,w307],[w98,w154,w209,w281,w287,w303,w307],[w98,w154,w185,w281,w287,w305,w307],[w24,w98,w154,w185,w281,w287,w307],[w98,w154,w185,w209,w281,w312],[w154,w215,w258,w287,w294,w303,w307],[w154,w185,w258,w287,w294,w306,w307],[w25,w154,w185,w258,w287,w294,w307],[w154,w185,w215,w258,w281,w294,w312],[w9,w25,w154,w185,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_2 : LevelN true n93_T 6 n93_d6_2 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x5f6f85c389e86a75,0x607007bbf9c6fc7f,0x610f680c1dfce382,0x1d70a3540e0f017c,0x805861aa03037d,0x5f908843e1f0003f,0x20d0683c25e90782,0x62b138841e1f0d85,0x31588]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_3 : List (List Nat) := [[w9,w154,w185,w215,w258,w281,w312],[w25,w98,w185,w258,w287,w301,w307],[w28,w98,w185,w215,w287,w301,w307],[w98,w185,w215,w258,w281,w301,w312],[w17,w98,w215,w258,w287,w303,w307],[w17,w25,w98,w185,w258,w287,w307],[w17,w28,w98,w185,w215,w287,w307],[w17,w98,w185,w215,w258,w281,w312],[w28,w98,w154,w215,w287,w303,w307],[w98,w154,w215,w258,w281,w303,w312],[w28,w98,w154,w185,w287,w306,w307],[w98,w154,w185,w254,w281,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_3 : LevelN true n93_T 6 n93_d6_3 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x5f80201be804037d,0x6370201c6607177f,0x6210001c6e33058b,0xdb123500e131601,0x1c86a753a2281236]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_4 : List (List Nat) := [[w25,w28,w98,w154,w185,w287,w307],[w25,w98,w154,w185,w258,w281,w312],[w28,w98,w154,w185,w215,w281,w312],[w7,w28,w98,w154,w215,w287,w307],[w24,w28,w98,w154,w185,w287,w307],[w4,w28,w98,w154,w185,w287,w307],[w29,w98,w154,w185,w215,w258,w281],[w74,w99,w154,w209,w287,w307],[w73,w99,w154,w209,w287,w307],[w74,w135,w154,w215,w258,w287,w307],[w107,w154,w192,w215,w258,w287,w307],[w74,w107,w154,w209,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_4 : LevelN true n93_T 6 n93_d6_4 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x71801c56180235,0xd40402400071b86,0xf4683dc38006a80,0x24c7600048241295,0x24c683d2391c123b,0xf47a3d1ea54f63d,0x2647a9a49a693098,0xd54a002426d3693,0x3b2391f1d8e]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_5 : List (List Nat) := [[w74,w107,w154,w215,w255,w258,w287],[w73,w107,w154,w209,w258,w287,w307],[w143,w154,w192,w209,w287,w307],[w74,w145,w154,w258,w287,w307],[w74,w154,w215,w258,w273,w287,w307],[w73,w154,w209,w258,w285,w287,w307],[w73,w154,w209,w249,w287,w307],[w73,w154,w209,w258,w284,w287,w307],[w74,w96,w154,w215,w258,w287,w307],[w147,w154,w192,w215,w258,w287,w307],[w74,w147,w154,w209,w258,w287,w307],[w1,w74,w154,w160,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_5 : LevelN true n93_T 6 n93_d6_5 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x29408041e810eb8e,0x114a70020d14ab0,0x1c3b44924a94e2a5,0x12016a5020114aa5,0x2c164805920e070,0x2d400b62402c00b5,0x100804021d59e01,0x2d4083d1ea680804,0x11b4b55a8116a3d,0x294004824810eacf,0x3b88e47c7bb71e35,0x1c0e0b2401c0047,0x1de07]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_6 : List (List Nat) := [[w73,w147,w154,w209,w258,w287,w307],[w104,w154,w192,w209,w287,w307],[w74,w105,w154,w258,w287,w307],[w74,w154,w215,w258,w267,w287,w307],[w154,w192,w209,w281,w287,w307],[w154,w209,w258,w281,w287,w291,w307],[w154,w215,w258,w287,w291,w301,w307],[w17,w154,w215,w258,w287,w291,w307],[w25,w154,w258,w287,w291,w307],[w28,w154,w215,w258,w287,w291,w307],[w25,w74,w154,w258,w287,w301,w307],[w17,w25,w74,w154,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_6 : LevelN true n93_T 6 n93_d6_6 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x1008ed77010eb8f,0x1c4aa041a1c5e471,0x76c924938a954a04,0x2c08a502294aa71,0x2c900b5a155f048,0x2956a00058016a0b,0x10c68431a1c54a71,0x1088042190c8643,0x1240804021249244,0x11408448381092cd,0x1100044001100044,0x40001008040200,0x1c8601228040e07,0x48a07008040313,0xd00200220040201,0x4000100001,80]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_7 : List (List Nat) := [[w22,w28,w154,w215,w258,w287,w307],[w25,w77,w154,w258,w287,w301,w307],[w77,w154,w215,w258,w281,w301,w312],[w17,w25,w77,w154,w258,w287,w307],[w17,w77,w154,w215,w258,w281,w312],[w25,w77,w154,w258,w281,w312],[w29,w77,w154,w215,w258,w281],[w154,w209,w258,w281,w287,w290,w307],[w154,w209,w258,w287,w290,w307],[w73,w154,w209,w258,w281,w312],[w154,w195,w209,w258,w287,w307],[w73,w154,w209,w257,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_7 : LevelN true n93_T 6 n93_d6_7 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x64323901a1100201,0x40204010080801,0x6400204008040202,0xb2401020040402,0x8027a008040c02,0x41c0201010080201,0x5e489072264c0844,0x120e048dc6cf279,0xd0684422472391b,0x3359a04020108844,0x6500804020100993,0x478f404bd4610804,0x132a048c2d56a04,0x5ee351f020132c04,0xd008bd020116a04,0x2d56a7a020100834,0x1009942481168b4,0xd19a04020100804,0x2f56a04389c50a04,0x1168b45aad408b5,0x20132a49]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_8 : List (List Nat) := [[w154,w185,w258,w287,w301,w305,w307],[w24,w154,w185,w258,w287,w301,w307],[w154,w185,w209,w258,w281,w301,w312],[w154,w185,w209,w248,w281,w287,w307],[w17,w154,w209,w258,w287,w303,w307],[w17,w154,w185,w258,w287,w305,w307],[w17,w24,w154,w185,w258,w287,w307],[w17,w154,w185,w209,w258,w281,w312],[w154,w258,w287,w303,w305,w307],[w154,w209,w258,w281,w303,w312],[w154,w185,w258,w281,w305,w312],[w24,w154,w185,w258,w281,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_8 : LevelN true n93_T 6 n93_d6_8 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x664f798cbdfafb7c,0xb397fcc00b379a,0xb3b81cd00b0199,0x60c059ecee73059b,0x80002010080402,0x6700584011124202,0x80804010080000,0x80402cf8100402,0x6140404020100404,0x46d091b010080402,0x46c040001008051b,0x46c04040100805a0,0x100000020100804,0x8059d016180402,0x6840802020100402,0x20080402]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_9 : List (List Nat) := [[w154,w185,w209,w257,w281],[w29,w154,w185,w209,w258,w281],[w136,w154,w185,w209,w257,w287,w307],[w97,w154,w185,w209,w257,w287,w307],[w76,w154,w209,w257,w287,w307],[w154,w185,w258,w287,w289,w301,w307],[w17,w154,w185,w258,w287,w289,w307],[w2,w17,w154,w215,w258,w287,w303],[w2,w17,w25,w154,w185,w258,w287],[w17,w154,w185,w215,w258,w301,w312],[w25,w154,w169,w258,w287,w301,w307],[w19,w25,w154,w258,w287,w301,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_9 : LevelN true n93_T 6 n93_d6_9 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x47a3c04018100803,0x65c05a30301b4404,0x1008045e810059e,0x6900806032f40795,0x1004bd01e7c0802,0x13411e010fc0c06,0x2f405a50300805a1,0x61c04020300805a6,0x4020100b2cbd,0x20c0da23e8080400,0x180c04020134671,0x1b4808030100c71,0x1a3390a006]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_10 : List (List Nat) := [[w5,w25,w154,w258,w287,w301,w307],[w154,w185,w247,w258,w287,w301,w307],[w25,w154,w181,w258,w287,w301,w307],[w25,w154,w185,w250,w258,w287,w307],[w28,w154,w185,w215,w250,w287,w307],[w154,w185,w215,w250,w258,w281,w312],[w154,w185,w215,w257,w258,w281,w301],[w154,w215,w248,w258,w287,w303,w307],[w25,w154,w185,w248,w258,w287,w307],[w28,w154,w185,w215,w248,w287,w307],[w154,w185,w215,w248,w258,w281,w312],[w17,w154,w215,w252,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_10 : LevelN true n93_T 6 n93_d6_10 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x65ee5a7008000800,0x66c039acd66005a7,0x1a8]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_11 : List (List Nat) := [[w17,w154,w215,w258,w303,w312],[w17,w25,w154,w169,w258,w287,w307],[w17,w19,w25,w154,w258,w287,w307],[w5,w17,w25,w154,w258,w287,w307],[w17,w154,w185,w247,w258,w287,w307],[w17,w25,w154,w181,w258,w287,w307],[w17,w25,w154,w185,w258,w312],[w17,w28,w154,w185,w215,w258,w312],[w17,w154,w185,w215,w257,w258,w281],[w28,w154,w215,w252,w287,w307],[w154,w215,w252,w258,w281,w312],[w154,w215,w257,w258,w281,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_11 : LevelN true n93_T 6 n93_d6_11 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x5cdc8e42100c0201,0x53738e472108858b,0x391c9a9c8ea29b4d,0x6a800000251a8ce4,0x53c0201000028dab,0x6af3baaa3000014f,0x51b2146a351b1974,0x6373b910151b5946,0x6b33da9ba80ae3ad,0x6a004010100805ad,0x40402010080804,0x804d3210080401,0x80576698080402,0x80402cf80809a9,0x8040225d46a202,0x804020100aa866,55]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_12 : List (List Nat) := [[w28,w154,w185,w254,w287,w307],[w5,w25,w154,w258,w281,w312],[w28,w154,w185,w247,w287,w307],[w154,w185,w247,w258,w281,w312],[w25,w154,w185,w257,w258,w281],[w27,w154,w185,w215,w258,w281],[w28,w154,w185,w215,w257,w281],[w7,w13,w154,w215,w258,w287,w307],[w13,w24,w154,w185,w258,w287,w307],[w9,w24,w154,w185,w258,w287,w307],[w136,w154,w185,w215,w257,w258,w281],[w97,w154,w185,w215,w257,w258,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_12 : LevelN true n93_T 6 n93_d6_12 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0x1f80002010086c02,0x4031800800027e,0x135c04008040245,0x11c0001000000800,0x80801024635401,0x6ac0000000000002,0x56c0000010080000,0x8015b,0x123b48ad8000402,0x5dc043f0100b4202,0x805afa46b00402,0x804020112c0402,0x897b26bec76002,0x804026c35c0406,0xae202010080402,0x805a1020080402,0x35f5a02010080c02,0x80402016cdaed8,0x194c7a232e680406,0x1a3]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6_13 : List (List Nat) := [[w76,w154,w215,w257,w258,w281],[w27,w154,w185,w215,w257,w258,w281],[w16,w29,w154,w185,w215,w258,w281],[w11,w29,w154,w185,w215,w258,w281],[w8,w29,w154,w215,w258,w281],[w27,w29,w154,w185,w215,w258,w281],[w154,w185,w215,w243,w258,w281],[w76,w136,w154,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l6_13 : LevelN true n93_T 6 n93_d6_13 :=
  levelStep_fast (nl := 76) (nx := n93_x5) (hintWords 512 7 [0xdc0c37030dcf47a,0x6900c04035e2c68f,0x180c06d79e80c06,0x58c6fb6daecc0db4,0x391ac06d2ed1ae4b,0x6dc03510092c02d6,0x4964bdc0dc0201,0x10b75b900806a3a6,0x351a64bdc35c0c01,0x8040201008964b,0x80402258080402,0x1940402]) n93_cfg n93_l5 n93_len5 rfl (by decide +kernel)
def n93_d6 : List (List Nat) := (((n93_d6_0 ++ (n93_d6_1 ++ n93_d6_2)) ++ ((n93_d6_3 ++ n93_d6_4) ++ (n93_d6_5 ++ n93_d6_6))) ++ ((n93_d6_7 ++ (n93_d6_8 ++ n93_d6_9)) ++ ((n93_d6_10 ++ n93_d6_11) ++ (n93_d6_12 ++ n93_d6_13))))
theorem n93_l6 : LevelN true n93_T 6 n93_d6 := (LevelN_append (LevelN_append (LevelN_append n93_l6_0 (LevelN_append n93_l6_1 n93_l6_2)) (LevelN_append (LevelN_append n93_l6_3 n93_l6_4) (LevelN_append n93_l6_5 n93_l6_6))) (LevelN_append (LevelN_append n93_l6_7 (LevelN_append n93_l6_8 n93_l6_9)) (LevelN_append (LevelN_append n93_l6_10 n93_l6_11) (LevelN_append n93_l6_12 n93_l6_13))))
def n93_x6 := toC16 n93_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len6 : 164 = n93_d6.length := by decide +kernel
def n93_d7_0 : List (List Nat) := [[w74,w128,w154,w258,w281,w287,w307],[w154,w185,w215,w258,w281,w287,w298,w307],[w154,w185,w215,w258,w281,w287,w293,w307],[w98,w137,w154,w185,w215,w281,w287,w307],[w98,w137,w154,w185,w215,w287,w307,w312],[w3,w98,w137,w154,w185,w215,w287,w307],[w74,w110,w154,w215,w258,w287,w307],[w74,w137,w154,w215,w258,w281,w287,w307],[w154,w185,w215,w258,w281,w287,w299,w307],[w13,w154,w185,w215,w258,w281,w287,w307],[w137,w185,w215,w258,w281,w287,w301,w307],[w17,w137,w185,w215,w258,w281,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_0 : LevelN true n93_T 7 n93_d7_0 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 512 7 [0x1088442190c8441,0xd01c44020d2de34,0x11000002190c8643,0x1100836b80d80844,0xec90482391c6c3b,0xf4883d22038760e,0x109249201107e44,0x5c008491f9240804,0x1180801220d8884a,0x140080122024884a,0x341c05070149c01,0x341452035c46a09,0x4020100806e20e,0x402012a0040001,0x240001008ec0204,0x408011a8000201,0x1c024900804020e,0x400541d804003b,0x38ae54009200001,0x38023b2a0040044,0x5ccb9722c0d4123b,0x241b76275d40b74,0xd8b80e00806f177,0x4020e00de80b79,0x17dbe0241b7b]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_1 : List (List Nat) := [[w137,w154,w215,w258,w281,w287,w303,w307],[w137,w154,w185,w258,w281,w287,w306,w307],[w25,w137,w154,w185,w258,w281,w287,w307],[w137,w154,w185,w215,w258,w281,w312],[w137,w154,w185,w215,w257,w287,w307],[w74,w154,w161,w215,w258,w287,w307],[w74,w98,w154,w209,w287,w307],[w74,w98,w154,w215,w258,w281,w287,w307],[w98,w154,w185,w209,w215,w281,w287,w307],[w73,w98,w154,w209,w287,w307],[w98,w154,w185,w209,w281,w287,w307],[w98,w154,w185,w209,w287,w307,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_1 : LevelN true n93_T 7 n93_d7_1 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x5ec0e005765c801,0x5cc015f80d1805f,0x15c5f0243600409,0x5dd740040916035,0x5fc351817c5e401,0xc010040300802,0x195710100000004,0x1863005785d401,0x5c4020086618c06,0x19863160635f57a,0x1606618c6318d7e,0x18d8018c665fc58,0x10060186360463,0x148060380603804,0x180e0200801806,0x608631606314806,0x46318d8018463,0x4000040100401,0xf4010103d0043d,0x1004010f400,0x4350000100409,0x4010040900404,0x4000f40700449,0x1c43d0044800001,0x24711c43d1c43d,0x1c4711c4091c471,0x1c4711c4351c43d,0xf4711c4711c471,0xd03d0f4711c471,0x1c43b0240902434,0x1c43d1c43d1c43d,0x24711c43b0243d,0x2471024710d43b,0xd4710247102471,0x1cc730d4351c872,0x1d0721cc7260c35,0x383d004440000e,0xd40960c0903801,0x1c400000726103d,0x1d4741c58317409,0x1c8090d4090d435,0x1c4710f4710f471,0x1c43d1c4711c43d,0x1c4711c4351c471,0xf4711c4711c471,0xd43d0f4711c471,0x1c43d0f4711c478,0x1c43d1c43d1c43d,0xf4711c43d0f43d,0xf4710f4710d43d,0xd4710f4710f471,0xd4350d4351d435,0x614350d4351d435,0xfc0200a2b61d86,0x1f80a1f40a1f400,0x1fc71620711fc7e,0x1ed851747102989,0xd45d1ec7162871,0xd47562c750d471,0x20c82208750d58c,0x20c826348220c83,0x1f07d19c3f01806,0x287c0287d02871,0x1c47f1c47f21485,0x1c43520c7b61883,0x20c351c4831c47b,0x20d8d208831d483,0x832088320c83]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_2 : List (List Nat) := [[w3,w98,w154,w185,w209,w287,w307],[w154,w185,w215,w258,w281,w287,w294,w307],[w9,w154,w185,w215,w258,w281,w287,w307],[w98,w185,w215,w258,w281,w287,w301,w307],[w17,w98,w185,w215,w258,w281,w287,w307],[w98,w154,w215,w258,w281,w287,w303,w307],[w98,w154,w185,w258,w281,w287,w306,w307],[w25,w98,w154,w185,w258,w281,w287,w307],[w28,w98,w154,w185,w215,w281,w287,w307],[w28,w98,w154,w185,w215,w287,w307],[w98,w154,w185,w215,w258,w281,w312],[w74,w99,w154,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_2 : LevelN true n93_T 7 n93_d7_2 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 512 7 [0x1c4e27f3e828147d,0x1d5047b389c4f67f,0x906832ea086a82,0x61d0486430007e02,0x63d118e4120d0682,0xd8b80e05644a590,0x1701c01008072792,0x6580b95276506d88,0x27120dcb804020e,0x3b1c01cd6641598,0x22d008ac565c1c01,0x46d8f00e701b9b,0x67b3a753a2281236,0x64b200104e30e435,0x67c6a35406632801,0x65402010563003a0,0xb439fce9773799,0x80405008140a05,0x6906a35d1e88ba05,0x1c0e01008080435,0x402030100b085d,0x18ee204000000803,0x180c6500e4f2201,0x66b2c023300ae265,0x194cb9c33194e465,0x1c8e472c6998e465,0x1974a65336851fa0,0x1c120d1a0047a01,0x2412491e81d283d,0x12001a8107a3b,0x1008010381c0809,0xec7607249240e01,0x2413a61e824763b,0x1d2c3d460252609,7]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_3 : List (List Nat) := [[w77,w99,w154,w215,w287,w307],[w99,w154,w185,w209,w215,w287,w307],[w99,w154,w185,w209,w287,w307],[w2,w100,w154,w185,w215,w287,w307],[w101,w154,w185,w215,w287,w307],[w135,w154,w185,w215,w258,w287,w307],[w74,w107,w154,w215,w258,w287,w307],[w77,w107,w154,w215,w258,w287,w307],[w107,w154,w185,w209,w215,w258,w287,w307],[w107,w154,w185,w209,w258,w287,w307],[w64,w107,w154,w185,w258,w287,w307],[w107,w154,w185,w215,w255,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_3 : LevelN true n93_T 7 n93_d7_3 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x340a01c0a03007,0x2500725c0702807,0x24c072489301c98,0x1c0701c0724c07,0x300a0300a03097,0x300a0300a03098,0x2609701c0c03007,0x28970289726097,0x2609301c9702807,0x1c8c2600726093,0x240901c8c23007,0x2807000050240c,0x3009000090000c,0x247f0240524c05,0x24c0701c930247f,0x2409248091ec94,0x12c0c031a602493,0x24c0924c0701c4b,0x1fc0c2080903009,0x280c0280a0280c,0x280c0280c0280c,0x280c0280c02409,0x1fc0c0300c0300c,0x2640a1fc0a1fc0a,0x1fc0a1fc0a0287f,0x1ec0c1fc0a0300a,0x1eda724c7b24c92,0x1ec820309c1ec9c,0x309924c9924c0c,0x208820300c20882,0x1c01014020300c,0x274380040101438,0x8070080200401,0x2749f0e09e01c02,0x8050080500802,0x80a004010280a,0x8090000002809,0x8070040200801,0x14010040501c0c,0x12c010140000005,0x1c380e0070044b,0x24010000102409,0x4070040100401,0x4000000100407,0x12c0101c0b00007,0x18080303801c01,0x380300100438,0x180101c0703000,0x1c0c0080100406,0x300c6a0a30e00c,0x80201c070300c,0x10040100401,0xec01010016a401,0x4010240000401,0x930010f4010d400,0x1c010100100401,0x1aa0ec010003b,0x299ab1200000401,0x4010040101c01,0x18010080129c01,0x10012600125c01,0x4010080100801,0x25c0101c0101801,0x1c010080200802,0x240212c0112c01,0x442014a801002,0x806008006a8a7,0x803008040087f,0x8020080400875,0x8060080200802,0x80a0080a2a00c,0x2009ac29c7f,0xc0080200800,0,0xa90000600002,0x2000ab000aa,0x60000000002,0x802008a90000b,0x184b0080b00002,0x12c0701c0200802,0x9ab29c4b0084b,0x212c0200802]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_4 : List (List Nat) := [[w2,w107,w154,w185,w215,w258,w287],[w108,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w258,w287,w296,w307],[w143,w154,w192,w215,w258,w287,w307],[w74,w143,w154,w209,w258,w287,w307],[w1,w74,w143,w154,w258,w287,w307],[w74,w143,w154,w215,w244,w258,w307],[w74,w143,w154,w215,w255,w258,w287,w307],[w73,w143,w154,w209,w258,w287,w307],[w145,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w258,w273,w287,w307],[w143,w185,w215,w255,w258,w275,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_4 : LevelN true n93_T 7 n93_d7_4 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x80c0084b0080c,0x8020080227802,0x802298ac27802,0x1c010180800802,0x3812c0100438,0x12c020083812c00,0x18010040601801,0x12c380140a01c08,0x280a0240912c38,0x14050e04b0240a,0x140501c0602001,0x4030280a02409,0x40240a00403,0x80a0280a00004,0x1c01018010080a,0x294a501c0102007,0x294a50d0a52c0a5,0xd4a5294a50d0a5,0x38a50f4a50f4a5,0x2c8b2934a52c4a5,0x294ab294a52cca5,0xf4a500401294a5,0x294b3294a5295ad,0x10340103d0f470,0xf4951083d0f409,0x10046b43d2c03d,0x24091d47002404,0xd43d024090d404,0x1c4099283d02409,0x1c03b9384912409,0x24090243b0243b,0xdc000000901004,0x343d0f44812037,0x2d1ae1200b2d048,0x1203b1200b0e448,0x1c000004812070,0x120701c04801c34,0x2d0b412004120b0,0x2d0b401c4812070,0x120481204802407,0x43d004000043f,0x380100401004b7,0x4010f40100401,0x4b7000b893c01,0x3d0040100401,0xd40b2e40112000,0x2e80701c0194c01,0x1c0041c0000ec0e,0x2547b0f4700f404,0x1004011ad0f470,0x103d0f4751c03d,0xf4350f43d0f435,0xf4710f64b0f43d,0x2687026a5012449,0x103d0f43d0f43d,0x2f4bd260980f404,0x2c380f43d1c0bc,0x2c010043802c08,0x2c3801c010000b,0x40602c0102c02,0x2c0b01c0b00001,0x1c07030dae02cc3,0x1806014b60e00b,0x19af3200631001,0x18010180100c06,0x18000180001006,0x18060180701802,0x180603c0101806,0x1c010180700407,0x140701c070180c]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_5 : List (List Nat) := [[w143,w185,w215,w258,w275,w287,w307],[w146,w154,w185,w215,w258,w287,w307],[w77,w154,w215,w258,w285,w287,w307],[w73,w154,w209,w258,w287,w302,w307],[w154,w185,w209,w258,w285,w287,w307],[w154,w185,w215,w244,w256,w287,w307],[w42,w154,w185,w215,w258,w287,w307],[w149,w185,w215,w258,w287,w307,w310],[w154,w185,w215,w258,w287,w288,w307],[w2,w154,w185,w215,w258,w287,w300],[w10,w154,w185,w215,w258,w287,w307],[w154,w185,w209,w249,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_5 : LevelN true n93_T 7 n93_d7_5 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x380a12c4b0280a,0x280a0383601c07,0x18060280a0280a,0x1808030383240a,0x380300100438,0x1c010080c03000,0x4020040601801,0xe0070280c03002,0x30bb30c3803038,0x80c0300c0300c,0x402004cc00402,0x180e0040100401,0x4020080103801,0x8020040101098,0x4010040200401,0x10010200700408,0x10043345401004,0xf4040100401004,0x10040103d1c471,0x2d4b52a80401071,0x10040103501004,0x1054010ce1d404,0x1254010040f404,0x1c4021c40201049,0x6c0bf0087100806,0x8030100200802,0x8041d40200000,0x8020080200802,0x18020200200802,0x28380e00e00808,0x2006348d10e00a,0x2008020060200e,0xe0080180602008,0x20070044b02038,0x204b00401,0x408008020204b,0x200601c0101806,0x20d434c4b12c07,0x12c0701c0802008,0x280a028090244b,0x180a0280902409,0x18100080501406,0x8020084635807,0x8020080100c01,0x4020080001000,0x4020040200802,0x30070080801c02,0x18060180701c0e,0x30d835c0803006,0x8020080c0300c,0xc0c1480202002,0x100c00401,0x18060040701c0c,0x35c070300201c01,0x1c0c0300c030d8,0x10030100400c07,0x28061fc041fc0a,0x18061fc0a02806,0x100a1fc0a1fc0a,0xdb101004010bd,0x18060100401806,0x100400c0400c04,0x10090240602806,0x10da0100401806,0x280601806018da,0x2f4062f40602806,6]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_6 : List (List Nat) := [[w77,w154,w215,w258,w284,w287,w307],[w154,w185,w209,w258,w284,w287,w307],[w14,w154,w185,w215,w258,w287,w307],[w2,w154,w185,w215,w258,w287,w295],[w154,w185,w215,w244,w258,w295,w307],[w0,w73,w154,w209,w258,w287,w307],[w154,w185,w215,w246,w258,w287,w307],[w18,w154,w185,w215,w258,w287,w307],[w0,w158,w185,w215,w258,w287,w307],[w74,w138,w154,w215,w258,w287,w307],[w96,w154,w185,w215,w258,w287,w307],[w74,w147,w154,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_6 : LevelN true n93_T 7 n93_d7_6 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x4010080133001,0x18010040100401,0x80225c0100497,0x124010040426001,0x8010040200801,0x20010040100802,0x28020040801c01,0x1fc020087f01802,0x1002008026c8bf,0x1b00200803,0x12402008041d402,0x8020080200802,0x20020080200802,0x30050080801802,0x30010040300808,0x1c070300000004,0x8070040601801,0x2780c0280c01c0c,0x300c0300c360d7,0x30030300501c07,0x180601c0703004,0x360d72780201806,0x300c0300c0300c,0x310010080200802,0x300c0fc373100c,0xfc0c0300c3700c,0x1806018060304b,0x18060300c00802,0xf4490104912404,0x124b41243d010b4,0xd43d124490103d,0x10499543d12449,0x12449124496c804,0xf49a124cf0f449,0x124490f4491243d,0xf4b42d04938898,0xe00101c060e049,0xe0d2344380e006,0xe0060180101801,0x18060180001800,0x18060040600802,0x18070200600401,0xc010200c01406,0x100c00401,0x407008020300c,0x300201c0101806,0x30d835c9e03007,0x12c0c0300c0300c,0x180a0280a0d84b,0x1c0a3940e02806,0x280a0280e0d807,0x40e0040a0280a,0xec54038360380e,0xd4041503b1240e,0x1c04024000d800,0x1c010100400407,0x383d0f40712449,0xd836150c731c0e,0x200701c610d8e9,0x4010e00c0e006,0x1c0c000000e00c,0x4010180600407,0x31b33ac0703002,0x1c4b0300c0300c,0x4010040200807,0x5b40040000401,0x4040040e00401,0x10040900001,0x6570043d00435,0x38070040400401,0x4006d40103800,0x120009680100001,0x1c012d801]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_7 : List (List Nat) := [[w77,w147,w154,w215,w258,w287,w307],[w147,w154,w185,w209,w215,w258,w287,w307],[w147,w154,w185,w209,w258,w287,w307],[w64,w147,w154,w185,w258,w287,w307],[w1,w154,w160,w185,w215,w258,w287],[w2,w154,w160,w185,w215,w258,w287],[w104,w154,w192,w215,w258,w287,w307],[w74,w104,w154,w209,w258,w287,w307],[w1,w74,w104,w154,w258,w287,w307],[w74,w104,w154,w215,w255,w258,w287,w307],[w73,w104,w154,w209,w258,w287,w307],[w105,w154,w185,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_7 : LevelN true n93_T 7 n93_d7_7 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x3c0010040100401,0x38010040100801,0x10012600101801,0x4010080100801,0x40e01c0101801,0x8013b40100802,0x12c0112c0101c01,0x3b80e0100202402,0x12c016d4f000442,0x871008ed00800,0x8030080400806,0x8020080400875,0x8060080200802,0x1c471008ee1380c,0x1c402009b73c002,0x8ed0080000002,0xc00802,0x20000000000,0x6000aa00000,0x2000ab000aa,0x60000000002,0x2a802008002a80b,0x2c0b0000200000,0x1c010040000038,0x1c010040b0e007,0x1c0702c0001c00,0x2cef3bcac6d80b,0x8020e00c12c0b,0x1c070303800401,0x8020200c00401,0x300c298ac00802,0x3c80e0380e0300c,0xd0a50380e0d00e,0xf40e0d4f3038a5,0x2c40e294a51503d,0x38a50f43d9600e,0x3ccf3108b33d0a5,0x3cdb8150f300401,0x10553ccb33ccf3,0x108711c47101071,0x6e0541c4711c4f6,0x1d4551c40401004,0xf4710d4041c471,0x12471024091503d,0x1543b1c43b96449,0x2404024711c4f7,0x120370dc0000004,0x1200b2d0483e048,0x1200b0e4482d1b9,0x48120551203b,0x3e04801cf801c00,0x12004120f812055,0x1c48120552d0b4,0x1c482d0392d048,0x2c4802448121b6,0xe4070065e00435,0x10550000903807,0x1c4711c47101071,0x1c4716e0541c4f6,0x1d4551c40401004,0xf4710d4041c471,0x124710f43d1503d,0x1543d1c43d96c49,0xf4040f4711c4f7,0x3dcbd2f4aa32c04,0xe00b0e00b02055,0x40002c0b00401,0x40b0080b0e007,0x2c00004010180b,0x6e40b3e00b02c07,0x2c55154ac]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_8 : List (List Nat) := [[w154,w185,w215,w258,w267,w287,w307],[w34,w104,w185,w215,w255,w258,w287,w307],[w34,w104,w185,w215,w258,w287,w307],[w106,w154,w185,w215,w258,w287,w307],[w154,w192,w209,w287,w307],[w154,w192,w215,w258,w281,w287,w307],[w74,w154,w209,w258,w281,w287,w307],[w74,w150,w154,w258,w287,w307],[w74,w154,w215,w244,w258,w274,w287,w307],[w34,w74,w154,w215,w255,w258,w287,w307],[w74,w154,w215,w242,w258,w287,w307],[w41,w74,w154,w215,w255,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_8 : LevelN true n93_T 7 n93_d7_8 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x6e8fe0380601801,0x4060040301806,0x60000401806,0x180101c0600806,0x1c010180700407,0x1c0701c0e0180c,0x280a0180612c4b,0x240901c0701405,0x18080240a0280a,0x30010043803038,0x80c0300000038,0x4060180101c01,0xe03801c0c00801,0x300c0300c298ac,0xd0340d03400802,0x335ad0d4350d435,0x970cf33e516e0cd,0xd0340d0340d034,0xd0340d0340d034,0x33c350d4cd33435,0x334cf335bb0d4cf,0x38a5038a510c44,0x4010dc43108b3,0x10c340d44410c34,0x10c4310c4310c34,0x10c4310dbb11043,0xd44410c3410ca5,0x110b12c4b32cca5,0x110cd1103d1103d,0x2ccb32ccb12c4cf,0xdc442ccb1334b1,0x1104310c442f442,0x10346f034011bb,0x10c4310c340d444,0x25831107e11043,0x10000007102471,0xd444010751f844,0x110481204711c44,0x1103f1103d1103d,0x10040104912440,0xec00010490fc49,0xec3b0ec000ec34,0xf43d0f43d0ec3b,0x1080dc000f43d,0xec3b2c1082c108,0xec000ec3b0003b,0xec000dc000003d,0xec000e43b00000,0xec3b0f43b0ec3b,0xec3b0dc3b0003b,0x3b0ec3b0ec00,0xf43d0f4000f43d,0x437000370003d,0x352d4b500401,0x380b2d0b70043b,0x2d00701c072e807,0x40100400004b4,0x4010380100434,0xec0e0040011044,0x90040000401,0x400110010d401,0x4d80040701c01,0x104702c0700401,0x1c012d0000e407,7]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_9 : List (List Nat) := [[w41,w74,w154,w215,w258,w287,w307],[w74,w154,w215,w244,w258,w281,w307],[w154,w215,w258,w281,w287,w291,w307],[w74,w154,w215,w258,w281,w287,w301,w307],[w17,w74,w154,w215,w258,w281,w287,w307],[w25,w74,w154,w258,w281,w287,w307],[w28,w74,w154,w215,w258,w281,w287,w307],[w28,w74,w154,w215,w258,w287,w307],[w77,w154,w215,w258,w281,w287,w301,w307],[w17,w77,w154,w215,w258,w281,w287,w307],[w25,w77,w154,w258,w281,w287,w307],[w77,w154,w215,w258,w281,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_9 : LevelN true n93_T 7 n93_d7_9 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 512 7 [0x41c01008040201,0x4020900004023b,0x47201020046a00,0x207008100201,0x40111004462201,0x1c02d400ad00001,0x48801008040001,0x2dc0200220040201,0x201001100201,0x47201008dc0248,0xf402011c9240201,0xdc02d2220040201,0x6f003bede804016f,0x40034008000200,0x2010080403bf,0x780440081c0e01,0x62607218048a01,0x40e01070040201,0x402012281c0201,0x7046c010083b7a01,0x380044230ec0044,0x14384090080629be,0x1100044008000201,0x1c0201048040000,0x6fc0201009100207,0x40201008d40201,0xd40201e17040201,0x480071f8040244,0x47e070081c0201,0x47a002210c0201,0x111b044e00e40e37,0x488d8038040201,0xec02341a70c680e,0x6a04220ec1c0e,0x402010202400d8,0x1c9249038040804,0x111b04422111aed7,0x399ccd76bb608984,0x41c5c0381c0201,0x2201dc54bf119601,0x78fc64c0040314,0x468013d0080444,0x40235008040202,0x403c6e2004024d,0x80e02008040402,0x7200e01038040201,0x630018c0040201,0xdc6e7a02004087a,0x63201478040237,0x106e04008186e01,0x198040233010f47a,0x180c3700f1f8a01,0x1e8f402011980837,0x1003c8021e8f401,0x40402008100c06,0xdc043703008cc06,0x6fc9]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_10 : List (List Nat) := [[w73,w154,w209,w258,w281,w287,w307],[w73,w154,w209,w258,w287,w307,w312],[w3,w73,w154,w209,w258,w287,w307],[w154,w185,w209,w258,w281,w287,w301,w307],[w17,w154,w185,w209,w258,w281,w287,w307],[w154,w209,w258,w281,w287,w303,w307],[w154,w185,w258,w281,w287,w305,w307],[w24,w154,w185,w258,w281,w287,w307],[w154,w185,w209,w258,w281,w312],[w154,w185,w209,w257,w287,w307],[w154,w185,w258,w281,w287,w289,w307],[w64,w154,w185,w258,w281,w287,w301,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_10 : LevelN true n93_T 7 n93_d7_10 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 512 7 [0x11009bb221117abd,0x11088352201397ca,0x614887e221108844,0x10f47a388f4e23d,0x1106a44021d4fc44,0x1107a445fafd7abd,0x124924422110883d,0x1093cc248100804,0x1008cd668100804,0x139a04020100835,0x1c408041ee1a3485,0x1168b45aad4f404,0x117ab5022f56a04,0x107a0402738091a,0x100804e61240835,0x109249020109204,0x12492041e924e249,0xf49235021249275,0x1240804221262249,0x124924967b3c9249,0x1257a7a24e1e2286,0x10084924c4568b4,0x73cb8710100b1049,0x624e3d201744ffd0,0x75babd43df4c0402,0x5d33880b1402,0x809d7011280400,0x8040222110044d,0x80402010080402,0x3004bd5e8080402,0x62c0402017601802,0x80402017539e02,0x902028df5c044a,0x8040201008fc7e,0x80402010000402,0x30040c010d48802,0x11088442200805d9,0x6300475011100000,0x8040201757a002,0x86a02019340404,0x80402010080402,0x30040c010080402,0xc08040180805da,0x1980466022110804,0xbadd101634cc02,0x117a045e8180cbd,0x804bd01f300804,0x2f407d802008cc04,0x2f40806032f40802,0x13b31e012cc7e3f,0x808060301005da,0x76d7a66030080402,0x7717abd012f40c02,0x21408030201006bd,0x7780c71037740885,0x217ebd030197a71,0x1008045e8117e08,0x77c0806032f407ce,0x201049020180c04,0x247e065e8180804,0x201004020180c04,0x181006030180c49,0x1bb6bf5eaf40c08,0x787c0005e8197a08,0x45c0044000080400,0xd4012a,0x80002000000402,0x24000000000040b,0x3f058001600,0x2a4b8aa000006de0,70]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_11 : List (List Nat) := [[w17,w64,w154,w185,w258,w281,w287,w307],[w154,w185,w215,w244,w258,w272,w287,w307],[w154,w185,w215,w244,w258,w266,w287,w307],[w154,w185,w215,w258,w281,w286,w287],[w2,w154,w185,w215,w258,w281,w287,w301],[w2,w17,w154,w185,w215,w258,w281,w287],[w2,w154,w215,w258,w281,w287,w303],[w2,w25,w154,w185,w258,w281,w287],[w17,w154,w185,w215,w258,w287,w301,w307],[w25,w154,w185,w215,w258,w287,w301,w307],[w25,w154,w185,w258,w287,w301,w307],[w28,w154,w185,w215,w258,w287,w301,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_11 : LevelN true n93_T 7 n93_d7_11 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 512 7 [0x2ae580000027c2aa,0x1c0c07008180250,0x1c0206008180c01,0xa8943008180e06,0x80402010080402,0x80402038080402,0x80c02010080406,0x788040272279ac37,0x8180703f8d8ec6,0x7880437010300402,0xa8f47010080402,0x80402010080402,0x8040c0381dae02,0x88949a40081802,0x805e301009b002,0x80402010080402,0x1e4008040202,0x7940004000101cd6,0x200009c1,0x100004f4743cfe6,0x4020100e52f200,0xc0203e27a40e07,0x12c0202c900bd401,0x80e381c01c9601,0x80a36e8039ac02,0x2f5e540452]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_12 : List (List Nat) := [[w154,w185,w215,w250,w258,w281,w287,w307],[w154,w185,w215,w258,w281,w301,w312],[w154,w185,w215,w248,w258,w281,w287,w307],[w17,w154,w215,w258,w287,w303,w307],[w17,w25,w154,w185,w215,w258,w287,w307],[w17,w25,w154,w185,w258,w287,w307],[w17,w28,w154,w185,w215,w258,w287,w307],[w17,w154,w185,w215,w258,w281,w312],[w28,w154,w215,w258,w287,w303,w307],[w154,w215,w252,w258,w281,w287,w307],[w154,w215,w258,w281,w303,w312],[w28,w154,w185,w258,w287,w306,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_12 : LevelN true n93_T 7 n93_d7_12 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x138017a8361700e,0x5e9ec7ac4e00405,0x4017900103d96,0x35846358d635801,0xc0100c0f03dc5,0x3c46744d635801,0x7b000010000100f,0x3cd67b40264c02,0x1806358d603de4,0x7bc097480d7b8d6,0x7c00a0045202801,0x1001005f1,0x5ee008025d804,0x4011080112c4b,0x5ec070e03801c42,0x1c421080100597,0x3d144b12c74c07,0x3de2041147ca86,0x403c0f7cc10,0x10000000401000,0x709f44500d00000,0x4040000001050,0x5dc030040100c01,0x12c4b005ef00802,0x70e03801c01,0x5f1f7755f67d400,0x7e00701c0100598,0x3de30428703dc6,0x80503c0f7e410,0x8027c00214802,0x278e5025d54500d,0x4017e81003d99,0x400c0100403,0x7c4020097801000,0x39006018e403de4,0x40f790016697d,0x71ce4140e4390e4,0x3900f03df303ce4,0x1400f03c50758e4,0x391fb7e80f7e40f,0x80e009763900f,0x20004d01002,0x8010040100951,0x40d1080200402,0x8070080e00402,0x80266c0201c0c,0x108020040111044,0x80701c02009fc,0x844108027c80e,0x1103a0095200802,0x8010040213402,0x34021083700842,0x88b0080200802,0x802008027f002,0x80c0080200802,0x4008027f40c,0x670020097e01000,0x5f303c0f03c01,0x12c371080100442,0x800760040dc4b,0xf0000154400,0x401544040040f,0x4b0000400151,0x7f4420040200801,0x7f8370095300401,0x3c010083712c02,0xdc040dc0f12c37,0x8090dc0112c01,0x5571080200836,0x4010095600402,0x360020040200801,0x8090000200035,0x6740201c0c00807,0x401360d800802,0x1c02009ff36002,7]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_13 : List (List Nat) := [[w154,w185,w254,w258,w281,w287,w307],[w5,w25,w154,w258,w281,w287,w307],[w154,w185,w247,w258,w281,w287,w307],[w25,w28,w154,w185,w258,w287,w307],[w25,w154,w185,w258,w281,w312],[w28,w154,w185,w215,w258,w281,w312],[w13,w28,w154,w185,w215,w258,w287,w307],[w9,w28,w154,w185,w215,w258,w287,w307],[w7,w28,w154,w215,w258,w287,w307],[w24,w28,w154,w185,w258,w287,w307],[w4,w28,w154,w185,w258,w287,w307],[w154,w185,w215,w257,w258,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_13 : LevelN true n93_T 7 n93_d7_13 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0x8090d80267802,0x56002008021f87e,0x834009590e802,0x1d4021d40200000,0x8020083500844,0x9ff008021d402,0x8020080200802,0x83f0300203002,0x4440040000402,0x401004016fc01,0x4000004400044,0x40701c0100551,0x11035004017d9e7,0x44401c4400401,0x800070040700401,0x1f77a00000401,0x110000080200000,0x350015b13400,0xfc000000000800,0x8000000900000,0x201000020d400,0x80b00800,0x20202c0002c00,0x8000d40201000,0x8441100900800,0x9778040200000,0x54800c0200992,0x4010084d00402,0x8070040200801,0x80267c0201c0c,0x401c0700401,0x4015200400004,0x8007680400200,0x100f0fc0080800,0x40100c0012c00,0x5a0008025fc03,0x520017e40f03c0f,0x54800d4812c4b,0x3c01005c800402,0x5480100103c01,0x802005480044b,0x5204b00a0352001,0x9785200f12c02,0x43700c0200993,0x10020095300402,0x83f00002001da,0x35c020080200401,0x8370180200a04,0x360d77e80268402,0x35cd70080200802,0x8010080200802,0xa0535c0200402,0x9f0148d700802,0x140981e0603402,0x8200e17002009eb,0x110440340235c36,0x3802819fc0095e,0x8021340400802,0x401004020e960,0x300201c0100802,0x402009a200807,0x24023600701c01,0x8441104411044,0x8028200281e01,0x13404008020d403,0x8020080200802,0x8020300203002,0x300200802009a3,0x360d80d40236002,0xd802025ff008d8,0x8020d16100802,0x20e958,0x300202c0000802,0x2009a40080b,0xdc370dc0b02c00,0x8243f0fc3f0fc37,0x98023e0a01806,0x7eded0088f23c02,0xdc370dc370dc02,0xdc06018370dc3f,0xdc02008370de0b,0xdc377f8370088f,0xfc3f018060fc02,0xfc02009db23c3f,0xfc3f0fc020fc3f,0x8370dc0600a03,0x8028120c23c06,0x28140223c02]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7_14 : List (List Nat) := [[w29,w154,w185,w215,w258,w281],[w136,w154,w185,w215,w257,w258,w287,w307],[w97,w154,w185,w215,w257,w258,w287,w307],[w76,w154,w215,w257,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l7_14 : LevelN true n93_T 7 n93_d7_14 :=
  levelStep_fast (nl := 164) (nx := n93_x6) (hintWords 1024 6 [0xdc4212e0e12e0d,0x3f12e0f00401,0x8028121012c00,0x1080f0dc4b8444b,0xfc4200401,0x5a5008026043f,0x4371080103c0f,0x4371083f00400,0x3c01005c900402,0x1dc0fc0103c01,0x3c000043f00002,0x8020040103c00,0x34060186514801,0x18630160977612,0x1ea0a7780e19406,0x1837034060dc7a,0x6080e0180684837,0x107a0180601006,0x18060180677c06,0x18070040701801,0x20060180601c01,0x601a0b02006]) n93_cfg n93_l6 n93_len6 rfl (by decide +kernel)
def n93_d7 : List (List Nat) := (((n93_d7_0 ++ (n93_d7_1 ++ n93_d7_2)) ++ ((n93_d7_3 ++ n93_d7_4) ++ (n93_d7_5 ++ n93_d7_6))) ++ (((n93_d7_7 ++ n93_d7_8) ++ (n93_d7_9 ++ n93_d7_10)) ++ ((n93_d7_11 ++ n93_d7_12) ++ (n93_d7_13 ++ n93_d7_14))))
theorem n93_l7 : LevelN true n93_T 7 n93_d7 := (LevelN_append (LevelN_append (LevelN_append n93_l7_0 (LevelN_append n93_l7_1 n93_l7_2)) (LevelN_append (LevelN_append n93_l7_3 n93_l7_4) (LevelN_append n93_l7_5 n93_l7_6))) (LevelN_append (LevelN_append (LevelN_append n93_l7_7 n93_l7_8) (LevelN_append n93_l7_9 n93_l7_10)) (LevelN_append (LevelN_append n93_l7_11 n93_l7_12) (LevelN_append n93_l7_13 n93_l7_14))))
def n93_x7 := toC16 n93_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len7 : 172 = n93_d7.length := by decide +kernel
def n93_d8_0 : List (List Nat) := [[w113,w154,w185,w215,w258,w287,w307],[w74,w128,w154,w258,w287,w307],[w128,w154,w185,w215,w258,w281,w287,w307],[w154,w164,w185,w215,w258,w287,w307],[w90,w154,w185,w215,w258,w281,w287,w307],[w98,w137,w154,w185,w215,w287,w307],[w134,w154,w185,w215,w258,w287,w307],[w110,w154,w185,w215,w258,w287,w307],[w74,w137,w154,w215,w258,w287,w307],[w137,w154,w185,w215,w258,w281,w287,w307],[w137,w154,w185,w215,w258,w287,w307,w312],[w3,w137,w154,w185,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_0 : LevelN true n93_T 8 n93_d8_0 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x3c010380401401,0x380103c0101404,0x3c010340103c01,0xd80003c0102400,0x3c010280203c01,0x405014010d402,0xe00f004390e00f,0x10030040100c10,0x8020140400000,0x1404010050040a,0x10360e03801401,0xc360040000436,0x4350040200435,0xe00100c0100401,0x20003501001,0xd8000000f00436,0x4000e00001001,0xe0020d40100802,0xec380043800402,0xec3c0ec0e04836,0x383c0ec0e0d00e,0x38350d03d0f435,0x38340383403834,0xd43b0f8340ec34,0xd83b0d43d0ec3d,0xd83b0d8370ec37,0xf43b0d8390ec39,0x383b0383b0f43b,0xf4350383b0383b,0xf4400f4350f43f,0xfc400fd6f,0x104441080100442,0x4041100200844,0x110040d9700d805,0x12c0103c010d805,0x1c380e0070044b,0x3805110000003f,0xfc440fc4c03805,0x1280400c441116f,0x110040344400c4d,0x10090fc090103f,0x1100a110090d444,0x124401103f1100a,0xfc490100401049,0x24040140101049,0x40303c0101404,0x10000000400c01,0x10010240200809,0xe00903c0101009,0x380103c0102438,0x14010340103c01,0x240003c0102400,0x3c010280203c01,0x40f03c010d402,0xe00f004390e00f,0x4000040901010,0x4020043500c09,0xc010040100435,0x35010010e001,0xf0040900002,0xe0000100102400,0xfc020080f00400,0x4020e0020d401,0x108000003800438,0x1104f1104200401,0x3c010104400802,0x3844010095c409,0x12c4b0040f00409,0x110070e03801c01,0x140e014000fc00,0xc44110510fc0e,0xd04400c0e12804,0xfc090103f11004,0x110090d44401009,0x1103f1100a1100a,0x10040104912440,0x2805010490fc49,0x148050280507005,0x148091480a1480a,0x1480a1480a14809,0x14050140a1480a,0x14050140501405,0x14050240501405,0x14050140501405,0x14050140501405,0x14050140501405,0x24090140501405,0x340d0240902409,0x340d0340d0340d,0x24090240902409,0x881745cd7202409,0x4050040501405,0x40d004050040d,0x50040900005,0x14010280500809,0x4390e0050040f,0x401014100e005,0x14050000001405,0x14050040500802,0x24050e03801401,0x28090040000409,0x40a004020040a,0xe0011080100401,0x20000a02401,0x24010000000409,0x802004000e000,0x4020e00202801,0x3c050043800438,0x4050140f0040e,0x40f0040e0040f,0x4090000f0040d,0x80f004350000f,0x44e0080f0040a,0xe43803c0101405,0x4050403803c01,0x24000000510801,0x14010280200805,0xe005004050140f,0x114c4213838,0x801138425d401,0x4010040113801,0x1384e0043800442,0x11380000800,0x380005500400,0x44e0080203c01,0xe001008380084e,0xd0090243b0e001,0x243b0243b03809,0x3809034090ec09,0x383515c3d0f435,0x38570385703857,0xec3b024090ec57,0xec3b024090d409,0x2409024090d009,0xec37024090ec0e,0x24090ed7502409,0xee21024090ec39,0x24090ec3b0243b,0x24090243b0d409,0x243b0243b0243b,0x24090d4090243b,0x24090240902409,0x24090240902435,0xf4580f43502435,0x161760f4590f435,0x4420080216059,0x110000004410801,0x138050040516d72,0x138055e00513977,0x44b12c0103c01,0x85d01c380e007,0x13979038055c802,0x5d85d038055e805,0x1697b0380d1745e,0x1745d0380d1740d,0x5f4350257c02435,0x285d0285d02435,0x188611745d1745d,0x1857e1846319063,0x100400c0601863,0x5cc0419c6701003,0x12c38018060e068,0x14630144b02008,0x14060144e0184e,0x18061a44e18c4e,0x18c0e0140e01573,0x3463034691a858,0x1a45a18c0e0340e,0x1a40918c0916058,0x18c0a18c0a5fc63,0x18c635f86118c0a,0x140118c6218c64,0x138011384e12c05,0x38050140512c0f,0x340e0380d0140e,0x28611640902461,0x1a863178611ac0a,0x1b0010046c00802,0x1b5741240000049,0x204b0044b12c01,0x5d0020086b12c08,0x1646b1ac6e16461,0x1846318c611846b]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_1 : List (List Nat) := [[w95,w154,w185,w215,w258,w287,w307],[w154,w161,w185,w215,w258,w287,w307],[w74,w98,w154,w215,w258,w287,w307],[w98,w154,w185,w209,w215,w287,w307],[w98,w154,w185,w209,w287,w307],[w98,w154,w185,w215,w258,w281,w287,w307],[w98,w154,w185,w215,w258,w287,w307,w312],[w3,w98,w154,w185,w215,w258,w287,w307],[w99,w154,w185,w215,w258,w287,w307],[w104,w143,w154,w185,w215,w258,w307],[w142,w154,w185,w215,w258,w287,w307],[w143,w154,w185,w215,w258,w287,w307,w309]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_1 : LevelN true n93_T 8 n93_d8_1 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x40f0040e03c0f,0x40d0040f0040e,0xf004090000f,0x3c011380f00836,0x4390e00f0040f,0x401028100e00f,0x280e0000002842,0x3c0f0045200802,0xe038028010280f,0x400004361080e,0x4020044e1080e,0x10801004010040e,0x4e0d8010e001,0x43600002,0x4000e0000d801,0xe0021380100802,0x4380043800402,0x40503c0a03c05,0x280a004010280f,0x8020280a00000,0x40f0280f0040a,0x40a0e0380280f,0x40f0040e0040f,0x4090000f0040d,0x805004350000f,0x40a0080f0040a,0xe43803c0103c0f,0x1bc420403803c01,0x280a6000100001,0x4010280100801,0x4380044200401,0x2800008000280a,0x700040000001,0x80203c0100038,0x8380080a0040a,0x380e0e0010e001,0x380e0383d0383d,0x380e0240e03809,0x383d0f40e03836,0x380e0380e03835,0x380e0f40e0380e,0xd0090f4090380e,0xd4360f43d02409,0xf40e0380902409,0x39800f40e03837,0xf40e038390f40e,0xf4090243d0262c,0x240e0f40902409,0x3809038090d409,0xd8360380903809,0x24360f40960435,0xd4360d8090d836,0xd4360d8090d809,0xd43d1c83d0d409,0x1cc726083d1cc3d,0x28710d83602872,0xd00a0287102871,0x1c4050240902476,0x1c4090240a02471,0x28710280a0d009,0x28710287102871,0x14091c4091c409,0x1c435014090d871,0x28091c40902809,0x1c4091c4091c409,0xd4741c4091c409,0xd4360d4711d071,0xd8091c40915836,0x1c474604361c471,0x1c4741c4741c474,0x1c8720d40a0280a,0xd8351cc730d435,0x24350d83602435,0xd836024350d836,0x1cc7260c3602435,0x28711dc3502872,0x1c4750287102871,0x28710287102834,0x1c40a0287102871,0x28751c40a1c40a,0x1c40a1c40a1c475,0x158351c40a1c40a,0x1c435610710d471,0x1c4351c4351c435,0x1d4351d4351d435,0x8cd87619851d435,0x108010044200802,0x21d721100000044,0x29880280f00452,0x3c010280e62452,0xe0070044b12c01,0x85d0097201c38,0x62c050398a03805,0x2245d6085d0380a,0x1740d0398c0380d,0x175851758303835,0xd436634090d45d,0x1740a174090d58e,0x1740a6418f1740a,0x1948d2305d1745d,0x1948c6448c1948e,0xc040100301806,0x241730106719c04,0x204b0e00601838,0x280e1945212c08,0x280e0185202806,0x18690197302865,0x1c8650380503805,0x38351940d24465,0x1a472038650380d,0x194091c8721c986,0x1940a1940a1a409,0x1948e194656448c,0x12c0f148011948d,0x12c0f028010280a,0x140e0380503852,0x248c0340e0380d,0x1ac0a0288c1cc09,0x802244652248c,0x491b0010046c,0x12c011b97412400,0x12c080204b0044b,0x1cc8c0086b00974,0x1cd871ac731b48c,0x194652308c1ac73,0x280a030050148c,0x300d028050300a,0x280a0300e0280a,0x30090240903035,0x3c0a014050300a,0x3c0c0dc0a0280c,0x680c0280c0400c,0x2805028050400c,0x14050240502405,0x2805028050300c,0x30050280c02805,0x64893024092480d,0x280c0280c0280a,0x34940359302894,0x280c0348c03094,0x280c0319502994,0x24930249302809,0x300a0308c0240c,0x400c032420280a,0x2300c0400c0300c,0x700503c010308c,0x4010040503c05,0x4000040000401,0x40a008010080f,0x14050143800438,0x10040100401,0x8010080100001,0x4050e0010e001,0x14000000501401,0xe0050140200805,0x10240901438,0x8010280a02401,0x4380044202801,0x24000080002809,0x80a0003800009,0x4050140500838,0x41c0340500405,0x4a00340500405,0x4340240500005,0x4350240500005,0x4350280500805,0x5970280500805,0x14100140703c05,0x140500401,0x4050080201405,0xe03801c0112c4b,0x4000040902407,0x4020040a02809,0x1c01004010040a,0xa0240101c01,0x40900002,0x40702c0001c01,0x1c01028020080f,0x4070280c00810,0xe0050e0070044b,0xe0090e06c0e049,0xe00a020080e049,0x20010143800438,0x14100e0380e005,0x1438014380e038,0x2809024050e038,0x28010e0011080a,0xe0000e00002409,0x4020e0020280a,0x4380043800401,1]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_2 : List (List Nat) := [[w107,w152,w154,w185,w215,w258,w287,w307],[w107,w154,w185,w215,w258,w287,w307],[w143,w154,w185,w215,w258,w302,w307],[w143,w154,w185,w215,w258,w287,w307,w310],[w104,w152,w154,w185,w215,w258,w287,w307],[w74,w143,w154,w215,w258,w287,w307],[w77,w143,w154,w215,w258,w287,w307],[w143,w154,w185,w209,w215,w258,w287,w307],[w143,w154,w185,w209,w258,w287,w307],[w64,w143,w154,w185,w258,w287,w307],[w143,w154,w185,w214,w215,w258,w287,w307],[w1,w143,w154,w185,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_2 : LevelN true n93_T 8 n93_d8_2 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x144b014a112c4b,0x244b01c072884b,0x300c0284b02c0b,0x12c4b01c0701c4b,0x40112c3812c07,0x12c090000012c42,0x140101c0a00802,0x12c4b0144b01c4b,0x12c4b12c0512c05,0x240a0280a02409,0x140101c070284b,0x144b03c010384b,0x3c010380103c01,0x240003c0103401,0x3c010d40003c01,0x9100203c0102802,0x12c0f0040501401,0x141012c0f0041b,0x144200401,0x40a0080201409,0x12c010144b12c05,0x4a41084b0e038,0x4a41099900400,0x4010059a00402,0x66c010e00112c01,0x59d000020019c,0xe00012c0100000,0x12c010080200400,0x40267c380099e,0x141012c0112c0f,0x14050140501405,0x14050140501405,0x2b4ad0140501405,0x14050140501405,0x14050140501405,0x14050140501405,0x2405014050140f,0x28090240902409,0x340a0280a0280a,0x340d0340d0340d,0x24090240a0240d,0x24090240902409,0x280a0280902409,0x280a0280a0280a,0xe00e0380e0380a,0xe06c0e0490e005,0x20080e0490e009,0x20080e0380e00a,0x140a930380e038,0xe0050e0380e005,0x24090e0050e038,0x438004420280a,0x38000090240a,0x8380080a02838,0xe0380e0010e001,0x2884b12e4d0140e,0x2c0b024a201c07,0x140a0300c02809,0xe0070383901c05,0x14420040101438,0x8020140900000,0x1401014ad0040a,0x144b0144b0140e,0x2809024050e038,0x40a028090280a,0x40e0043400409,0x243b0040900409,0x43d2bc010240d,0x40100401688b0,0x243b2c0012c001,0x24090000900409,0x24090000900434,0x4350240900435,0x38090063e02409,0x24010e40902401,0xec3b91409,0x243b0243b0243b,0x4090ec3702409,0x24090ec090ec09,0x40900009001a3,0x24010dc0002400,0x4006900902400,0x698010fc370f5a5,0x4370043d2ec3d,0x4350040a00437,0x40a0040a0040e,0x1c001260af00497,0x4010280d0286f,0x1c0011c00100401,0x2600a0040a02897,0x4352600a00434,0x4350280a0080a,0x63f0280a0080a,0xe40a028010380a,0x260979180a02801,0x28020089726097,0x40a25c370280a,0x280a25c0a25c0a,0x40a260020080a,0x1c0981c0010dc98,0x28020080a00498,0x4020280202801,0xc040103700437,0x14040040301004,0x1409004751c009,0x28040083501009,0x28090083402409,0x28090243501009,0x26400280902435,0x16471244902436,0x1409014bc1c009,0x24091fc091fc09,0x108090100402409,0x1c0011080103470,0x24091bc091ecaf,0x80a029a302470,0xdc370040000002,0xbc0e0381c001,0x8090240000802,0x1c0091c0022f409,0x280a1fc0a02809,0x28020540a02802,0x1d40a028022f80a,0x28020d40a02802,0x28020d40a02802,0x28029040a02802,0x8bf0280a0084e,0x1fc0a1fe480280a,0x287f2f00a1fc0a,0x2802028021fc0a,0x287f2f40a0280a,0x287f0287f02802,0x69c701ec701bc7b,0x280a008020280a,0x3007b0087b2f402,0x809024093007b,0x1c0bc1c0022f4bd,0x28020080a008bc,0x8020280202802,0x9000bd008bd,0x90000900009,0x2409000a900009,0x28090240902400,0x24000000000000,0x9024a902400,0x24090001602409,0xa00809000c1,0xd8090000a00809,0x24002c40902400,0x24a9024a992409,0x240902402008a9,0x2a409000092a4b3,0x80a028092a409,0x2acb30000a02802,0xc22acbb2ac00,0x2800028020080a,0xb30000202802,0x1c0700c4b12cb3,0x100090140700403,0x1c090140900440,0x240402c0b01010,0x1c36024700300c,0x14090140712449,0x1080912c4b02409,0x1c0090240110801,0x8021c0380e070,0x10dc37004bb,0xe038000091c000,0x14010203f1c000,0xe438021a80e00b,0xe0090e0050040b,0xe042004010e005,0x470008020e009,0xe000000010e038,0xe0030e0040e004,0x103802c3402c38,0xe070020080e035,0x240b0200802c38,0x30c09024380e038,0x24701c0c369009,0xe000000380e038,0xfc38]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_3 : List (List Nat) := [[w143,w154,w185,w215,w244,w258,w307],[w2,w152,w154,w185,w215,w258,w287],[w143,w154,w185,w215,w255,w258,w287,w307],[w2,w143,w154,w185,w215,w258,w287,w307],[w0,w154,w185,w215,w258,w287,w302,w307],[w77,w154,w215,w258,w287,w302,w307],[w154,w185,w209,w258,w287,w302,w307],[w154,w185,w215,w251,w258,w287,w307],[w154,w185,w215,w244,w258,w287,w307,w310],[w2,w154,w185,w215,w258,w287,w302,w307],[w154,w185,w215,w258,w285,w287,w307],[w154,w185,w215,w249,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_3 : LevelN true n93_T 8 n93_d8_3 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x4010040a03cc4,0x4000040000401,0x3c013140f03c01,0x280f0080103c01,0x3c0103c0203c01,0x4c49283800438,0x2dc00000c402801,0x3cc403c0a03c01,0x2802008c403c01,0x1bc42028380e0c4,0x4016940100001,0x8010280a00401,0x4380044202801,0x280a0040000001,0x700280000800,0x40a03c0200038,0xe0020283800438,0x309e0284e03002,0x30c60300a0280a,0x30c70303903039,0xe40c0e4100400c,0x280c0280a2780c,0x31c0c31c0c0280c,0x300a0300a0300c,0x67c0a0300a0280c,0x31c9e0289e0289e,0x280c0309e31c9e,0xe4c60289e0289e,0x280a1003931cc7,0xe4c60280a0300c,0x300c0280a0e4c6,0x31c4031c40028c7,0x12c4b0300a0300a,0x2c0a2880701c0a,0x280501c010d40b,0x28050200195408,0x280c0300a04007,0x201001c021380a,0x280501c0a02002,0x2805028056adaa,0x324c90284b12c0a,0x442004426986f,0x70000700280a,0xdc010e0380280a,0x280a0080200437,0x802008380e002,0x6b0380300500408,0x1401030390e008,0x4380143802838,0x2ec000003810801,0x4380e00102838,0x124380283800802,0x12438328381b038,0xe00c0d40c0e038,0x30020e0386580a,0x300a020020200a,0xe09e0e0380e00a,0x280a0280a2ecc3,0xe0020083802838,0x100312c4b00802,0x10050240400c04,0x18050280601805,0x164d0380503c06,0x14380140a0140e,0x140512c380e038,0x1b00a028090244b,0x12409028491b049,0x28080280912409,0x40050140a02808,0x100e0101002008,0x10040100e0100a,0x18041380e0387a,0x38060380401006,0x38040380403806,0x100a0380403804,0x280a028060180a,0x380e0380a01837,0x380a0380a0380e,0x138cb0180613804,0x1e8040100601804,0xd0040380603806,0x180632c0432c04,0x28061380601806,0x184e0280603806,0xdc0a028060184e,0x1a59038060dc06,0xc0e018390380e,0x28710100301004,0x28061c40602804,0x28062f40a02871,0x284e1387113871,0x10bd0107102871,0x184e00dae01004,0x18060104e01006,0x184e0181501004,0xc0400cd00104e,0x18040d8360d804,0x138060d40401006,0x338041d40413806,0x18060180633804,0x138060280613806,0x184e0184e02806,0x2f4062f40a02806,0x1384e01a5b13806,0x280e0284e018bf,0x280e0280e0280e,0x38050180e01805,0x2806038060280f,0x28060180a0280e,0xdc0e0280e0280e,0x1383f0383603837,0x380d0180e0180d,0x38060184e1380e,0xdc0e018060dc4e,0x183f1380e0dc0e,0x138090d84e01809,0xdc4e0d8060184e,0xfc360fc3601806,0x3c060380e01836,0x3c060140613806,0xe44e138060404e,0x184e0180604006,0x138069704e01837,0x18370183713806,0x28380e00503838,0xe04e0e0380e00a,0xe06c12438348d1,0x438004421384e,0x1384e0e04902438,0x1383800038000d2,0xe0080203802008,0x38080180f0e001,0x974380180f02001,0xe04e020380e008,0xd43800838009b0,0x180f0e0010e038,0xe0380dc3801801,0x3540e0380e13805,0xc040100397805,0x12c4b0100902404,0x1380803c060180f,0x18080380603039,0x180697c4e0300e,0xe0380e00a0e00a,0x1384e360d70280a,0x1384e1246c1246c,0x304e3284913849,0x12c060184b0304e,0x304e35cd70280a,0x30390204e021b4,0x361080100442,0x38020084e03800,0x140f0380f01401,0x3c0e03c0103c01,0x38380e03903c01,0x10001000010e442,0x6b401008010e442,0x34010380103c01,0x4010040103c01,0x6bc400043800442,0x3c011000000800,0x3c011000002400,0x390040000001,0x280203c0100038,0x3c0103c0198402,0x8390066000802,0x40f03c0100838,0xe005004d90e00f,0x3c010e43800410,0x140a0140a01438,0x18050140901409,0x140a028050180a,0x140a0140601805,0x140a0140a01806,0xdc09024370340a,0x180a0180d0283f,0x180a0280e0280a,0x18060340a02806,0x28370343703437,0x240a018090183f,0x19b60283f02809,0x18370280902806,0x243f0243f02406,0x180f0180501406,0x280f0180e0180a,0x18390280a01810,0xdc060280601810,0xdc060280602806,0x60dc06]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_4 : List (List Nat) := [[w154,w185,w215,w258,w284,w287,w307],[w0,w104,w154,w185,w215,w258,w287,w307],[w0,w77,w154,w215,w258,w287,w307],[w0,w154,w185,w209,w258,w287,w307],[w0,w154,w185,w215,w244,w258,w287,w307],[w0,w26,w154,w185,w215,w258,w287,w307],[w0,w154,w185,w215,w255,w258,w287],[w138,w154,w185,w215,w258,w287,w307],[w103,w154,w185,w215,w258,w287,w307],[w104,w154,w185,w215,w258,w287,w307,w308],[w104,w154,w160,w185,w215,w258,w287,w307],[w147,w154,w185,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_4 : LevelN true n93_T 8 n93_d8_4 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x51080100405,0x28020080502400,0x14050380f01401,0x140f0140103c01,0x36c380e00500405,0x10001000010e442,0x6dc01008010e442,0x34010380103c01,0x40103c0103c01,0x438004420040d,0x10000008006e040,0x100000240003c01,0x3c0103c01,0x380003900440,0x994020280203c01,0x80203c0103c01,0xe00299c3900666,0x4050140100839,0xe00f004dd0e00f,0x3c010e43800410,0x1438680380e038,0x381080100438,0x28020083802400,0xe038004380e001,0x1b0381243801438,0x20381243802438,0x20380e03802808,0xe0380140a0e008,0xe0050e0380e005,0x240a0280a02409,0xd449028080e00a,0x28970384902808,0x20341240a0200a,0x200a020cc1240a,0x200a0200a0200a,0x280a020370280a,0x28490380a021b7,0x124493304925c49,0x1240a0340a33049,0x2008124de124de,0x25c4925c9812449,0x25c0a25c0a02008,0x280a0200a25c0a,0x20080284937c0a,0x260492604902898,0x200a1240802049,0x2008028080200a,0xe408020390200a,0x1240a0200a0287f,0x20e01240a02015,0x1240a020751240a,0x280a0200a02035,0x280a0200a02035,0x20bd0280a02262,0x1380a021b80280a,0x28491b0491246c,0x200a0207f1247f,0x287f0287f0280a,0x280a028080287f,0x12449124bf124e1,0x124080200a1b1bc,0x124491b0491b00a,0x24090244902008,0x20493884938849,0x200a0200a12408,0x200a0200802808,0x28382fc08020bf,0x381080100438,0xe0050040834800,0xe005018086f406,0x28020083803c01,0xe0060dc060e001,0x28380e03803c01,0xe038310380e005,0x12438348d10e00a,0x24380280a0e06c,0x28380280a0e049,0xe0080203802008,0xe00a020380e008,0x2805018080e038,0x2805008089a802,0x100312c4b0dc06,0x100a38c0400c04,0x2802028020080a,0x99802028060dc06,0x6fc0a390051380a,0x1246c014050280a,0x12409024491b049,0x2010020080e038,0x284b394e504008,0x280a140e412c0a,0xe008020380280a,0x40c9390e60280a,0x200a0200a02010,0x1380a020ba020ba,0x200a0200a02008,0x99c0a0200a02808,0x2e8c9028c9028c9,0x200a020c92e8c9,0x2808020c902810,0xe4e7028c9028c9,0x2010100392e8ba,0x20080280a04008,0xe4e70e4e70280a,0x280a0400802010,0x2e840028ba02008,0x400a0e4082e840,0x28080280804008,0x380e0300502808,0x300d138050300e,0x1380d0300e0380e,0x30090d80903035,0x3c4e040100304e,0x3c0c0dc4e1380c,0x680c0280c0140c,0x380a0380a0400c,0x300a0380a0380a,0x380a0380a0300e,0x280e0280c0380a,0xd80e3a0610300a,0x300c1384e7000e,0x3861038611380e,0x1384e030610380c,0xd8e9138360300c,0x30610d80c0d8e9,0x400c0304e0304e,0x1840c0400c0300c,0x40e03c0f03061,0x4ea0380f0040f,0x41c0340f0040f,0x4340240f0000f,0x4350d80f0000f,0x80f0040a0080f,0x3c0703c0f0044e,0x38420040110810,0x8020380e00000,0x1c0112c4b0040e,0x436108070e038,0x44e1080e00400,0x4010040e00402,0xd80101c0101c01,0x436000020004e,0x2c0001c0100000,0x1c010080200407,0x44b0040703002,0xe0490e00e0e007,0xe0490e0360e06c,0x4380e04e02008,0xe00f0200103c38,0x2b4380e0100e038,0xe0380140e0e038,0x40e1380e0d80e,0x138010e00110801,0xe0000d8380d836,0xe0021383813800,0x4380040100402,0xe04b12c0100438,0x2880701c3837438,0x30380d80b02c38,0x1c010e0381380c,0x140f0e0010e00f,0x2b44b0e00e0e038,0x4011080e0e04b,0x13838000000d838,0xe0380043800802,0x1380e0d80100401,0xd836138010040e,0x4010043813838,0x12c0f0040e12c05,0x40e0040f00405,0xf0040d0040f,0x4350000f00409,0x80f0040a0080f,0x140103c0f0066d,0x404b03c0106c4b,0x361080100442,0x38020084e03800,0x3c0112c0e12c01,0x3b04212c380e04b,0x3b0427080100001,0x40170c0100801,0x44b03c010040e,0x800715c400438,0x3c0171800,0x380004b00673,0x6740080203c01,0x3c01008380084b,0x404b0044b]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_5 : List (List Nat) := [[w74,w104,w154,w215,w258,w287,w307],[w77,w104,w154,w215,w258,w287,w307],[w104,w154,w185,w209,w215,w258,w287,w307],[w104,w154,w185,w209,w258,w287,w307],[w64,w104,w154,w185,w258,w287,w307],[w104,w154,w185,w214,w215,w258,w287,w307],[w1,w104,w154,w185,w215,w258,w287,w307],[w104,w154,w185,w215,w255,w258,w287,w307],[w2,w104,w154,w185,w215,w258,w287,w307],[w154,w192,w215,w258,w287,w307],[w74,w154,w209,w258,w287,w307],[w1,w74,w154,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_5 : LevelN true n93_T 8 n93_d8_5 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x38010380103801,0x24010380103801,0x380e004360380e,0x401005c903801,0x380e0040e00401,0x3800038010380e,0x3800024010d009,0xd40e038010d436,0x24019b00e03801,0x4390380e00409,0xe0266e0380e,0x240e0240903800,0x240e038090040e,0x3809038093d409,0xd8000d80072836,0x4370003600001,0x1cb0d83600036,0x151cc0043715001,0xdc010dc01150a6,0x38010380103801,0x28010380103801,0x14c0e0040e03801,0x4010044e0380e,0x380e0040e00401,0xd00e038010380e,0x38010d40e03801,0x138020280102802,0x380e0040a02801,0x2a6f0380e00439,0x8020280e0280e,0x280e0380a0040a,0x380a0380a3e40a,0x138cb008021384e,0x32c550043732c01,0x4020080132c55,0xdc010084e0084e,0x1003010040dc01,0xd80f0100100c04,0xd80f0d8011d455,0xd84e010020d404,0xd84e024020d009,0x1380a028360d404,0x9c0491243602409,0x154050383603805,0x1c40a1c40a038f7,0x1009010091c471,0x4420043715442,0x1c4530d8bd03855,0x1384e728361c436,0xdc010000000802,0x3dc380e05500437,0xd8360000200800,0xd855008bd0d802,0x84e138710d855,0x1c44e008fa1c44e,0x8751384e00815,0x84e008351384e,0x84e0080a0080a,0x2fc4e138020280a,0x1c40a9c44e13802,0x284e1c40a1c40a,0x8710080a1c4f7,0x13871028021c40a,0x2871028fb0280a,0x1c4bd1c4532f471,0x1c4020084e139cd,0x2f4022f4710084e,0xd8360d8712f471,0x3dc55008bd2f402,0x802008023dc55,0x2f4020084e0084e,0xd800024002f402,0x24000d80002400,0x362a80002400,0x4e0d8360d836,0x360000000000,0xd8000d8362a836,0x58aa0d8003f0aa,0x2800028020d800,0x90240013802,0xd836000b10d836,0x24aa024aa02672,0x2a8090000a00802,0x2a8093f40902436,0x8021384e2a809,0xb32a800138aa,0x8002a8b32a8b3,0x84e0084e00002,0x12c4b2cc002cc00,0x1c0100c0701c03,0xd801100400d80f,0x2c04040070d80f,0x1540c030360100b,0xe4490d80702409,0x3805040070d849,0x12c0912c0903805,0xd8360044200442,0x8550e03815455,0x4370dc0129802,0xe0000d85500000,0x2c0f0040800038,0x2c390e00873838,0x14380383803c01,0xd8381080100438,0xe0011540200838,0x10380000000438,0xe03800c3801038,0xd4040e00b0d00b,0xe0381540802038,0xe0080e4080e00b,0xe0090e03871c0b,0x2b1cb0d8f83e036,0xe0380e03615455,0x2884b12c3800000,0x2c0b138a201c07,0x204e03c0700435,0x1c4e03c080067b,0x284e0300c13810,0x20390204e01c0a,0x1380e0141001c4e,0x280e745d00140e,0x14c0a0284b0284b,0x1380110801109cc,0x13800154001544e,0xdc37004380e04e,0xe0380080200801,0x3c010200200802,0xe438021d20e00c,0xe00e0e00f0040c,0xe042004010e005,0x44e0e0a600000,0xe002008010e038,0xe06c0e0490e04e,0x300c0e0490e0ca,0x2038030380e04e,0xe1c80303802039,0x2b0380283802838,0xe04e1384e138a6,0xd0020083800802,0xd0350d0340d034,0xd4350d5010d034,0x939c9334cd68835,0x408340d27533ccf,0xd1030d0340d034,0xd0340d03441034,0xd0340d0340d034,0xd0340d03474c35,0xd4340d0340d034,0xd4340d0340d034,0xd435334cd0d434,0x33ccd7503533ccf,0xd50541434414cd,0xdc340d4340d104,0xd4340d1040d502,0xd03574c350d034,0xd0400d0350d03f,0xd4750d4350d435,0x604350d4350d435,0x1024f7283f0fda3,0xd5060d0349d840,0xd4350dc3f0dc3f,0xd4350e4400e440,0x100400d4350fc3f,0xe43f1003f75435,0xe4390dc390d039,0xe6820e4390e439,0xe4350e4390e439,0xe4390dc390dc39,0x4290a0d10a42439,0xd4340d4340d435,0xe4390d03f0d035,0xd4350d0390e439,0x72c3f0fda40d435,0xfc350e4390e439,0xe4390e4390d43f,0xe4390e439]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_6 : List (List Nat) := [[w74,w154,w215,w244,w258,w287,w307],[w74,w154,w215,w258,w281,w287,w307],[w77,w154,w215,w258,w281,w287,w307],[w77,w154,w215,w258,w287,w307,w312],[w3,w77,w154,w215,w258,w287,w307],[w154,w185,w209,w215,w258,w281,w287,w307],[w73,w154,w209,w258,w287,w307],[w154,w185,w209,w258,w281,w287,w307],[w154,w185,w209,w258,w287,w307,w312],[w3,w154,w185,w209,w258,w287,w307],[w64,w154,w185,w258,w281,w287,w307],[w154,w155,w185,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_6 : LevelN true n93_T 8 n93_d8_6 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0xdc374300142c01,0x4340040e0050d,0x42c35004340040e,0x4010043542c01,0xfd0b0050b00401,0x50e0fc0000035,0x409a100e75c09,0x4350d4350d40e,0x948010fc370dda5,0x3f00678348d2,0xd43f000340fc09,0x350fc0900435,0xdc000043f0003f,0xfc000fc010dc00,0x43c370dc000d43f,0x349d9005100d401,0xde87a183900439,0xd4010dc370dc3f,0x770010d4d234835,0x10c010fc3700437,0x44f0dc3710401,0x5d410c0110d12,0x434774340040e,0x434004354480e,0x4430040110c01,0xfc4301c0110c07,0x5d8510fc000016f,0x778090058211044,0x40e0040977c0e,0xe43901c010dc37,0x3f001d50fc07,0xfc090003f0043f,0x4357803f00034,0xdc000dc0000409,0xe40b0e40001c01,0x78435111d900407,0xdddc00435005e2,0xe68801c010fc37,0x454390040710039,0xe4370dd160dc07,0x43701c390043f,0x1e9120045b00444,0x21c370dc5d11001,0xd45d0d40103801,0xd4011351203801,0x1c010040100401,0x1107a1e84401c01,0x2801224020085d,0x3801029e4039e3,0xe407004370dc01,0x8021744401c39,0xd07a0d4011747a,0xd5e50d4441d517,0x4370dc010d001,0x1740101c390e407,0x28011740202802,0x45d0080217401,0x1c5d0300217407,0x2383701c8d0e401,0xe401798390dc37,0x1a004468040dc07,0x1e804010041e804,0x1806010900dc37,0x10490200801004,0x18370184d0dc0e,0x10350dc350100e,0x18061a4041e87a,0xe437018060dc91,0x180a0dc3902008,0x100e0dc0a0180e,0x107a1e80601869,0x20080100401806,0x18370187a01049,0x18060183401037,0x18060200602006,0x18370180a01869,0x21e60e4370dc0a,0xdc8e0183701837,0x40e0043723408,0x40e0043900435,0xe40e0040e0e40a,0x434124390040a,0x839004cc12439,0x46b0080a0040a,0x4910dc0822439,0x124cc0046d00511,0x1b8370dccc12401,0x20010040100401,0x1247a1e84912401,0xdc011b4020086b,0xe4080203900437,0x3307a008021ac49,0x2049004490dc01,0x4020080112408,0x839020021ac08,0xdc370dc080e401,0x110441f87e11039,0x2583110440fc3f,0xdc441083602436,0x2f5121100110801,0xfc442f43f1743f,0x1280400c44111d5,0x8040d04400c4d,0x3c010100000002,0xd444010751f844,0x12c4b0040f00444,0x70e03801c01,0x103f0fc0000802,0x10340fc090d402,0x834008090d444,0x2fcbf030022f4bd,0x1100a1100a1100c,0x1049124401103f,0x10490fc4901004,0xd435411040d504,0xd5d30d4350d502,0xd4350d4350d435,0x1d4350d4350d435,0xd4350d4350d504,0x94dcd9a1ae69d84,0xd4350d6796f25a,0xd4350d4750d435,0xd4350d4750d435,0xd4350d4350d435,0xa55e97a1e70d435,0x1f8444812048120,0x85d0085d1107e,0x139ea028026145d,0x2f40213802029eb,0x30bf2fc0c008bd,0x79c442f444174bd,0x1744400802174bd,0x135ec1344a2f402,0x134020d45d2f4bd,0x2fc0c008bd2f402,0x9220fc3f030bd,0x110757b4751f835,0x875008357b835,0x2fcbf030022f4bd,0x80a0085d0080c,0x85d0080a0085d,0x85d0300217402,0x48cbf008021740c,0x2fcbd2f5242f40c,0xcbd030bf009ef,0x214850100301004,0x1a4061a4061a404,0x2fcbd018062f586,0x180a2f4bf02008,0x104e2f40a0184e,0xde801004010bd,0x106901006018bd,0x20081240401806,0x18352f4bd01004,0x2f4bd010bd018bd,0x18044943f0fc4d,0x124080200401006,0x2f4062f4060d404,0x1806018061d404,0x1a4060180801808,0x2f406028067c0bd,0x2f4bd0d4bd02806,0x2f4062f4087bcbf,0x2f523020bd49006,0x13802138bf02802,0x2fc492f402028bf,0x2fc022f4492fc02,0xd4492fc021d449,0x2802028022fc02,0x21202fc021ac02,0x1b0491246c498bd,0x86b1248621849,0x2f40261c6b0086b,0x2fc08020bf008bd,0x7a449124492fc49,0x1ac49008022fc6c,0x20490086c12402,0x9270fc3f12408,0x200812402124bd,0x20020080200849,0x8022fc080086b,0x2fcbd2f4bd020bf,0x10c000fc000fc00,0xfc3f0fcb30003f,0x7c43f0000900129,0x340fc0900035,63,0x4ad2b4ac0b0000b,0x5d008021752b,0x97cc367c809,0x2c002ccb300036,0x85d2cc0b2c4b1,0x4b4b30005d11002,0x174b32cd2845c4d,0x2ccb30004d00034,0xb2ccb102c00,0x5d0080a0085d,0xfc020085d0000a,0x1000c0085d02c00,0x2cc0b4b8b10000b,0x3f2c4b32cd2f,0x380e038b302cb1,0xd8090380903809,0x38090380902c0b,0x38090384e0240e,0x240e0380b03809,0x380b0340e02c39,0xd80b0340b0380e,0x400b0140b0240b,0x280e0280b1380e,0x380b03c0e0380b,0x140b03c0b0dc0e,0x400b4c00b0240b,0x380e02c0b0d80e,0x380e0380e1380e,0x380b0380e0380e,0xd80b1383602c0e,0x2c3602c360d80b,0x1384e02c0b02c0b,0x2c4e1380b1384e,0x2c390e40b]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_7 : List (List Nat) := [[w150,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w258,w283,w287,w307],[w154,w185,w215,w244,w258,w274,w287,w307],[w154,w185,w215,w258,w274,w287,w307],[w34,w154,w185,w215,w255,w258,w287,w307],[w34,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w242,w258,w287,w307],[w154,w185,w215,w244,w258,w287,w307,w311],[w41,w154,w185,w215,w255,w258,w287,w307],[w41,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w244,w258,w281,w307],[w3,w154,w185,w215,w255,w258,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_7 : LevelN true n93_T 8 n93_d8_7 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x14050000501405,0xd014050000d,0x50000900005,0xa0140500009,0x50000a01405,0xf0000500131,0x14050003901405,0x14050140501410,0x14090140000005,0x50140502805,0x1400014050dc05,0x90240501405,0x758090340900009,0x280a0280a0280a,0x340d0000d03400,0x2400028090340d,0x2400,0x28000000900009,0x280a0280a0000a,0x4030dc000dc00,0x10000000400c01,0x14010d40200835,0x3c010140403804,0xe00b0040401001,0x10e40402c38,0x8010e4030fc01,0x380103c010d401,0xdc0f034011340f,0x40103c0103c01,0x4380040b00439,0xfc00008000d404,0xf0240003c01,0x40f0053203d32,0x3c3f0000f0000f,0x40002c0002c01,0x4350080a0080f,0xfc020080f0040f,0x40b0e00202c01,0x4cc0b03c0103c0f,0xe0010400b03c01,0x40f02c0f00439,0x180f0040f0180f,0x3c0103c0100406,0x75d3413a5600406,0x180603c060180f,0x180f0040600442,0x350180603c06,0x18060180600006,0x3c0603c0601805,0x18020180201806,0x3c010180601806,0x7d0010280601806,0x280603c060e006,0x280e0280e0280e,0x28060184e0280e,0x280f03c0f03c0e,0x3c0f028060180f,0x380e0280e95c0a,0x380e0380e0d80e,0x380e018061380e,0x3406038060340e,0x3c060180f0380e,0x138360380e0380e,0xd80e0d83601806,0x240e0380602406,0xd83603c060180f,0x2806138060d836,0x18060140603806,0x184e0184e01806,0x38063140f03806,0x380f0180502806,0x18390380e01810,0x1c0603c0603c10,0x20a201c0702007,0x38080203502c0b,0x12c080200c03008,0x201001c08a8408,0x1c0501c0a02008,0x201001c1002005,0x4007325d002808,0x20107613501c08,0x20100200804008,0x20080200804008,0x20080201002010,0x20100200802008,0x14050200501405,0x200d014050200d,0x14050200901405,0x200a0200502009,0x14050200a02005,0x200f0140502037,0x20050200e02005,0x14050140501410,0x20050140501405,0x14050140a01408,0x2005015d101405,0x24090241001408,0x200a0280902409,0x340d0340a02808,0x2410020080400d,0x2409024080200a,0x20080400902409,0x20080280802810,0x20080400802008,0x110420040110810,0x3c050044400000,0x1740f0040503c0e,0x12c4b0045d00802,0x108070e03801c01,0x5d9004000045d,0x44d03c0e0040f,0x1080f0043703c0d,0x45d004020045d,0x1c0101c0100401,0x3c090000f00401,0x43503c3500034,0x20005d1100f,0x1c01000000045d,0x4dc0f0080702c00,0x400f01c0f03c01,0x8070040200801,0x1c0112c0101c0c,0x18380e00601838,0x348d1138060180a,0x18060e00601838,0x4060043701842,0xe006018384d806,0x6000d201806,0xe0010180601806,0x180603c080040f,0x18060180604006,0x8060080601806,0x4060040f0e001,0x18060040603c06,0x204b0200100538,0x204b01c070204b,0x4e4080204b02c0b,0x1c070200c03008,0x20020201001c02,0x12c080204b01d3a,0x44b7686b0204b,0x4b0200800408,0x20080200800008,0x12c070200f00407,0x8080200200810,0x40070080202008,0x384b0140101c02,0x3c010144b03c01,0x340103c0103801,0x3c010240003c01,0x280203c010d400,0x3c014ec0203c01,0x41b0200f0040f,0x401108100200f,0x1ad110000044442,0x12c4b0046b00802,0x1084b0200812c01,0x109db004000046b,0x46b004020046b,0x200112c0100401,0x20006b44401,0x12c01000000046b,0x80f0040002000,0x2002020011ac02,0x12c010200f00402,0x110420040110810,0x3c0f0044400000,0x45d0080217401,0x30010280f03c0f,0x45d1080c0e038,0x401005dc00400,0x4020045d10801,0x3c0103c010045d,0x4010e00103001,0x5d1100100000,0x3c000045d00002,0xe0000300103c00,0x4014f00f00800,0x40f0053d03c0f,0xe43903c380040f,0x80103c0c03c01,0x3c0103c0203c0a,0x85d030021740c,0x12c0a0093803c0c,0x84b0080a12c02,0x204b0084b0084b,0x80a008021a439,0x4f810040020080a,0x350d41013e4f93e,0x1ac4b0200812c40,0x12c4b0086b00802,0xe4d30e43934c02,0x34c4b0200812c40,0x86b0e40200839,0x200812c0212c4b,0x350020086b1004b,0x200212c4b00840,0x12c37020024fc39,0x8020080200837]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_8 : List (List Nat) := [[w154,w156,w185,w215,w258,w287,w307],[w149,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w258,w282,w287,w307],[w2,w154,w185,w215,w258,w281,w287],[w154,w185,w215,w258,w281,w287,w301,w307],[w154,w185,w215,w258,w287,w301,w307],[w17,w154,w185,w215,w258,w281,w287,w307],[w17,w154,w185,w215,w258,w287,w307],[w154,w215,w258,w281,w287,w303,w307],[w154,w185,w258,w281,w287,w306,w307],[w25,w154,w185,w215,w258,w281,w287,w307],[w25,w154,w185,w258,w281,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_8 : LevelN true n93_T 8 n93_d8_8 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0x280e0280e0380e,0xd80a0380e0280e,0x280c0304e0280e,0x9ac0a0380e0280e,0x280e0380a0300e,0x300d0380c0e40a,0x380d0300e0380e,0x30090380903036,0x300a0304e0300e,0x300f0381003005,0x300f030370380e,0x380c0280c0140a,0xd80e0400c50140,0x1380e0380e0380e,0x380e0380e0300c,0x300e0380c0380e,0xd8360300c13836,0xd80c0d8360d836,0x304e0304e03036,0xe40c0300c0300c,0x8050140503039,0x14050080d01405,0x809014050080d,0x8050080901405,0x80a008050080a,0x8050094100805,0x839014050080f,0x14050141001405,0x14050240501405,0x14020080501405,0x14050dc050080a,0x14056c80501402,0x24090240902405,0x28020080a02809,0x34020340d0080a,0x80a0240d0340d,0x24090080902402,0x8090240902402,0x28020280200802,0x108370083700802,0x1004200401,0x45d0080217440,0x40503c0e03c05,0x300103c0f0040f,0x4391080c0e038,0x4391084000400,0x40f0045d00402,0x3c0d0044d03c0e,0x4010040f00437,0x100010e00103001,0x440000020005d,0x3403c090000f,0x40f0043503c40,0xe0000300100000,0x80a0080f00400,0x80f0040f00537,0x30020300117402,0x3c0103c0f00402,0x400c03c015080c,0x300f004390e001,0x30380303803038,0x30380303803038,0x7d839030100400c,0xe4380dc0c0e402,0x51545514020dc37,0x17440360d810145,0x7dc0a0085d00802,0x35cd700802029f8,0xe4d70e43935c02,0xe4020083935c40,0xe4d77e4390085d,0x1000235cd700802,0x840360020085d,0x8027e840100d8,0x28020080235cd7,0x85d0080a00802,0x528390080217402,0x7ec0f0040f62979,0x4010040f0040f,0x52dde52c0701c01,0x3580e03c0e03de3,0x108011080f52c0f,0x3c3603df27a801,0x1100f7f40f7f036,0x7f84e03c0011000,0x624027fea303c0f,0x3c0f03df704002,0x12c010400f015fb,0x3e000400f12c01,0x38070e03801c0f,0x380e0380e0380e,0x380e0384e0380e,0x3cad0380f03c0e,0x401003c0f03c0f,0xd80e0401036c0e,0x1380e0380e0380e,0x380f0380e0380e,0x380e0340e03c0e,0x38100380e0340e,0xd836138360400e,0x3c360d80f0d836,0x380e0240e0d80e,0x40360d8100240e,0x1380e03c4e1380f,0x280e0380e0280e,0x3c0f0404e13810,0x14ad03c0f0380e,0x40100400f3580f,0x4010014db0380e,0x108010044200401,0x9781100000044,0x40e03dfb80402,0xe03801c0112c4b,0x14010158b5e807,0x40103c0103dfb,0x7914c77d4c01c07,0x3c0d8080f4500f,0x240f7cdeb03c0d,0x3e0403e030240f,0xa900f03e050280f,0x400f03c0f7e010,0x140f03e060400f,0x34050140501405,0x14050340501405,0x24050140502405,0x14050280501405,0x38050140502805,0x140503c0501405,0x40050140503805,0x14050140501405,0x14050140501405,0x14050140502805,0x14050140503c05,0x24090240904005,0x280a0280a02409,0x3c0d0340f0280a,0x28090400d03410,0x240f0240902409,0x40090241003c09,0x3c0a0280a0280f,0x400a0280a02810,0x4a0400f3900f,0x630020097b12800,0x8080f0380f03c01,0x44b12c0103c01,0xe0071080100442,0x8007b04a01c38,0x5440003c0145c00,0x1340f134000e80f,0x4000000103c01,0x1120040145c42,0x3c0101c0b00007,0x3c0181c0222c02,0x6a50080203c01,0x9120040182042,0x1df90300204007,0xdc0f0040f03c01,0x4010400f01ca0,0x8241003c4b00401,0x40703c0703c01,0x108010044200407,0x3c01634020097c,0x3c010240f0d80f,0x3f0044b12c01,0x1c380e0070fc00,0x45c010080155442,0xe80f5580103c01,0x3c010d00f55c01,0xfc420040100401,0x4070fc0100001,0x1d40203c0100407,0x3c0103c0182802,0x82c3f0043f00802,0x40070083f00000,0x3c0101c4003002,0x1d320fc0f0000f,0x1000010400f,0x3c010fc1003c4b,0x1c0b0000703c07,0x108000004400044,0x1120040000437,0x20004400401,0x40900000,0x1100702c0001c01,0x80dfc0004400000,0x15680010800,0x44111e000001,0xd40000c4d00004,0x80011000,0x3f0000003c01,0x4000000103c01,0xd40001c0b00007,0x1000b0fc0000044,0x2c0002c0000000,0x11000110000003f,0x830010055a10800,0x2001ee11000,0x55c03c3f0020d,0x2c0001c0100000,0x5f4420040110807,0x3c0f0058e00802,0x40f0060403dfd,0xe03801c0112c4b,0x4020055a10807,0x3c4d0040f005e5,0x43503d480044d,0x1c01004010040f,0x80f0040101c01,0x40f0060e00835,0x1c01a98020080f,0x4077e80c00810,0x12c1003c0703c0f,0x1c0f0060f0400f,15]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8_9 : List (List Nat) := [[w25,w154,w185,w258,w287,w307],[w28,w154,w185,w215,w258,w281,w287,w307],[w28,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w258,w281,w312],[w153,w154,w185,w215,w258,w287,w307],[w109,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w257,w258,w287,w307],[w154,w157,w185,w215,w258,w287,w307],[w144,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w245,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l8_9 : LevelN true n93_T 8 n93_d8_9 :=
  levelStep_fast (nl := 172) (nx := n93_x7) (hintWords 1024 6 [0xd5480d4350d435,0xd435520350d435,0x5200f0d4350d435,0x41495241003d48,0xd4354c9324c932,0x3d485200f0d435,0xd5480414952410,0x5200f0d43552035,0x41485241003d48,0x5241003d485200f,0x400f5200f04149,0x108020098900978,0x9120040200437,0x2001ee11002,0x802004010083f,0x80203c010080a,0x4007008014f002,0x8075740c00802,0x17402815fe0098f,0x95e00802009e1,0x8021740235e07,0x1120a008d800802,0x3c010080283802,0x40203c0100802,0x4007008010080f,0x30020080201c02,0x8440200a1003002,0x80e8480e00805,0x8370345d35c05,0x84d03a135780e,0x8350d6141100d,0x8340261536009,0x3c0203c0f00835,0x3c020640202802,0x680c028020400c,0x4dd374dd3704002,0x85d110d836044,0x35c026405d0085d,0x30e63980c008d7,0x7884435cd8174d7,0x1744400802174d7,0x3980c008d735c02,0x80217444030d7,0x8d735c02174d8,0x3c02030e63980c,0x400c03c0200802,0x35c020400203002,0x589625896203002,0x1997e0fc3f0fc3f,0x3e068000f64466,0xdc370dc370dc37,0xdc370fc370dc37,0xdc0f798370dc37,0xdc3703c370de09,0x7bc3f0dc370dc37,0xfc0f0fc3f0fc3f,0xdc3703e0f0fc3f,0x3e1023c0f0dc37,0xdc370dc3785837,0x14050143785c37,0x14050340501405,0x24050140503405,0x14050240501405,0x28050140502805,0x14052840501405,0x364050140503c05,0x14050400501405,0x14050140501405,0x14050140501405,0x14050140501437,0x24090140501439,0x280a0240902409,0x340d0280a0280a,0x340d0340d0340d,0x24090240902809,0x24090240902409,0x280a0280a02409,0x590370280a0280a,0x380e0380e0dc37,0x380e0380e0380d,0x38090380e0380d,0x380e0383603809,0x384e0380a0380a,0x3810039650380f,0x38dd0381003805,0x380e038050380f,0x380e0380e0380e,0x380e0380e0380e,0x380e0380e0dc0e,0x38360380e0e40e,0x384e0380e0380e,0x380e0380e0380e,0xd80e0380e0380e,0xd8360d8360d84e,0xd8360d8360d836,0x1384e1384e13836,0xdd660dc4e1384e,0xfd6759d6759c37,0x18058603f0fc3f,0x1a40e864050180e,0xdc691a4060197f,0x20080e43701806,0xdc370dc370dc39,0x18370dc0d0dc3f,0x8680e0dc0d0180e,0xdc06018370dc4d,0xdc37018060dc69,0x183f0fc3702008,0xfc090fc3f01809,0xfc06019f01a43f,0xdc06018370fc3f,0xdc060e40802039,0x19390180f01968,0x18100200f01810,0x18100180f02169,0x20060dc060dc06,0xdc060e4080e406,0xdc0801a160e437,0x380f03c0f0dc06,0x380e0380e0380e,0x1380e0380e0380e,0x3c4b12c0f03c0e,0xe40e0380e12c0f,0x380e12c0d0384b,0x12c360380d12c0e,0x380e12c0903809,0x12c0a0380a12c4e,0x12c0e12c0f12c0e,0x12c0512c0f12c05,0x381012d6a12c0e,0x380e0380e03836,0x3c0e0380e0384e,0x380e12c0f12c4b,0xd8360d84e0d84b,0x12c0f12c4b03c36,0x12c4b03c4b0d836,0x12c4b1384e12c0f,0x14050144b12c4b,0x14380340501438,0x24050143803405,0x14380240501438,0x28050143802805,0x14385ac3801438,0x38380143803c38,0x14050403801438,0x14050140501405,0x14050140a01405,0xe0050143701438,0x40050e03801405,0x24090240902409,0x280a0280a0280a,0xe0100e00d03438,0x24090280904038,0xe0090243802409,0x2838040380e010,0xe0100e00a0280a,0xe0380e03804038,0xfc3f5b16c5b16c,0x3806014380fc3f,0x196d0383801406,0xe006018385b406,0xdc37030380e00c,0x34380fc370dc37,0x38380340603806,0x5b437018060dc37,0xe00c0e00601838,0x24060fc3803038,0x5b43f024380fc06,0x18380fc3f01806,0x30380e00c0e006,0x180f0181004006,0x300f019680196e,0x181a0300a0180f,0xdc060dc0601810,0x180c0181003006,0xdc380183703010,6]) n93_cfg n93_l7 n93_len7 rfl (by decide +kernel)
def n93_d8 : List (List Nat) := (((n93_d8_0 ++ n93_d8_1) ++ (n93_d8_2 ++ (n93_d8_3 ++ n93_d8_4))) ++ ((n93_d8_5 ++ n93_d8_6) ++ (n93_d8_7 ++ (n93_d8_8 ++ n93_d8_9))))
theorem n93_l8 : LevelN true n93_T 8 n93_d8 := (LevelN_append (LevelN_append (LevelN_append n93_l8_0 n93_l8_1) (LevelN_append n93_l8_2 (LevelN_append n93_l8_3 n93_l8_4))) (LevelN_append (LevelN_append n93_l8_5 n93_l8_6) (LevelN_append n93_l8_7 (LevelN_append n93_l8_8 n93_l8_9))))
def n93_x8 := toC16 n93_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len8 : 118 = n93_d8.length := by decide +kernel
def n93_d9_0 : List (List Nat) := [[w128,w154,w185,w215,w258,w287,w307],[w90,w154,w185,w215,w258,w287,w307],[w137,w154,w185,w215,w258,w287,w307],[w98,w154,w185,w215,w258,w287,w307],[w143,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w258,w287,w302,w307],[w0,w154,w185,w215,w258,w287,w307],[w104,w154,w185,w215,w258,w287,w307],[w74,w154,w215,w258,w287,w307],[w77,w154,w215,w258,w287,w307],[w154,w185,w209,w215,w258,w287,w307],[w154,w185,w209,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l9_0 : LevelN true n93_T 9 n93_d9_0 :=
  levelStep_fast (nl := 118) (nx := n93_x8) (hintWords 1024 6 [0x34110141e0d005,0x241e0341c0141c,0xd40a0d40504835,0xd4050d40a0d405,0x5bc360dc050dc36,0xe4050e4360d405,0x34050340579436,0x2434014340e809,0x140a0140a01435,0x14360143601436,0x24350241103436,0xd40d5c0350d434,0xfc0d0d4350280a,0xd40d1000d0d40d,0xd409028090d435,0x24400243f0243f,0x283f0283502440,0xfd710284002835,0x381d0d0090fc40,0x24120381d0241c,0xd40e044350241c,0xd4090d40e0d409,0xdc0e0dc090d40e,0xe4090d40e5c809,0x38097a0090e40e,0xd0090d40903809,0x240e024340e809,0x240e0240e0240e,0x24350d00e0240e,0x38350d01203809,0xd00e0d0350384e,0xd40e0d00e0d00e,0xfc350244e02435,0x10009100090fc09,0xd44e0fc4e0d409,0x1003f5cc4e1004e,0x4c05080350143f,0x800d070050700d,0xd0050d0090d405,0x14145d00a0d409,0x138370143713975,0x1439139eb01576,0x140d015ec13839,0x2809014090140d,0x5d00a0d4050d456,0x138051380513805,0x24091580d13805,0x280a04c0d5dc35,0x1680d1680d15835,0x158351680d1680d,0x24351580902809,0x24350243502435,0x28560285602856,0x7c17a5e57802856,0x281c0381f0d40a,0x381c028140381f,0x28340383402835,0x5ec0e04d7402835,0x5f00a0dc0e0dc0a,0xe40e0e40a7c40e,0x380a0380a7c80a,0x5d00a0380a0380a,0x28351580a0d40a,0x280e0280e0280e,0x3836038560d40e,0x380a028560d57d,0xd40e0d40e0d414,0x1597e0d40e0d40e,0x158361580a0297f,0xd8350d8350d835,0x2856028560d835,0x605800285602856,0x14230dc057e182,0x341c0141c03421,0x14340243501423,0x29750143502434,0x3df90283501435,0xe5866140509184,0x34057f9fd0e405,0x24050240503405,0x624370280502805,0x158403c3701437,0x24ae036010158a,0x28ae0358c2bc09,0x343703d8d2bc0a,0x638af034af0340f,0x3d900240a0258f,0x648096440f0dc09,0x828370299303c09,0x3c0a6580a6540f,0x380e0383703c37,0x1380e0d80e0d80e,0xdd890dc0e1380e,0x900e0dc0e0dc37,0xdc0e65c0e80037,0xdc3f0383603837,0xdd980384e03837,0x381c0380e0dc0e,0xdc240381c03822,0xd9990fc0e0dc0e,0xdc360dc3f0d84e,0x38370383f0d836,0xfc360fc340d837,0x1384e0dc4e0dc36,0x13837038370399a,0xdc4e6704e84435,0xdc370dc370dc23,0xe4370dc0e84c37,0x14250e4050dc0e,0x341c0141c03427,0x14340243901425,0x28390144002439,0x16140283901435,0xe437014370e439,0x3405098390e59f,0x24050240503405,0x65c050280502805,0xe4390e40568005,0x2439034db36cdb,0x2839034400e409,0x3439035a10e40a,0x100390343903439,0x100400240a025a2,0xe4090e40910009,0xe40a6900a68c09,0xe40a0e439029a5,0x8837038390e439,0x900f0880e0700f,0xd0360d40f0700e,0x5ec0f0d4360d00f,0x8704e0d40f0d44e,0x6a1a703c216100f,0x3a206a43903c39,0xd80e0d80e0380e,0x3c0e1380e1380e,0x2b4ad2b43703984,0x3c437039a00398b,0x3c4376ac0e0d80e,0x380f6b00e1380e,0x38370383703c37,0x6bc36138366b9ad,0xd9b003c370d80f,0x3c371380f0d9b1,0xdc0f139b3139b2,0x48120d0120dc0f,0xd1000d41140034,0xfc340d5b40d035,0xd434100340d434,0x5dc120e8340d170,0xfc3f6317d0d435,0xd62110040809ab,0xfc3a0d0350d1b5,0x100348b03f0e834,0x6dc346d8400e834,0x100408b4350fc3f,0x503f1003f6e035,0xd5000d41405035,0x4d000d4560d435,0xd44d0d44d0d44d,0xd4751d4350d44d,0x6618d050350d456,0x889a183a036b217,0x158350d43515835,0x1d4351d4351d435,0xd4560d4561d435,0x6e9b90d4560d456,0x5415054158c5bb,0x1d4351d4350d435,0x1d4340d4350d435,0xd4350d4351d434,0xfd8e5f8350d435,0x88c40102046b43f,0xd435158350dc34,0x400350d4350dc34,0xd434158350d434,0x6d4350d4340d434,0xd4350d0350d434,0x100340d4340fc34,0xd0280d4350d434,0xdc3f0d43505834,0xd4351d4350dc3f,0x1d4350e4400e440,0xd0350d4350d034,0xd0350fc3a0d434,0x100750d0350fc75,0xd035100750d035,0xd4350fc3f0d475,0x1003f6f03510040,0xd415054150543f,0x15835158351d475,0x8619963d7f15835,0xd62468a0f815ae,0xd5bd0d4350d456,0xd4560d4350d456,0xd44d0d44d0d44d,0x1d4350583a0d44d,0x1d4351d4351d435,0xd4560d4560d456,0x8d9c06fdbe0d456]) n93_cfg n93_l8 n93_len8 rfl (by decide +kernel)
def n93_d9_1 : List (List Nat) := [[w64,w154,w185,w258,w287,w307],[w154,w185,w212,w215,w258,w287,w307],[w1,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w244,w258,w287,w307],[w2,w154,w185,w215,w258,w287,w307],[w154,w185,w215,w258,w281,w287,w307],[w154,w185,w215,w258,w287,w307,w312],[w3,w154,w185,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l9_1 : LevelN true n93_T 9 n93_d9_1 :=
  levelStep_fast (nl := 118) (nx := n93_x8) (hintWords 1024 6 [0xd0340d4340d434,0xe835158340d03a,0xd03f0d03f0d015,0x5816058400d040,0x640560d43515816,0x10040819af0fc3f,0xd4340d4560d225,0xd1280d03f0d056,0xfc3f159280d040,0x704351004015835,0xa4290a43f1003f,0xfc3f0fc3503c29,0xd0340fc3503c3f,0x3c350d4350d43f,0x1004081c0f0dc37,0xdc3f0fc3703e26,0xd03f0dc3503c37,0xd4350dc3f0d037,0xdc3703c350d437,0xdc350dc400dc0f,0xfc3f0d40f05c37,0xd00f0fc3f0d40f,0x3c390fc3503c2a,0xd0350fc3f0fc39,0xdc340dc3f0d03f,0xd03f0d00f0dc37,0x3c370dc0f0d03f,0xdc0f0d44010035,0x708390e4390dc0f,0xdc398e4390e439,0xdc390e4390e439,0xe4390e42b0e439,0xe4350e4390e435,0xe4370e4370e439,0x60180b0390e5c4,0x100340d04006018,0xfd920d4350d435,0xe4390e4396c43f,0xe4390e4390e439,0xe4390e5b610039,0xe4390e4350e439,0x100390e4390e439,0xfc400d0400d035,0xe4340d43f10034,0xe4340e4390e439,0xe4390d43f0fc35,0xe4390e4390e439,0xfc350b42d0b42d,0x719c55d40f0d43f,0xd4565ec0f8fa3d,0xdc3764c0f15835,0x8a1a366e0b03e1b,0x6dc350dc3f15837,0xdc37135360dc0f,0xdc35158371340f,0x3c370dc0f15835,0xd40f4d8374d837,0xd00f0d4350d03f,0x1583f0d43f15835,0xfc3503c370dc0f,0x3c190dc370fc35,0xe5ca7240f0b835,0xd43790a410e40f,0x1583503c370dc37,0xddcd03c3515835,0xe4390e6440dc0f,0xe6460e4390e5cf,0xe4390e4390e437,0xe4340e4390e437,0xbc390e4400e439,0xdc390dc390e439,0x68300e43974439,0x100401001a0681a,0x658560d43515840,0xe5940e5b38699c,0xe4390e4390e439,0xe4390e4400e439,0xe4390e4560e439,0x100390e4390e439,0x100401004010056,0xe4390e44010040,0xe4351583515839,0xe4350e4390e439,0xe4390e43974839,0xfd710c4310c431,0x6005d175785cc3f,0x759d5751d36140f,0x3c370dc0f69c0f,0x54037040390e410,0x540376e1120dc3f,0xdc0f6e5120dd12,0xdc37401d713512,0xdc0f1340f15950,0x40370e41003c37,0x7043f1743f6f9bc,0xe9d80d03f0d40f,0xd00f76dda0d5d9,0xe41003c370dc0f,0xd45d7240f04039,0x7340f0d40f775dc,0x90c1003e480dc37,0xe40f041d20e439,0xdc370cc3704032,0xdc100e40f77839,0xfc3f06c1b06c1b,0x604691a5790fc3f,0xe4390dc370dc37,0xdc3777c370e439,0xdc37780370dc37,0xdc370fc370dc37,0xdc376e8370dc37,0xdc370dc370dc37,0xdc37158370dc37,0x400370dc370dc37,0xfc3f0fc3f6fc3f,0xe4390dc370dc37,0xdc370fc370e439,0xdc370d0370dc37,0xe4390e4390dc37,0xdc370dc3778437,0x778390dc370d437,0xcc370dc370dc37,0xe40f0dc320dc37,0x964390e40f78839,0xe40f0e4390dc0f,0xd0390e40f0dc37,0xe40f100390e40f,0x968390e40f0d439,0x6c370dc310e40f,0xfc400c8320c832,0x6086b1ad7a1003f,0xe43903c370dc0f,0xdc390e4370e439,0xdc390e43710039,0x3c370dc0f6ec39,0x700400e4370e437,0xdc0f1003f1003f,0xe4390e43903c37,0x7383903c370dc0f,0xe40f0e4390e439,0x390dc370dc37]) n93_cfg n93_l8 n93_len8 rfl (by decide +kernel)
def n93_d9 : List (List Nat) := (n93_d9_0 ++ n93_d9_1)
theorem n93_l9 : LevelN true n93_T 9 n93_d9 := (LevelN_append n93_l9_0 n93_l9_1)
def n93_x9 := toC16 n93_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len9 : 20 = n93_d9.length := by decide +kernel
def n93_d10_0 : List (List Nat) := [[w154,w185,w215,w258,w287,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l10_0 : LevelN true n93_T 10 n93_d10_0 :=
  levelStep_fast (nl := 20) (nx := n93_x9) (hintWords 512 7 [0xe8756f0e070381c,0x5d2e7722b15ae370,0x15b1575c461eed89,0x3fcad778015a00ff,0x15a0056bc400ad00,0x5eaf3002b400ad00,0x644757cbd8e8ac56,0x15afc3abe8eb203a,0x600ad7f2b648ad93,0x65b0581]) n93_cfg n93_l9 n93_len9 rfl (by decide +kernel)
def n93_d10 : List (List Nat) := n93_d10_0
theorem n93_l10 : LevelN true n93_T 10 n93_d10 := n93_l10_0
def n93_x10 := toC16 n93_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len10 : 1 = n93_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_L : LowN true n93_R n93_T 11 :=
  lowSearch n93_B n93_l10 (by decide +kernel)


def raw : Nat := 6125123825759292074
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n93_T) (V := 13) (p0 := 1) (p1 := 13) (p2 := 31) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n93_B n93_L h hlt

end PEqualNP.Outside.V_meta_128057__k13

theorem PEqualNP.Outside.V_meta_128057__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125123825759292074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125123825759292074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128057__k13.upper, PEqualNP.Outside.V_meta_128057__k13.lower⟩
