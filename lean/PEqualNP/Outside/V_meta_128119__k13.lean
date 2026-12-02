import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128119__k13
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


def w0 : Nat := 0xc0c0c0c

def w1 : Nat := 0xc0c0c0c0

def w2 : Nat := 0xcccc0000

def w3 : Nat := 0xcccccccc

def w4 : Nat := 0xf0f00000

def w5 : Nat := 0xf0f0f0f0

def w6 : Nat := 0xfafafafa

def w7 : Nat := 0xffaaffaa

def w8 : Nat := 0xfff0fff0

def w9 : Nat := 0xffff0000

def w10 : Nat := 0xaaaa0000aaaa

def w11 : Nat := 0xcccc0000cccc

def w12 : Nat := 0xf0f0f0f0f0f0

def w13 : Nat := 0xff000000ff00

def w14 : Nat := 0x5000000ff0000

def w15 : Nat := 0xa000a000a000a

def w16 : Nat := 0xf000000ff0000

def w17 : Nat := 0xaa00aa00aa00aa

def w18 : Nat := 0xaaaaaa00aaaaaa

def w19 : Nat := 0xcc00cc00cc00cc

def w20 : Nat := 0xcccccc00cccccc

def w21 : Nat := 0xf000f000f000f0

def w22 : Nat := 0xfa00fa00fa00fa

def w23 : Nat := 0xfc00fc00fc00fc

def w24 : Nat := 0xff00ff00000000

def w25 : Nat := 0xff00ff00f000f0

def w26 : Nat := 0x202020202020202

def w27 : Nat := 0x2aa02aa02aa02aa

def w28 : Nat := 0x300030003000300

def w29 : Nat := 0x500050005000500

def w30 : Nat := 0x5050000ffff0000

def w31 : Nat := 0xa0a0a0a0a0a0a0a

def w32 : Nat := 0xc0c0c0c0c0c0c0c

def w33 : Nat := 0xc0c0c0ccccc0c0c

def w34 : Nat := 0xc0c0c0ccccccccc

def w35 : Nat := 0xc0c0c0cffff0c0c

def w36 : Nat := 0xc0ccccc0c0ccccc

def w37 : Nat := 0xcae0cae0cae0cae

def w38 : Nat := 0xf000f000f000f00

def w39 : Nat := 0xf040f040f040f04

def w40 : Nat := 0xf0a0f0a0f0a0f0a

def w41 : Nat := 0xf0a0f0affaaffaa

def w42 : Nat := 0xf0f00000f0f0000

def w43 : Nat := 0xf0f0000ffff0000

def w44 : Nat := 0xf0f0f0f00000000

def w45 : Nat := 0xf0f0f0f0f000f00

def w46 : Nat := 0xf0f0f0ff0f0f0f0

def w47 : Nat := 0xf5f00000f5f0000

def w48 : Nat := 0x2222222222222222

def w49 : Nat := 0x2a2a2a2a2a2a2a2a

def w50 : Nat := 0x3030303030303030

def w51 : Nat := 0x30303030f0f0f0f0

def w52 : Nat := 0x3030f0f03030f0f0

def w53 : Nat := 0x3232323232323232

def w54 : Nat := 0x3330333033303330

def w55 : Nat := 0x33330000ffff0000

def w56 : Nat := 0x33f333f300000000

def w57 : Nat := 0x3f3f00003f3f0000

def w58 : Nat := 0x4444444444444444

def w59 : Nat := 0x4c4c4c4c4c4c4c4c

def w60 : Nat := 0x5050505050505050

def w61 : Nat := 0x50d0d0d050d0d0d0

def w62 : Nat := 0x5500550055005500

def w63 : Nat := 0x5550555055505550

def w64 : Nat := 0x5555000055550000

def w65 : Nat := 0x5555550055555500

def w66 : Nat := 0x5f000f005f000f00

def w67 : Nat := 0x80c0f0f080c0f0f0

def w68 : Nat := 0x8888888888888888

def w69 : Nat := 0x88cc888888cc8888

def w70 : Nat := 0x88cc88cc88cc88cc

def w71 : Nat := 0xa0a0a0a0a0a0a0a0

def w72 : Nat := 0xa0a0f0f0a0a0f0f0

def w73 : Nat := 0xa0aaa0aaa0aaa0aa

def w74 : Nat := 0xa2a2a2a2a2a2a2a2

def w75 : Nat := 0xa8a8a8a8a8a8a8a8

def w76 : Nat := 0xaa00aa00aa00aa00

def w77 : Nat := 0xaa0aaa0aaa0aaa0a

def w78 : Nat := 0xaa222222aa222222

def w79 : Nat := 0xaaa0aaa0aaa0aaa0

def w80 : Nat := 0xaaa8aaa8aaa8aaa8

def w81 : Nat := 0xaaaaaaaaaaaaaaaa

def w82 : Nat := 0xaaaaaaaafafafafa

def w83 : Nat := 0xaaaaffaaaaaaffaa

def w84 : Nat := 0xaaeeaaeeaaeeaaee

def w85 : Nat := 0xaaeeeeeeaaeeeeee

def w86 : Nat := 0xaaffaaaaaaffaaaa

def w87 : Nat := 0xaeaeaeaeaeaeaeae

def w88 : Nat := 0xafaaafaaafaaafaa

def w89 : Nat := 0xb0b0b0b0b0b0b0b0

def w90 : Nat := 0xbb00bb00bb00bb00

def w91 : Nat := 0xc0c00000c0c00000

def w92 : Nat := 0xc0c0c0c0c0c0c0c0

def w93 : Nat := 0xc0c0ccccc0c0cccc

def w94 : Nat := 0xc8c8c8c8c8c8c8c8

def w95 : Nat := 0xcc00cc00cc00cc00

def w96 : Nat := 0xcc0c0000ffff0000

def w97 : Nat := 0xcc0ccc0ccc0ccc0c

def w98 : Nat := 0xcc44cc44cc44cc44

def w99 : Nat := 0xccc0ccc0ccc0ccc0

def w100 : Nat := 0xcccc0000cccc0000

def w101 : Nat := 0xcccc8888cccc8888

def w102 : Nat := 0xcccccccc00000000

def w103 : Nat := 0xcccccccc0000cccc

def w104 : Nat := 0xcccccccc0c0c0c0c

def w105 : Nat := 0xccccccccc0c0c0c0

def w106 : Nat := 0xcccccccccccccccc

def w107 : Nat := 0xcceecceecceeccee

def w108 : Nat := 0xdcdcdcdcdcdcdcdc

def w109 : Nat := 0xddccddccddccddcc

def w110 : Nat := 0xe0e0e0e0e0e0e0e0

def w111 : Nat := 0xeaeaeaeaeaeaeaea

def w112 : Nat := 0xecececececececec

def w113 : Nat := 0xeeaaeeaaeeaaeeaa

def w114 : Nat := 0xeeeeeeeeeeeeeeee

def w115 : Nat := 0xf000f000f0f0f0f0

def w116 : Nat := 0xf0a0f0a0f0a0f0a0

def w117 : Nat := 0xf0c0f080f0c0f080

def w118 : Nat := 0xf0f00000f0f00000

def w119 : Nat := 0xf0f00000ffff0000

def w120 : Nat := 0xf0f0f0f000000000

def w121 : Nat := 0xf0f0f0f00000f0f0

def w122 : Nat := 0xf0f0f0f0f000f000

def w123 : Nat := 0xf0f0f0f0f0f0f0f0

def w124 : Nat := 0xf0f0f0f0fffff0f0

def w125 : Nat := 0xf0f5f0f500000000

def w126 : Nat := 0xf0faf0faf0faf0fa

def w127 : Nat := 0xf0fcf0fcf0fcf0fc

def w128 : Nat := 0xf0fff0fff0f0f0f0

def w129 : Nat := 0xf2f2f2f2f2f2f2f2

def w130 : Nat := 0xf300f300f300f300

def w131 : Nat := 0xf3f30000f3f30000

def w132 : Nat := 0xf400f400f400f400

def w133 : Nat := 0xf4f4f4f4f4f4f4f4

def w134 : Nat := 0xf5f0f5f0f5f0f5f0

def w135 : Nat := 0xfa00fa00fa00fa00

def w136 : Nat := 0xfaf0faf0faf0faf0

def w137 : Nat := 0xfafa0000fafa0000

def w138 : Nat := 0xfafaaaaafafaaaaa

def w139 : Nat := 0xfafafafa00000000

def w140 : Nat := 0xfafafafafafafafa

def w141 : Nat := 0xfbaafbaafbaafbaa

def w142 : Nat := 0xfc00fc00fc00fc00

def w143 : Nat := 0xfc54fc54fc54fc54

def w144 : Nat := 0xfcf0fcf0fcf0fcf0

def w145 : Nat := 0xfcfcccccf0f00000

def w146 : Nat := 0xfcfcf0f0fcfcf0f0

def w147 : Nat := 0xfcfcfcfcf0f0f0f0

def w148 : Nat := 0xfcfcfcfcfcfcfcfc

def w149 : Nat := 0xff000000ff000000

def w150 : Nat := 0xff005500ff005500

def w151 : Nat := 0xff00ff00ff00ff00

def w152 : Nat := 0xff00ff00fff0fff0

def w153 : Nat := 0xff0aff0aff0aff0a

def w154 : Nat := 0xff0cff0cff0cff0c

def w155 : Nat := 0xff0fff0fff00ff00

def w156 : Nat := 0xff44ff44ff44ff44

def w157 : Nat := 0xffa0ffa0ffa0ffa0

def w158 : Nat := 0xffaaaaaaffaaaaaa

def w159 : Nat := 0xffaaffaa00000000

def w160 : Nat := 0xffaaffaa0f0a0f0a

def w161 : Nat := 0xffaaffaaffaaffaa

def w162 : Nat := 0xffccff88ffccff88

def w163 : Nat := 0xffccffccffccffcc

def w164 : Nat := 0xfff0fff0ff00ff00

def w165 : Nat := 0xfff0fff0fff0fff0

def w166 : Nat := 0xfffafffa00f000f0

def w167 : Nat := 0xfffafffaff00ff00

def w168 : Nat := 0xfffafffaffaaffaa

def w169 : Nat := 0xfffafffafffafffa

def w170 : Nat := 0xfffcfffcfffcfffc

def w171 : Nat := 0xffff000000000000

def w172 : Nat := 0xffff00000f0f0000

def w173 : Nat := 0xffff0000f0f00000

def w174 : Nat := 0xffff0000ffff0000

def w175 : Nat := 0xffff00aaffff00aa

def w176 : Nat := 0xffff88ccffff88cc

def w177 : Nat := 0xffffaaaaffffaaaa

def w178 : Nat := 0xffffccccffffcccc

def w179 : Nat := 0xfffff0f0f0f0f0f0

def w180 : Nat := 0xffffff00ffffff00

def w181 : Nat := 0xffffffff00000000

def w182 : Nat := 0xffffffff00f000f0

def w183 : Nat := 0xffffffff0c0c0c0c

def w184 : Nat := 0xffffffff0f0a0f0a

def w185 : Nat := 0xffffffff0f0f0000

def w186 : Nat := 0xffffffffc0c0c0c0

def w187 : Nat := 0xffffffffcccc0000

def w188 : Nat := 0xfffffffff0f00000

def w189 : Nat := 0xfffffffff0f0f0f0

def w190 : Nat := 0xffffffffff00ff00

def w191 : Nat := 0xfffffffffff0fff0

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
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d1_0 : List (List Nat) := [[w106,w110],[w108,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1_0 : LevelN true n4_T 1 n4_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_d1 : List (List Nat) := n4_d1_0
theorem n4_l1 : LevelN true n4_T 1 n4_d1 := n4_l1_0
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2_0 : List (List Nat) := [[w106,w114,w123],[w48,w106,w123],[w71,w106,w123],[w60,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 64 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 4 = n4_d2.length := by decide +kernel
def n4_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 :=
  levelStep_fast (nl := 4) (nx := n4_x2) (hintWords 4 32 [0xe4]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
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

def n5_T : Nat := 0xac00ac00ac00ac0
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n5_B n4_B n4_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [64,0x80,0x200,0x800]
def n5_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4_0 : LevelN true n5_T 4 n5_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_d4 : List (List Nat) := n5_d4_0
theorem n5_l4 : LevelN true n5_T 4 n5_d4 := n5_l4_0
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)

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
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d2_0 : List (List Nat) := [[w81,w106,w123]]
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
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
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

def n13_T : Nat := 0x606060606060606
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4]
def n13_QM : List Nat := [1,8,16,32,64,0x80]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 63 2 6 64 65 0xfff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d1_0 : List (List Nat) := [[w140,w148],[w31,w32]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1_0 : LevelN true n13_T 1 n13_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_d1 : List (List Nat) := n13_d1_0
theorem n13_l1 : LevelN true n13_T 1 n13_d1 := n13_l1_0
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 2 = n13_d1.length := by decide +kernel
def n13_d2_0 : List (List Nat) := [[w81,w123,w148],[w31,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 2) (nx := n13_x1) (hintWords 2 64 [2]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 32 [0xc6]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x672067206720672
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n14_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n14_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xcccc,4,[2,3,0],false) :=
  mkSlice (w := 2) n14_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s3 : SliceProp true n14_R n14_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n14_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s4 : SliceProp true n14_R n14_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n14_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s5 : SliceProp true n14_R n14_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n14_B n13_B n13_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xff,3,[2,0,1],false),(0xff00,4,[0,1,2],false)]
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
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(4,[]),(5,[]),(3,[]),(5,[(1,0,2)]),(2,[(1,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[1,0,2,1]],[1,4,5,6,9,10],[0,2,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,16,32,64,0x200,0x400]
def n14_QM : List Nat := [1,4,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d4_0 : List (List Nat) := [[w81,w88,w106,w123,w151],[w38,w81,w106,w140,w151],[w81,w87,w106,w123,w151],[w81,w106,w113,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x908]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5_0 : List (List Nat) := [[w38,w81,w106,w123,w151],[w81,w106,w123,w140,w151],[w32,w81,w106,w123,w151],[w81,w95,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 :=
  levelStep_fast (nl := 4) (nx := n14_x4) (hintWords 16 16 [0x3359334303102383,0x107766525222d234,0x20a03443952210,0xb001100010304010,0x303050f0001002,67]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 4 = n14_d5.length := by decide +kernel
def n14_d6_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l6_0 : LevelN true n14_T 6 n14_d6_0 :=
  levelStep_fast (nl := 4) (nx := n14_x5) (hintWords 16 16 [0x1a15e4425292c112,0x8445141b]) n14_cfg n14_l5 n14_len5 rfl (by decide +kernel)
def n14_d6 : List (List Nat) := n14_d6_0
theorem n14_l6 : LevelN true n14_T 6 n14_d6 := n14_l6_0
def n14_x6 := toC16 n14_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len6 : 1 = n14_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 7 :=
  lowSearch n14_B n14_l6 (by decide +kernel)

def n15_T : Nat := 0x6e6e6e6e6e6e6e6e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,32,64]
def n15_QM : List Nat := [1,16,0x80]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 7 5 3 8 0x1249 0x7fff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d1_0 : List (List Nat) := [[w74,w106]]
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
def n15_d2_0 : List (List Nat) := [[w71,w81,w106],[w31,w81,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 64 [1]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 32 [0xe4]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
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

def n16_T : Nat := 0x2cec2cec2cec2cec
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n16_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n16_B n10_B n10_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n16_s0
  · exact n16_s1
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n16_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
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

def n17_T : Nat := 0x6e006e006e006e
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n17_B n15_B n15_L (by decide +kernel)
def n17_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32,64]
def n17_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x124a3488]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)

def n18_T : Nat := 0x6e7a2a006e7a2a
def n18_R : List Nat := [0,1,2,3,4]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n18_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n18_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xcccccccc,7,[0,2,4,3],false) :=
  mkSlice (w := 2) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n18_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s4 : SliceProp true n18_R n18_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s5 : SliceProp true n18_R n18_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n18_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s6 : SliceProp true n18_R n18_T (0xff00ff00,5,[0,2,1,4],false) :=
  mkSlice (w := 8) n18_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s7 : SliceProp true n18_R n18_T (0xffff,5,[3,0,2,1],false) :=
  mkSlice (w := 0) n18_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s8 : SliceProp true n18_R n18_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,7,[0,2,4,3],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xff00ff,5,[4,0,1,2],false),(0xff00ff00,5,[0,2,1,4],false),(0xffff,5,[3,0,2,1],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
  · exact n18_s4
  · exact n18_s5
  · exact n18_s6
  · exact n18_s7
  · exact n18_s8
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(5,[]),(7,[]),(2,[]),(6,[]),(8,[]),(4,[]),(2,[(0,0,3)]),(4,[(0,0,2)]),(2,[(1,0,3)]),(4,[(1,0,2)]),(6,[(1,0,3)]),(8,[(1,0,3)]),(4,[(1,0,3),(0,1,4)]),(7,[(0,1,3)]),(4,[(1,0,3)]),(5,[(1,0,1)]),(7,[(1,0,1)]),(6,[(2,0,3)]),(2,[(1,0,2)]),(6,[(0,0,2)]),(7,[(2,1,3)]),(6,[(2,0,2)]),(5,[(1,0,1),(0,2,4)]),(2,[(3,0,3)]),(0,[(0,0,3)]),(7,[(1,0,1),(0,2,4)]),(5,[(2,0,1)]),(2,[(0,2,3),(1,0,2)]),(4,[(0,2,3),(1,0,3)]),(2,[(2,0,2)]),(4,[(2,0,3)]),(2,[(2,0,3),(1,2,4)]),(7,[(2,0,1)]),(2,[(2,0,2),(2,3,4)]),(0,[(2,0,2)]),(4,[(3,0,2),(2,1,4)]),(2,[(3,0,2),(2,1,4)]),(8,[(0,0,2)]),(4,[(3,0,2)]),(2,[(3,0,2)]),(2,[(3,2,3),(3,0,2)]),(2,[(0,2,3)]),(4,[(0,2,3)]),(2,[(0,2,3),(1,0,4)]),(4,[(0,2,3),(1,0,4)]),(2,[(0,2,3),(2,0,4)]),(4,[(0,2,3),(2,1,4)]),(6,[(2,2,3)]),(2,[(1,2,3)]),(4,[(1,2,3)]),(4,[(2,2,3),(1,0,4)]),(2,[(3,2,3)]),(4,[(2,2,3)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1,3]],[1,3,5,9,11,12,13,14,17,18,19,21,22],[0,2,4,6,7,8,10,15,16,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,32,0x200,0x800,0x1000,0x2000,0x4000,0x20000,0x40000,0x80000,0x200000,0x400000]
def n18_QM : List Nat := [1,4,16,64,0x80,0x100,0x400,0x8000,0x10000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 56 56 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w81,w101,w116,w149],[w81,w101,w117,w149]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 2 = n18_d3.length := by decide +kernel
def n18_d4_0 : List (List Nat) := [[w81,w101,w116,w151,w174],[w81,w101,w123,w149,w161],[w81,w101,w117,w151,w174],[w81,w101,w123,w149,w162],[w11,w81,w106,w116,w149],[w67,w70,w81,w151,w174],[w70,w72,w81,w151,w174],[w20,w61,w81,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 2) (nx := n18_x3) (hintWords 64 10 [0xe79e38]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 8 = n18_d4.length := by decide +kernel
def n18_d5_0 : List (List Nat) := [[w81,w101,w123,w151,w161,w174],[w81,w106,w123,w149,w161,w177],[w106,w123,w149,w161,w177],[w70,w81,w123,w151,w174,w177],[w62,w81,w101,w123,w151,w174],[w81,w101,w123,w151,w162,w174],[w47,w81,w106,w116,w151,w174],[w81,w101,w123,w149,w151],[w70,w81,w123,w151,w174,w176],[w66,w72,w81,w106,w151,w174],[w62,w72,w81,w106,w151,w174],[w20,w81,w85,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 :=
  levelStep_fast (nl := 8) (nx := n18_x4) (hintWords 128 9 [0x1282e408720e47b8,0xd24346922438712,0xf7464b182e58712,0x1932e4c99381c83b,0x193310c993265d99,0x2287c9e2a7]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5_1 : List (List Nat) := [[w20,w78,w81,w123,w151,w174],[w69,w81,w86,w123,w151,w174],[w69,w81,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_1 : LevelN true n18_T 5 n18_d5_1 :=
  levelStep_fast (nl := 8) (nx := n18_x4) (hintWords 64 10 [0x19658ff1]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := (n18_d5_0 ++ n18_d5_1)
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := (LevelN_append n18_l5_0 n18_l5_1)
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 15 = n18_d5.length := by decide +kernel
def n18_d6_0 : List (List Nat) := [[w81,w106,w123,w151,w161,w174,w177],[w106,w123,w151,w161,w174,w177],[w10,w106,w123,w151,w161,w174],[w62,w81,w106,w123,w151,w174,w177],[w81,w101,w123,w151,w174],[w81,w106,w123,w149,w151,w177],[w81,w106,w123,w151,w175],[w81,w106,w123,w150,w174],[w70,w81,w123,w151,w174],[w62,w64,w81,w106,w123,w151,w174],[w13,w64,w81,w106,w123,w151],[w81,w106,w123,w151,w158,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l6_0 : LevelN true n18_T 6 n18_d6_0 :=
  levelStep_fast (nl := 15) (nx := n18_x5) (hintWords 128 9 [0x606e48c716e070d,0xd1c383030c0c384,0x31a49d13243468d,0x406346841a3418e,0x31c5018e2834183,0x142850a0d1c50703,0x40eeca8d2810a13,0x60648d3c0c0c303,0x1b1e6c79b206ca80,0xf004038720f0db8,0x70e426807a00780,0x100e1c80f1e3c790,0x124488070e1df90,0x43a4893a24e4092,0x12241c3bf0e78912,0x120e483922448f92,0x102040810204092,0x220e483872418312,0x70e483062489122,0x70e1c9060c48387,0x102040862418907,0x3060c1830204081,0x2448051870e1d183,0x23060c183060d224,0x7460c183068c387,0x163400183060d187,0x3060c1a60098025,0x34c95325a002000,0x307452bb4a0c183,0x3060d3264c98183,0x40f455060618183,0x13a10e9d061a129,0x1d08115842410e9d,0x2f5ebd7ae5cb971d,0x40810183060c183,0x804201050014004,0xc10206060c183]) n18_cfg n18_l5 n18_len5 rfl (by decide +kernel)
def n18_d6_1 : List (List Nat) := [[w106,w123,w151,w158,w174],[w18,w106,w123,w151,w174],[w20,w81,w123,w151,w174],[w65,w81,w106,w123,w151,w174],[w81,w83,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l6_1 : LevelN true n18_T 6 n18_d6_1 :=
  levelStep_fast (nl := 15) (nx := n18_x5) (hintWords 128 9 [0x2e060c1835cb972e,0x3061020408b972e,0x408117af5ebc183,0x3060c183060c184,0x102040811a10204,0x3060c0830604081,0x3060c02040804214,0x40810203060c1b0,0x30810204060c183,0x310110043000c183,0x408c8183060d880,0x3060c1b162c5884,0x4060c1830810204,0x60c0c1830610204,0x304204020014280,0x60c10183080c306,0x3060c31d4674387,0x2a800285001c383,0x3060c10810d4455,0x4c1840c18203]) n18_cfg n18_l5 n18_len5 rfl (by decide +kernel)
def n18_d6 : List (List Nat) := (n18_d6_0 ++ n18_d6_1)
theorem n18_l6 : LevelN true n18_T 6 n18_d6 := (LevelN_append n18_l6_0 n18_l6_1)
def n18_x6 := toC16 n18_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len6 : 17 = n18_d6.length := by decide +kernel
def n18_d7_0 : List (List Nat) := [[w76,w81,w106,w123,w151,w174],[w81,w106,w123,w151,w161,w174],[w10,w81,w106,w123,w151,w174],[w62,w81,w106,w123,w151,w174],[w81,w106,w123,w149,w151,w174],[w81,w106,w123,w151,w174,w180],[w13,w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l7_0 : LevelN true n18_T 7 n18_d7_0 :=
  levelStep_fast (nl := 17) (nx := n18_x6) (hintWords 128 9 [0x306141830618183,0x3060c403060c483,0x30e0c183060c18a,0x102040810210183,0x3060c183020c081,0x312244890204081,0x30624489120c183,0x3060c50a1428183,0xc023008b022c083,0x3060c1860c0c083,0xb1731d0172e0083,0x616181860c0c58b,0xb162c5850c18306,0x69a186060618303,0xc18203080c18306,0x30d381860c1860c,0x60e183060818306,0x70a1c3870810206,0x70e203870e80387,0x79e18387061d087,0x10e1c3bf061c386,0x102040810204081,0x40e1c20402040ba,0x2040810204080201,0x2142850840e1c220,0x3081c384081c384,0x30a14183060c303,0x8060c1c0340c183,0x3060c183520c183,0x13404203060c383,0x3060c1a902a409a,0x1a35040bb020c083,0x1a3468183060cd1a,0x2952a5483060c19a,0x2c58b2983060c183,0x43060c1ad5ab56ac,0x3060e283020e203,0x47a10203060e703,0x3060d62c58b0204,0x307181ac0614185,0x2c0810204060c183,0x2d0620188060c184,0x2d060c183060eb83,0x3060c1840810203,0x3060c184060c303,0x368d1a3466cd9b3,0x10c10387080c306,0x3366ce3860c18306,0x40e1c2030c181b3,0x30a183060c19986,0x340c10387080c306,0x4060c4060c18306,0x306183060c18183,0x1060c1c8060c183,0x36c0c1830a0c183,0x306dc1830620183,0x376cd9b360c0c183,0x7080c18306ddbb7,0x36cd9b368410387,0x40e1c3b6080c183,0x3081c384060c183,0x203060c183]) n18_cfg n18_l6 n18_len6 rfl (by decide +kernel)
def n18_d7 : List (List Nat) := n18_d7_0
theorem n18_l7 : LevelN true n18_T 7 n18_d7 := n18_l7_0
def n18_x7 := toC16 n18_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len7 : 7 = n18_d7.length := by decide +kernel
def n18_d8_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l8_0 : LevelN true n18_T 8 n18_d8_0 :=
  levelStep_fast (nl := 7) (nx := n18_x7) (hintWords 128 9 [0x3810204080a14285,0x50b09d407eee0b9,0x50a142850a14285,0x810204081020405,0x8af9ebc]) n18_cfg n18_l7 n18_len7 rfl (by decide +kernel)
def n18_d8 : List (List Nat) := n18_d8_0
theorem n18_l8 : LevelN true n18_T 8 n18_d8 := n18_l8_0
def n18_x8 := toC16 n18_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len8 : 1 = n18_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 9 :=
  lowSearch n18_B n18_l8 (by decide +kernel)

def n20_T : Nat := 0x9a9a9a9a9a9a9a9a
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,16,0x80]
def n20_QM : List Nat := [1,4,32,64]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 15 4 4 16 0x1111 0xffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d1_0 : List (List Nat) := [[w50,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1_0 : LevelN true n20_T 1 n20_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_d1 : List (List Nat) := n20_d1_0
theorem n20_l1 : LevelN true n20_T 1 n20_d1 := n20_l1_0
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2_0 : List (List Nat) := [[w81,w92,w123],[w81,w106,w148],[w50,w81,w106],[w50,w81,w123],[w50,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 64 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 5 = n20_d2.length := by decide +kernel
def n20_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 5) (nx := n20_x2) (hintWords 8 21 [0x4688]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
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

def n22_T : Nat := 0x8388838883888388
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n22_B n15_B n15_L (by decide +kernel)
def n22_Z : List SliceD := [(0xff00,4,[1,2,0],true)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[3,7,8,9,15],[0,1,2,4,5,6,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,0x80,0x100,0x200,0x8000]
def n22_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n24_T : Nat := 0xbcbcbcbcbcbcbcbc
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,16,32,0x80]
def n24_QM : List Nat := [1,2,64]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 7 5 3 8 0x1249 0x7fff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d1_0 : List (List Nat) := [[w59,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l1_0 : LevelN true n24_T 1 n24_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 0) rfl rfl (by decide +kernel)
def n24_d1 : List (List Nat) := n24_d1_0
theorem n24_l1 : LevelN true n24_T 1 n24_d1 := n24_l1_0
def n24_x1 := toC16 n24_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len1 : 1 = n24_d1.length := by decide +kernel
def n24_d2_0 : List (List Nat) := [[w68,w106,w123],[w58,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 1) (nx := n24_x1) (hintWords 2 64 [1]) n24_cfg n24_l1 n24_len1 rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 2 = n24_d2.length := by decide +kernel
def n24_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 2) (nx := n24_x2) (hintWords 4 32 [0xe4]) n24_cfg n24_l2 n24_len2 rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xeadaeadaeadaeada
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n25_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xf0f0,4,[0,3,1],true) :=
  mkSlice (w := 4) n25_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n25_B n24_B n24_L (by decide +kernel)
def n25_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f0,4,[0,3,1],true),(0xff,4,[1,0,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,3,4,6,7,9,11,13,14,15],[0,2,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n25_QM : List Nat := [1,4,32,0x100,0x400,0x1000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d5_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xa9a000aa0055]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)

def n26_T : Nat := 0xacacacacacacacac
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,32,0x80]
def n26_QM : List Nat := [1,2,16,64]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 15 4 4 16 0x1111 0xffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d2_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2_0 : LevelN true n26_T 2 n26_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 1) rfl rfl (by decide +kernel)
def n26_d2 : List (List Nat) := n26_d2_0
theorem n26_l2 : LevelN true n26_T 2 n26_d2 := n26_l2_0
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 1 = n26_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 3 :=
  lowSearch n26_B n26_l2 (by decide +kernel)

def n28_T : Nat := 0xacf0acf0acf0acf0
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n28_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n28_B n26_B n26_L (by decide +kernel)
def n28_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n28_s0
  · exact n28_s1
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xafa4]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)

def n30_T : Nat := 0xaca0aca0aca0aca
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n30_B n10_B n10_L (by decide +kernel)
def n30_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n30_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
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

def n32_T : Nat := 0xaee0aee0aee0aee
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n32_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w81,w106,w123,w151]]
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

def n34_T : Nat := 0xefe0efe0efe0efe
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n10_B n10_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n34_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n35_T : Nat := 0xeefaeefaeefaeefa
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n35_QM : List Nat := [1,4,0x100,0x1000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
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

def n36_T : Nat := 0xeefaee00eefaee
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n36_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n36_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n36_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n36_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xffff,4,[0,2,1,3],false) :=
  mkSlice (w := 0) n36_B n35_B n35_L (by decide +kernel)
def n36_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff,4,[0,2,1,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[1,2,3,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23],[0,4,8,10,16,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def n36_QM : List Nat := [1,16,0x100,0x400,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w81,w123,w151,w163,w174],[w13,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 2 = n36_d4.length := by decide +kernel
def n36_d5_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 :=
  levelStep_fast (nl := 2) (nx := n36_x4) (hintWords 8 21 [0xd1368d000]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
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

def n38_T : Nat := 0x2fe02fe02fe02fe
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n38_B n10_B n10_L (by decide +kernel)
def n38_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n38_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n39_T : Nat := 0x9898989898989898
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,16,0x80]
def n39_QM : List Nat := [1,2,4,32,64]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 31 3 5 32 0x421 0x7fff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w53,w81]]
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
def n39_d2_0 : List (List Nat) := [[w81,w106,w140],[w50,w81,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 1) (nx := n39_x1) (hintWords 2 64 [0]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 2 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 2) (nx := n39_x2) (hintWords 4 32 [0x6c]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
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

def n40_T : Nat := 0xaf40af40af40af4
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,4,[3,2,0],true) :=
  mkSlice (w := 2) n40_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n40_B n39_B n39_L (by decide +kernel)
def n40_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[3,2,0],true),(0xf0f,4,[0,3,1],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[2,4,5,6,7,9,11],[0,1,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,16,32,64,0x80,0x200,0x800]
def n40_QM : List Nat := [1,2,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w81,w106,w134,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
def n40_d4_0 : List (List Nat) := [[w76,w81,w106,w123,w151],[w81,w106,w123,w151,w161],[w17,w81,w106,w123,w151],[w62,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 1) (nx := n40_x3) (hintWords 8 21 [0xa314514ca]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 4 = n40_d4.length := by decide +kernel
def n40_d5_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 4) (nx := n40_x4) (hintWords 16 16 [0x9876000000111211,0x111211000000]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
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

def n42_T : Nat := 0x1a1a1a1a1a1a1a1a
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,16]
def n42_QM : List Nat := [1,4,32,64,0x80]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 31 3 5 32 0x421 0x7fff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d1_0 : List (List Nat) := [[w81,w89],[w111,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l1_0 : LevelN true n42_T 1 n42_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 0) rfl rfl (by decide +kernel)
def n42_d1 : List (List Nat) := n42_d1_0
theorem n42_l1 : LevelN true n42_T 1 n42_d1 := n42_l1_0
def n42_x1 := toC16 n42_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len1 : 2 = n42_d1.length := by decide +kernel
def n42_d2_0 : List (List Nat) := [[w81,w114,w123],[w58,w81,w123],[w81,w92,w123],[w50,w81,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2_0 : LevelN true n42_T 2 n42_d2_0 :=
  levelStep_fast (nl := 2) (nx := n42_x1) (hintWords 2 64 [2]) n42_cfg n42_l1 n42_len1 rfl (by decide +kernel)
def n42_d2 : List (List Nat) := n42_d2_0
theorem n42_l2 : LevelN true n42_T 2 n42_d2 := n42_l2_0
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 4 = n42_d2.length := by decide +kernel
def n42_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 4) (nx := n42_x2) (hintWords 4 32 [0xe4]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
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

def n43_T : Nat := 0x7a407a407a407a4
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n43_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n43_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xcccc,4,[3,0,2],true) :=
  mkSlice (w := 2) n43_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xf0f,3,[3,1,0],false) :=
  mkSlice (w := 0) n43_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s4 : SliceProp true n43_R n43_T (0xff,4,[0,2,1],false) :=
  mkSlice (w := 0) n43_B n39_B n39_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[3,0,2],true),(0xf0f,3,[3,1,0],false),(0xff,4,[0,2,1],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
  · exact n43_s4
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(4,[]),(2,[]),(1,[]),(1,[(0,0,2)]),(4,[(3,0,2)]),(4,[(1,0,2)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(0,[(1,0,1)]),(4,[(1,1,2)]),(0,[(3,0,1)]),(4,[(3,1,2)]),(2,[(3,0,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[2,5,7,8,9,10],[0,1,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [4,32,0x80,0x100,0x200,0x400]
def n43_QM : List Nat := [1,2,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 15 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d3_0 : List (List Nat) := [[w81,w123,w143,w151],[w37,w81,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 2 = n43_d3.length := by decide +kernel
def n43_d4_0 : List (List Nat) := [[w81,w106,w123,w151,w157],[w81,w106,w123,w151,w153],[w15,w81,w106,w123,w151],[w17,w31,w106,w123,w151],[w31,w81,w123,w148,w151],[w31,w32,w81,w123,w151],[w17,w81,w107,w123,w151],[w17,w81,w98,w123,w151],[w81,w106,w123,w126,w151],[w17,w81,w123,w148,w151],[w17,w32,w81,w123,w151],[w17,w81,w106,w123,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 2) (nx := n43_x3) (hintWords 32 12 [0x120f1906730083]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_d4_1 : List (List Nat) := [[w81,w123,w148,w151,w165],[w32,w81,w123,w151,w165],[w79,w81,w106,w123,w151],[w77,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_1 : LevelN true n43_T 4 n43_d4_1 :=
  levelStep_fast (nl := 2) (nx := n43_x3) (hintWords 2 64 []) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_d4 : List (List Nat) := (n43_d4_0 ++ n43_d4_1)
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := (LevelN_append n43_l4_0 n43_l4_1)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 16 = n43_d4.length := by decide +kernel
def n43_d5_0 : List (List Nat) := [[w71,w81,w106,w123,w151],[w31,w81,w106,w123,w151],[w17,w81,w106,w123,w151],[w81,w123,w148,w151],[w32,w81,w123,w151],[w81,w106,w123,w151,w165],[w21,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 :=
  levelStep_fast (nl := 16) (nx := n43_x4) (hintWords 32 12 [0x840006300020,0x425101e0,0x146020848319000,0xa9042a4e4100420,0x10411b8084b0c63,0x127381082290428,0x1a86a18c135005a,0x5ac1b00c835e14b,0x234631918c22c63,0x6e58d0518023484,0xe6c310f74268380,0x421004019064,0x2100018c00f0020,0x100001380010000]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 7 = n43_d5.length := by decide +kernel
def n43_d6_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6_0 : LevelN true n43_T 6 n43_d6_0 :=
  levelStep_fast (nl := 7) (nx := n43_x5) (hintWords 32 12 [0x144220c02f08c24,0xa08441887324864,85]) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_d6 : List (List Nat) := n43_d6_0
theorem n43_l6 : LevelN true n43_T 6 n43_d6 := n43_l6_0
def n43_x6 := toC16 n43_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len6 : 1 = n43_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 7 :=
  lowSearch n43_B n43_l6 (by decide +kernel)

def n44_T : Nat := 0xafe0afe0afe0afe
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800]
def n44_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w81,w106,w123,w151]]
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)

def n45_T : Nat := 0x1a001a001a001a
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n45_B n13_B n13_L (by decide +kernel)
def n45_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,16]
def n45_QM : List Nat := [1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23000440]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)

def n48_T : Nat := 0x1e1e1e1e1e1e1e1e
def n48_R : List Nat := [0,1,2]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16]
def n48_QM : List Nat := [1,32,64,0x80]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 15 4 4 16 0x1111 0xffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d1_0 : List (List Nat) := [[w114,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l1_0 : LevelN true n48_T 1 n48_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 0) rfl rfl (by decide +kernel)
def n48_d1 : List (List Nat) := n48_d1_0
theorem n48_l1 : LevelN true n48_T 1 n48_d1 := n48_l1_0
def n48_x1 := toC16 n48_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len1 : 1 = n48_d1.length := by decide +kernel
def n48_d2_0 : List (List Nat) := [[w81,w114,w123],[w114,w123],[w48,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 1) (nx := n48_x1) (hintWords 2 64 [0]) n48_cfg n48_l1 n48_len1 rfl (by decide +kernel)
def n48_d2 : List (List Nat) := n48_d2_0
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := n48_l2_0
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 3 = n48_d2.length := by decide +kernel
def n48_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 3) (nx := n48_x2) (hintWords 8 21 [0x5458]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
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

def n49_T : Nat := 0x1efe1efe1efe1efe
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n49_B n15_B n15_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n49_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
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

def n51_T : Nat := 0x2fc02fc02fc02fc
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n51_B n48_B n48_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n51_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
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

def n52_T : Nat := 0x2fcfefc02fcfefc
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n52_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n52_B n38_B n38_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n52_s0
  · exact n52_s1
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25],[0,1,8,16,17,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000]
def n52_QM : List Nat := [1,2,0x100,0x10000,0x20000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d5_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x131a489000]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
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

def n54_T : Nat := 0x6f206f206f206f2
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n54_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n54_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n54_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n54_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n54_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s5 : SliceProp true n54_R n54_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n54_B n13_B n13_L (by decide +kernel)
def n54_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
  · exact n54_s5
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[(2,0,2)]),(5,[(1,1,2)]),(2,[]),(3,[]),(0,[]),(4,[]),(5,[]),(3,[(3,0,1)]),(3,[(3,0,1),(2,2,3)]),(3,[(0,1,2)]),(3,[(1,0,1)]),(5,[(1,0,2)]),(3,[(3,1,2)]),(4,[(2,0,1)]),(0,[(1,0,1)]),(5,[(2,1,2)]),(0,[(2,0,1)]),(4,[(0,0,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,16,32,64,0x80,0x200,0x400]
def n54_QM : List Nat := [1,4,8,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 19 19 511 7 9 512 0x40201008040201 0x7fffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w81,w106,w123,w132],[w106,w140,w144,w151],[w32,w81,w134,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [9]) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 3 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w81,w106,w123,w133,w151],[w81,w90,w106,w123,w151],[w81,w106,w123,w135,w151],[w94,w106,w123,w140,w151],[w95,w106,w123,w140,w151],[w106,w123,w135,w140,w151],[w31,w95,w106,w123,w151],[w81,w106,w123,w134,w151],[w62,w81,w123,w148,w151],[w32,w62,w81,w123,w151],[w81,w106,w123,w130,w151],[w32,w81,w87,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 3) (nx := n54_x3) (hintWords 32 12 [0x1a8051e6218408,0x66a96a1]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_1 : List (List Nat) := [[w32,w81,w123,w130,w151],[w81,w106,w123,w144,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_1 : LevelN true n54_T 4 n54_d4_1 :=
  levelStep_fast (nl := 3) (nx := n54_x3) (hintWords 32 12 [0x20874]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := (n54_d4_0 ++ n54_d4_1)
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := (LevelN_append n54_l4_0 n54_l4_1)
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 14 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w58,w81,w106,w123,w151],[w81,w106,w123,w140,w151],[w106,w123,w140,w151],[w31,w106,w123,w151],[w62,w81,w106,w123,w151],[w81,w123,w148,w151],[w32,w81,w106,w123,w151],[w32,w81,w123,w151],[w81,w95,w106,w123,w151],[w38,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 14) (nx := n54_x4) (hintWords 64 10 [0x1c01804c00c0000,0x1050040c0000500,0x1450050002c0143,0xc6180300140000,0x1801c0540144000,0x5cb00058b18618b,0x18c30614514b30c,0x14514820500c018,0x188185141141146,0x41188041648186,0x1a003004000006,0x500d007006,0x18f1863c739c6c7,0x11b0823c4104106,0x82104182086106,0x1030c3140003104,0x1860c41037431c3,0x1034031031040c3,0xd00c4104443783,0x41044619118645f,0xc01400c641019c,0xc60e00c30d95c4,0x1474830c70c3107,0x1871c31040c5000,0x71c7186186187]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 10 = n54_d5.length := by decide +kernel
def n54_d6_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 10) (nx := n54_x5) (hintWords 32 12 [0x394d62d68599085,0x21cfb26b3821ae7,0xe1ce6]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6 : List (List Nat) := n54_d6_0
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := n54_l6_0
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)

def n55_T : Nat := 0x98b898b898b898b8
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n55_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n55_B n39_B n39_L (by decide +kernel)
def n55_Z : List SliceD := [(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n55_s0
  · exact n55_s1
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x8000]
def n55_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x41e4]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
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

def n58_T : Nat := 0xaafeee00aafeee
def n58_R : List Nat := [0,1,2,3,4]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n58_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n58_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n58_B n44_B n44_L (by decide +kernel)
def n58_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,19,21,23],[0,4,8,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def n58_QM : List Nat := [1,16,0x100,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 3 3 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d4_0 : List (List Nat) := [[w81,w114,w123,w151,w174],[w81,w123,w151,w174,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 2 = n58_d4.length := by decide +kernel
def n58_d5_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_0 : LevelN true n58_T 5 n58_d5_0 :=
  levelStep_fast (nl := 2) (nx := n58_x4) (hintWords 8 21 [0x44a110443]) n58_cfg n58_l4 n58_len4 rfl (by decide +kernel)
def n58_d5 : List (List Nat) := n58_d5_0
theorem n58_l5 : LevelN true n58_T 5 n58_d5 := n58_l5_0
def n58_x5 := toC16 n58_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len5 : 1 = n58_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 6 :=
  lowSearch n58_B n58_l5 (by decide +kernel)

def n59_T : Nat := 0x1e001e001e001e
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n59_B n13_B n13_L (by decide +kernel)
def n59_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,4,8,16]
def n59_QM : List Nat := [1,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11a200000]) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)

def n61_T : Nat := 0xaf4fef40af4fef4
def n61_R : List Nat := [0,1,2,3,4]
def n61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x22222222,4,[2,3,4],false) :=
  mkSlice (w := 1) n61_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n61_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xcccccccc,5,[4,3,2,0],true) :=
  mkSlice (w := 2) n61_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xf0f0f0f,5,[3,0,1,4],false) :=
  mkSlice (w := 0) n61_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n61_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s5 : SliceProp true n61_R n61_T (0xffff,4,[2,3,1,0],false) :=
  mkSlice (w := 0) n61_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s6 : SliceProp true n61_R n61_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n61_B n40_B n40_L (by decide +kernel)
def n61_Z : List SliceD := [(0x22222222,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[4,3,2,0],true),(0xf0f0f0f,5,[3,0,1,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[2,3,1,0],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
  · exact n61_s5
  · exact n61_s6
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(2,[]),(3,[]),(0,[]),(4,[]),(6,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[2,4,5,6,7,9,10,11,12,13,14,15,18,20,21,22,23,25,27],[0,1,3,8,16,17,19,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [4,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n61_QM : List Nat := [1,2,8,0x100,0x10000,0x20000,0x80000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 7 7 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d6_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6_0 : LevelN true n61_T 6 n61_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x32196c6db6c0080,0x16cb6d9008000010,0xed71]) n61_cfg (LevelN_nil true n61_T 5) rfl rfl (by decide +kernel)
def n61_d6 : List (List Nat) := n61_d6_0
theorem n61_l6 : LevelN true n61_T 6 n61_d6 := n61_l6_0
def n61_x6 := toC16 n61_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len6 : 1 = n61_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 7 :=
  lowSearch n61_B n61_l6 (by decide +kernel)

def n62_T : Nat := 0x1efe00001efe
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n62_B n17_B n17_L (by decide +kernel)
def n62_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n62_s0
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n62_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 9 9 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d5_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x876543210000000]) n62_cfg (LevelN_nil true n62_T 4) rfl rfl (by decide +kernel)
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

def n68_T : Nat := 0x1818181818181818
def n68_R : List Nat := [0,1,2]
def n68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
def n68_Z : List SliceD := []
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by simp [n68_Z]
def n68_C : List (Nat × List (Nat × Nat × Nat)) := []
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [8,16]
def n68_QM : List Nat := [1,2,4,32,64,0x80]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 0 0 63 2 6 64 65 0xfff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d2_0 : List (List Nat) := [[w68,w114,w123],[w81,w106,w129],[w81,w89,w106],[w81,w112,w123],[w49,w106,w123],[w75,w106,w123],[w53,w81,w123],[w31,w60,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l2_0 : LevelN true n68_T 2 n68_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n68_cfg (LevelN_nil true n68_T 1) rfl rfl (by decide +kernel)
def n68_d2 : List (List Nat) := n68_d2_0
theorem n68_l2 : LevelN true n68_T 2 n68_d2 := n68_l2_0
def n68_x2 := toC16 n68_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len2 : 8 = n68_d2.length := by decide +kernel
def n68_d3_0 : List (List Nat) := [[w68,w81,w106,w123],[w81,w106,w114,w123],[w48,w81,w106,w123],[w71,w81,w106,w123],[w81,w106,w123,w140],[w31,w81,w106,w123],[w50,w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l3_0 : LevelN true n68_T 3 n68_d3_0 :=
  levelStep_fast (nl := 8) (nx := n68_x2) (hintWords 16 16 [0xf76dc3a100]) n68_cfg n68_l2 n68_len2 rfl (by decide +kernel)
def n68_d3 : List (List Nat) := n68_d3_0
theorem n68_l3 : LevelN true n68_T 3 n68_d3 := n68_l3_0
def n68_x3 := toC16 n68_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len3 : 7 = n68_d3.length := by decide +kernel
def n68_d4_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 7) (nx := n68_x3) (hintWords 16 16 [0x6cbad5439210]) n68_cfg n68_l3 n68_len3 rfl (by decide +kernel)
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

def n70_T : Nat := 0x25c025c025c025c
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n70_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s1 : SliceProp true n70_R n70_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n70_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s2 : SliceProp true n70_R n70_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n70_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s3 : SliceProp true n70_R n70_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n70_B n10_B n10_L (by decide +kernel)
def n70_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,3,[1,2,0],false)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n70_s0
  · exact n70_s1
  · exact n70_s2
  · exact n70_s3
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(3,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)]),(2,[]),(1,[(2,0,2)]),(1,[(1,1,2),(0,0,3)]),(0,[(1,1,2)]),(1,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(1,0,2)]),(2,[(2,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(1,[(2,1,2)]),(0,[(2,1,2)])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [4,8,16,64,0x200]
def n70_QM : List Nat := [1,2,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 20 20 2047 5 11 2048 0x100200400801 0x7fffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d2_0 : List (List Nat) := [[w79,w142,w148],[w23,w79,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l2_0 : LevelN true n70_T 2 n70_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [16]) n70_cfg (LevelN_nil true n70_T 1) rfl rfl (by decide +kernel)
def n70_d2 : List (List Nat) := n70_d2_0
theorem n70_l2 : LevelN true n70_T 2 n70_d2 := n70_l2_0
def n70_x2 := toC16 n70_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len2 : 2 = n70_d2.length := by decide +kernel
def n70_d3_0 : List (List Nat) := [[w81,w148,w151,w153],[w15,w81,w148,w151],[w17,w31,w148,w151],[w31,w75,w148,w151],[w81,w136,w148,w151],[w79,w81,w148,w151],[w79,w148,w151,w165],[w79,w148,w151],[w63,w148,w151,w165],[w81,w142,w148,w165],[w23,w81,w148,w165],[w27,w123,w148,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 2) (nx := n70_x2) (hintWords 32 12 [0xad208ad20b8c108]) n70_cfg n70_l2 n70_len2 rfl (by decide +kernel)
def n70_d3_1 : List (List Nat) := [[w80,w123,w148,w151],[w23,w28,w81,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_1 : LevelN true n70_T 3 n70_d3_1 :=
  levelStep_fast (nl := 2) (nx := n70_x2) (hintWords 2 64 []) n70_cfg n70_l2 n70_len2 rfl (by decide +kernel)
def n70_d3 : List (List Nat) := (n70_d3_0 ++ n70_d3_1)
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := (LevelN_append n70_l3_0 n70_l3_1)
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 14 = n70_d3.length := by decide +kernel
def n70_d4_0 : List (List Nat) := [[w81,w106,w123,w151,w153],[w15,w81,w106,w123,w151],[w17,w31,w106,w123,w151],[w31,w81,w148,w151],[w31,w81,w106,w151,w165],[w81,w106,w123,w136,w151],[w76,w81,w123,w148,w151],[w81,w106,w123,w126,w151],[w17,w81,w123,w148,w151],[w75,w81,w123,w148,w151],[w26,w81,w123,w148,w151],[w81,w148,w151,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l4_0 : LevelN true n70_T 4 n70_d4_0 :=
  levelStep_fast (nl := 14) (nx := n70_x3) (hintWords 32 12 [0xbd680180d615514,0x33566c610915800,0xdeb3083dd7182d5,0x31463f7795]) n70_cfg n70_l3 n70_len3 rfl (by decide +kernel)
def n70_d4_1 : List (List Nat) := [[w81,w123,w142,w148,w151],[w81,w123,w148,w151,w170],[w23,w81,w123,w148,w151],[w28,w81,w123,w148,w151],[w79,w81,w106,w123,w151],[w79,w106,w123,w151,w165],[w79,w106,w123,w151],[w63,w106,w123,w151,w165],[w73,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l4_1 : LevelN true n70_T 4 n70_d4_1 :=
  levelStep_fast (nl := 14) (nx := n70_x3) (hintWords 64 10 [0xc548081d1437c0,0x2da05924984485e,0x27082086cb209]) n70_cfg n70_l3 n70_len3 rfl (by decide +kernel)
def n70_d4 : List (List Nat) := (n70_d4_0 ++ n70_d4_1)
theorem n70_l4 : LevelN true n70_T 4 n70_d4 := (LevelN_append n70_l4_0 n70_l4_1)
def n70_x4 := toC16 n70_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len4 : 21 = n70_d4.length := by decide +kernel
def n70_d5_0 : List (List Nat) := [[w31,w81,w106,w123,w151],[w76,w81,w106,w123,w151],[w17,w81,w106,w123,w151],[w81,w123,w148,w151],[w81,w106,w123,w151,w165],[w38,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l5_0 : LevelN true n70_T 5 n70_d5_0 :=
  levelStep_fast (nl := 21) (nx := n70_x4) (hintWords 64 10 [0x5020410c71c3046,0x187581041046095,0x8a0810866071d7,0x412c2086099083,0x30c0c208a682082,0x4c04104655b183,0x618c702041096,0x7006807807405c6,0x18619f1860c30c0,0x9642496068e2860,0x11f184067055066,0x821821840c40c4,0x920a8081086142,0x921824c2084083,0x2182]) n70_cfg n70_l4 n70_len4 rfl (by decide +kernel)
def n70_d5 : List (List Nat) := n70_d5_0
theorem n70_l5 : LevelN true n70_T 5 n70_d5 := n70_l5_0
def n70_x5 := toC16 n70_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len5 : 6 = n70_d5.length := by decide +kernel
def n70_d6_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l6_0 : LevelN true n70_T 6 n70_d6_0 :=
  levelStep_fast (nl := 6) (nx := n70_x5) (hintWords 32 12 [0xd8350d02608c23,0xc186318c631dc63,0x326]) n70_cfg n70_l5 n70_len5 rfl (by decide +kernel)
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

def n71_T : Nat := 0x3e3e3e3e3e3e3e3e
def n71_R : List Nat := [0,1,2]
def n71_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
def n71_Z : List SliceD := []
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by simp [n71_Z]
def n71_C : List (Nat × List (Nat × Nat × Nat)) := []
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [2,4,8,16,32]
def n71_QM : List Nat := [1,64,0x80]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 0 0 7 5 3 8 0x1249 0x7fff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d1_0 : List (List Nat) := [[w106,w129]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l1_0 : LevelN true n71_T 1 n71_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n71_cfg (LevelN_nil true n71_T 0) rfl rfl (by decide +kernel)
def n71_d1 : List (List Nat) := n71_d1_0
theorem n71_l1 : LevelN true n71_T 1 n71_d1 := n71_l1_0
def n71_x1 := toC16 n71_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len1 : 1 = n71_d1.length := by decide +kernel
def n71_d2_0 : List (List Nat) := [[w106,w114,w123],[w31,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l2_0 : LevelN true n71_T 2 n71_d2_0 :=
  levelStep_fast (nl := 1) (nx := n71_x1) (hintWords 2 64 [1]) n71_cfg n71_l1 n71_len1 rfl (by decide +kernel)
def n71_d2 : List (List Nat) := n71_d2_0
theorem n71_l2 : LevelN true n71_T 2 n71_d2 := n71_l2_0
def n71_x2 := toC16 n71_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len2 : 2 = n71_d2.length := by decide +kernel
def n71_d3_0 : List (List Nat) := [[w81,w106,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l3_0 : LevelN true n71_T 3 n71_d3_0 :=
  levelStep_fast (nl := 2) (nx := n71_x2) (hintWords 4 32 [0x6c]) n71_cfg n71_l2 n71_len2 rfl (by decide +kernel)
def n71_d3 : List (List Nat) := n71_d3_0
theorem n71_l3 : LevelN true n71_T 3 n71_d3 := n71_l3_0
def n71_x3 := toC16 n71_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len3 : 1 = n71_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 4 :=
  lowSearch n71_B n71_l3 (by decide +kernel)

def n72_T : Nat := 0xefa0efa0efa0efa
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n72_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s1 : SliceProp true n72_R n72_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n72_B n71_B n71_L (by decide +kernel)
def n72_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n72_s0
  · exact n72_s1
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n72_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_0 : LevelN true n72_T 4 n72_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n72_cfg (LevelN_nil true n72_T 3) rfl rfl (by decide +kernel)
def n72_d4 : List (List Nat) := n72_d4_0
theorem n72_l4 : LevelN true n72_T 4 n72_d4 := n72_l4_0
def n72_x4 := toC16 n72_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len4 : 1 = n72_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 5 :=
  lowSearch n72_B n72_l4 (by decide +kernel)

def n76_T : Nat := 0x7a007a007a007a0
def n76_R : List Nat := [0,1,2,3]
def n76_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n76_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n76_B n68_B n68_L (by decide +kernel)
def n76_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n76_s0
  · exact n76_s1
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [32,0x80,0x100,0x200,0x400]
def n76_QM : List Nat := [1,2,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 6 6 2047 5 11 2048 0x100200400801 0x7fffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d5_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_0 : LevelN true n76_T 5 n76_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1249240000000000,0x58d1249]) n76_cfg (LevelN_nil true n76_T 4) rfl rfl (by decide +kernel)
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

def n77_T : Nat := 0x25e025e025e025e
def n77_R : List Nat := [0,1,2,3]
def n77_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s0 : SliceProp true n77_R n77_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n77_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s1 : SliceProp true n77_R n77_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n77_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s2 : SliceProp true n77_R n77_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n77_B n71_B n71_L (by decide +kernel)
def n77_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n77_s0
  · exact n77_s1
  · exact n77_s2
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(2,[(1,0,2)])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [2,4,8,16,64,0x200]
def n77_QM : List Nat := [1,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d3_0 : List (List Nat) := [[w31,w81,w148,w151],[w23,w81,w123,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l3_0 : LevelN true n77_T 3 n77_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n77_cfg (LevelN_nil true n77_T 2) rfl rfl (by decide +kernel)
def n77_d3 : List (List Nat) := n77_d3_0
theorem n77_l3 : LevelN true n77_T 3 n77_d3 := n77_l3_0
def n77_x3 := toC16 n77_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len3 : 2 = n77_d3.length := by decide +kernel
def n77_d4_0 : List (List Nat) := [[w81,w106,w123,w140,w151],[w31,w81,w106,w123,w151],[w81,w123,w148,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4_0 : LevelN true n77_T 4 n77_d4_0 :=
  levelStep_fast (nl := 2) (nx := n77_x3) (hintWords 8 21 [0x5619104]) n77_cfg n77_l3 n77_len3 rfl (by decide +kernel)
def n77_d4 : List (List Nat) := n77_d4_0
theorem n77_l4 : LevelN true n77_T 4 n77_d4 := n77_l4_0
def n77_x4 := toC16 n77_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len4 : 3 = n77_d4.length := by decide +kernel
def n77_d5_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l5_0 : LevelN true n77_T 5 n77_d5_0 :=
  levelStep_fast (nl := 3) (nx := n77_x4) (hintWords 8 21 [0x2481388492160249,0x2082]) n77_cfg n77_l4 n77_len4 rfl (by decide +kernel)
def n77_d5 : List (List Nat) := n77_d5_0
theorem n77_l5 : LevelN true n77_T 5 n77_d5 := n77_l5_0
def n77_x5 := toC16 n77_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len5 : 1 = n77_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 6 :=
  lowSearch n77_B n77_l5 (by decide +kernel)

def n78_T : Nat := 0x3f6e2a003f6e2a
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n78_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s1 : SliceProp true n78_R n78_T (0xcccccccc,6,[3,0,4,2],false) :=
  mkSlice (w := 2) n78_B n77_B n77_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s2 : SliceProp true n78_R n78_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n78_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s3 : SliceProp true n78_R n78_T (0xf0f0f0f0,7,[3,0,4,1],false) :=
  mkSlice (w := 4) n78_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s4 : SliceProp true n78_R n78_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n78_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s5 : SliceProp true n78_R n78_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n78_B n16_B n16_L (by decide +kernel)
def n78_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xcccccccc,6,[3,0,4,2],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,7,[3,0,4,1],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[3,0,1,2],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n78_s0
  · exact n78_s1
  · exact n78_s2
  · exact n78_s3
  · exact n78_s4
  · exact n78_s5
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(5,[]),(3,[(1,1,2)]),(2,[]),(1,[]),(3,[]),(3,[(2,0,2)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[1,3,5,9,10,11,13,14,16,17,18,19,20,21],[0,2,4,6,7,8,12,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,8,32,0x200,0x400,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n78_QM : List Nat := [1,4,16,64,0x80,0x100,0x1000,0x8000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d7_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l7_0 : LevelN true n78_T 7 n78_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x5b100c2048000000,0x14a65898ad549b2d,15]) n78_cfg (LevelN_nil true n78_T 6) rfl rfl (by decide +kernel)
def n78_d7 : List (List Nat) := n78_d7_0
theorem n78_l7 : LevelN true n78_T 7 n78_d7 := n78_l7_0
def n78_x7 := toC16 n78_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len7 : 1 = n78_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 8 :=
  lowSearch n78_B n78_l7 (by decide +kernel)

def n95_T : Nat := 0x7ea07ea07ea07ea
def n95_R : List Nat := [0,1,2,3]
def n95_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_B : baseOK n95_T n95_R n95_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s0 : SliceProp true n95_R n95_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n95_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s1 : SliceProp true n95_R n95_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n95_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s2 : SliceProp true n95_R n95_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n95_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s3 : SliceProp true n95_R n95_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n95_B n15_B n15_L (by decide +kernel)
def n95_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n95_Z_ok : ∀ s ∈ n95_Z, SliceProp true n95_R n95_T s := by
  simp only [n95_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n95_s0
  · exact n95_s1
  · exact n95_s2
  · exact n95_s3
def n95_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(2,[(1,0,1)]),(3,[(2,0,2)]),(0,[(0,0,2)]),(3,[(0,0,2)]),(0,[(2,0,1)]),(3,[(0,1,2)]),(3,[(2,1,2)])]
def n95_t : Tabs := (n95_C.map (mkCut true n95_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_tp : TabsP true n95_R n95_T n95_t :=
  mkTabsP (cutsGood n95_Z_ok (by decide +kernel)) (by decide +kernel)
def n95_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x400]
def n95_QM : List Nat := [1,4,16,0x800,0x1000,0x2000,0x4000,0x8000]
def n95_C16 := toC16 n95_t.cuts
def n95_K16 := toC16 (n95_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_cfg : DagCfg true n95_R n95_T n95_E n95_t 11 11 255 8 8 256 0x101010101010101 0xffffffffffffffff n95_PM n95_QM n95_C16 n95_K16 := mkDagCfg n95_B n95_tp (by decide +kernel)
def n95_d3_0 : List (List Nat) := [[w39,w81,w106,w151],[w94,w123,w151,w161],[w106,w123,w135,w161],[w38,w81,w94,w151],[w22,w38,w81,w106],[w70,w123,w151,w161],[w106,w123,w141,w151],[w38,w81,w99,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l3_0 : LevelN true n95_T 3 n95_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n95_cfg (LevelN_nil true n95_T 2) rfl rfl (by decide +kernel)
def n95_d3 : List (List Nat) := n95_d3_0
theorem n95_l3 : LevelN true n95_T 3 n95_d3 := n95_l3_0
def n95_x3 := toC16 n95_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len3 : 8 = n95_d3.length := by decide +kernel
def n95_d4_0 : List (List Nat) := [[w81,w106,w123,w133,w151],[w81,w106,w123,w151,w156],[w81,w90,w106,w123,w151],[w58,w106,w123,w151,w161],[w106,w123,w140,w151,w161],[w81,w94,w123,w140,w151],[w81,w94,w123,w151],[w53,w81,w123,w140,w151],[w38,w81,w106,w140,w151],[w81,w106,w123,w135,w151],[w81,w106,w123,w151,w169],[w22,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l4_0 : LevelN true n95_T 4 n95_d4_0 :=
  levelStep_fast (nl := 8) (nx := n95_x3) (hintWords 16 16 [0x7006c0052dc11b20,0xf310d2fe30e]) n95_cfg n95_l3 n95_len3 rfl (by decide +kernel)
def n95_d4_1 : List (List Nat) := [[w29,w81,w106,w123,w151],[w62,w106,w123,w151,w161],[w40,w81,w106,w123,w151],[w62,w81,w109,w123,w151],[w62,w70,w81,w123,w151],[w70,w81,w123,w151],[w81,w106,w123,w134,w151],[w81,w87,w106,w123,w151],[w81,w106,w123,w151,w154],[w81,w106,w123,w130,w151],[w32,w38,w81,w106,w151],[w81,w106,w113,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l4_1 : LevelN true n95_T 4 n95_d4_1 :=
  levelStep_fast (nl := 8) (nx := n95_x3) (hintWords 32 12 [0x1c4288402004001,32]) n95_cfg n95_l3 n95_len3 rfl (by decide +kernel)
def n95_d4_2 : List (List Nat) := [[w81,w106,w123,w144,w151],[w81,w84,w106,w123,w151],[w81,w106,w123,w127,w151],[w63,w81,w106,w123,w151],[w81,w99,w123,w151,w165],[w81,w99,w123,w151],[w54,w81,w123,w151,w165],[w38,w81,w106,w151,w165],[w81,w88,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l4_2 : LevelN true n95_T 4 n95_d4_2 :=
  levelStep_fast (nl := 8) (nx := n95_x3) (hintWords 32 12 [0x120024992800]) n95_cfg n95_l3 n95_len3 rfl (by decide +kernel)
def n95_d4 : List (List Nat) := (n95_d4_0 ++ (n95_d4_1 ++ n95_d4_2))
theorem n95_l4 : LevelN true n95_T 4 n95_d4 := (LevelN_append n95_l4_0 (LevelN_append n95_l4_1 n95_l4_2))
def n95_x4 := toC16 n95_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len4 : 33 = n95_d4.length := by decide +kernel
def n95_d5_0 : List (List Nat) := [[w58,w81,w106,w123,w151],[w81,w106,w123,w140,w151],[w81,w106,w123,w151,w161],[w62,w81,w106,w123,w151],[w32,w81,w106,w123,w151],[w81,w95,w106,w123,w151],[w19,w81,w106,w123,w151],[w81,w106,w123,w151,w165],[w38,w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l5_0 : LevelN true n95_T 5 n95_d5_0 :=
  levelStep_fast (nl := 33) (nx := n95_x4) (hintWords 64 10 [0x3000802c0000040,0x10ce001000340,0x82083082104040,0x400514000840cf,0x5d65544c20c2052,0x6036030c30cf383,0xc3642542040040,0x7006c10416800d8,0xc36030c3097742,0x7c00800000c0780,0x1080000001800,0x1003880842,0x402400400808c0,0x9400000c0900000,0x1040040080,0x689c0983543040,0xa82a82082069040,0x10400d7ac3082,0xa828420930820aa,0x82]) n95_cfg n95_l4 n95_len4 rfl (by decide +kernel)
def n95_d5 : List (List Nat) := n95_d5_0
theorem n95_l5 : LevelN true n95_T 5 n95_d5 := n95_l5_0
def n95_x5 := toC16 n95_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len5 : 9 = n95_d5.length := by decide +kernel
def n95_d6_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l6_0 : LevelN true n95_T 6 n95_d6_0 :=
  levelStep_fast (nl := 9) (nx := n95_x5) (hintWords 32 12 [0x70da310d8258423,0x98a420c43013c22]) n95_cfg n95_l5 n95_len5 rfl (by decide +kernel)
def n95_d6 : List (List Nat) := n95_d6_0
theorem n95_l6 : LevelN true n95_T 6 n95_d6 := n95_l6_0
def n95_x6 := toC16 n95_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len6 : 1 = n95_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_L : LowN true n95_R n95_T 7 :=
  lowSearch n95_B n95_l6 (by decide +kernel)

def n101_T : Nat := 0x3fe03fe03fe03fe
def n101_R : List Nat := [0,1,2,3]
def n101_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_B : baseOK n101_T n101_R n101_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_s0 : SliceProp true n101_R n101_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n101_B n71_B n71_L (by decide +kernel)
def n101_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n101_Z_ok : ∀ s ∈ n101_Z, SliceProp true n101_R n101_T s := by
  simp only [n101_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n101_s0
def n101_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n101_t : Tabs := (n101_C.map (mkCut true n101_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_tp : TabsP true n101_R n101_T n101_t :=
  mkTabsP (cutsGood n101_Z_ok (by decide +kernel)) (by decide +kernel)
def n101_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n101_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n101_C16 := toC16 n101_t.cuts
def n101_K16 := toC16 (n101_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_cfg : DagCfg true n101_R n101_T n101_E n101_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n101_PM n101_QM n101_C16 n101_K16 := mkDagCfg n101_B n101_tp (by decide +kernel)
def n101_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l4_0 : LevelN true n101_T 4 n101_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n101_cfg (LevelN_nil true n101_T 3) rfl rfl (by decide +kernel)
def n101_d4 : List (List Nat) := n101_d4_0
theorem n101_l4 : LevelN true n101_T 4 n101_d4 := n101_l4_0
def n101_x4 := toC16 n101_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len4 : 1 = n101_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_L : LowN true n101_R n101_T 5 :=
  lowSearch n101_B n101_l4 (by decide +kernel)

def n102_T : Nat := 0x3efe3efe3efe3efe
def n102_R : List Nat := [0,1,2,3]
def n102_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_B : baseOK n102_T n102_R n102_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s0 : SliceProp true n102_R n102_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n102_B n15_B n15_L (by decide +kernel)
def n102_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n102_Z_ok : ∀ s ∈ n102_Z, SliceProp true n102_R n102_T s := by
  simp only [n102_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n102_s0
def n102_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n102_t : Tabs := (n102_C.map (mkCut true n102_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_tp : TabsP true n102_R n102_T n102_t :=
  mkTabsP (cutsGood n102_Z_ok (by decide +kernel)) (by decide +kernel)
def n102_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n102_QM : List Nat := [1,0x100,0x4000,0x8000]
def n102_C16 := toC16 n102_t.cuts
def n102_K16 := toC16 (n102_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_cfg : DagCfg true n102_R n102_T n102_E n102_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n102_PM n102_QM n102_C16 n102_K16 := mkDagCfg n102_B n102_tp (by decide +kernel)
def n102_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l4_0 : LevelN true n102_T 4 n102_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n102_cfg (LevelN_nil true n102_T 3) rfl rfl (by decide +kernel)
def n102_d4 : List (List Nat) := n102_d4_0
theorem n102_l4 : LevelN true n102_T 4 n102_d4 := n102_l4_0
def n102_x4 := toC16 n102_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len4 : 1 = n102_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_L : LowN true n102_R n102_T 5 :=
  lowSearch n102_B n102_l4 (by decide +kernel)

def n103_T : Nat := 0x3ffeee003ffeee
def n103_R : List Nat := [0,1,2,3,4]
def n103_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n103_B n95_B n95_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s1 : SliceProp true n103_R n103_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n103_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s2 : SliceProp true n103_R n103_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n103_B n101_B n101_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s3 : SliceProp true n103_R n103_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n103_B n102_B n102_L (by decide +kernel)
def n103_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0x33333333,5,[0,2,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,4,2],false)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n103_s0
  · exact n103_s1
  · exact n103_s2
  · exact n103_s3
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21],[0,4,8,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n103_QM : List Nat := [1,16,0x100,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 13 13 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d7_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_0 : LevelN true n103_T 7 n103_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3323323113033330,0x7060205241103333,0xc2b21a191812]) n103_cfg (LevelN_nil true n103_T 6) rfl rfl (by decide +kernel)
def n103_d7 : List (List Nat) := n103_d7_0
theorem n103_l7 : LevelN true n103_T 7 n103_d7 := n103_l7_0
def n103_x7 := toC16 n103_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len7 : 1 = n103_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 8 :=
  lowSearch n103_B n103_l7 (by decide +kernel)

def n110_T : Nat := 0xafc0afc0afc0afc
def n110_R : List Nat := [0,1,2,3]
def n110_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_B : baseOK n110_T n110_R n110_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_s0 : SliceProp true n110_R n110_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n110_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_s1 : SliceProp true n110_R n110_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n110_B n26_B n26_L (by decide +kernel)
def n110_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n110_Z_ok : ∀ s ∈ n110_Z, SliceProp true n110_R n110_T s := by
  simp only [n110_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n110_s0
  · exact n110_s1
def n110_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n110_t : Tabs := (n110_C.map (mkCut true n110_Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_tp : TabsP true n110_R n110_T n110_t :=
  mkTabsP (cutsGood n110_Z_ok (by decide +kernel)) (by decide +kernel)
def n110_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800]
def n110_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n110_C16 := toC16 n110_t.cuts
def n110_K16 := toC16 (n110_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_cfg : DagCfg true n110_R n110_T n110_E n110_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n110_PM n110_QM n110_C16 n110_K16 := mkDagCfg n110_B n110_tp (by decide +kernel)
def n110_d4_0 : List (List Nat) := [[w81,w106,w123,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_l4_0 : LevelN true n110_T 4 n110_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe050]) n110_cfg (LevelN_nil true n110_T 3) rfl rfl (by decide +kernel)
def n110_d4 : List (List Nat) := n110_d4_0
theorem n110_l4 : LevelN true n110_T 4 n110_d4 := n110_l4_0
def n110_x4 := toC16 n110_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_len4 : 1 = n110_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_L : LowN true n110_R n110_T 5 :=
  lowSearch n110_B n110_l4 (by decide +kernel)

def n112_T : Nat := 0x3fcc2a003fcc2a
def n112_R : List Nat := [0,1,2,3,4]
def n112_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_B : baseOK n112_T n112_R n112_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s0 : SliceProp true n112_R n112_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n112_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s1 : SliceProp true n112_R n112_T (0xaaaaaaaa,5,[4,2,3,1],true) :=
  mkSlice (w := 1) n112_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s2 : SliceProp true n112_R n112_T (0xf0f0f0f,5,[1,0,4,3],false) :=
  mkSlice (w := 0) n112_B n110_B n110_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s3 : SliceProp true n112_R n112_T (0xffff,5,[1,3,0,2],false) :=
  mkSlice (w := 0) n112_B n55_B n55_L (by decide +kernel)
def n112_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[4,2,3,1],true),(0xf0f0f0f,5,[1,0,4,3],false),(0xffff,5,[1,3,0,2],false)]
theorem n112_Z_ok : ∀ s ∈ n112_Z, SliceProp true n112_R n112_T s := by
  simp only [n112_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n112_s0
  · exact n112_s1
  · exact n112_s2
  · exact n112_s3
def n112_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)])]
def n112_t : Tabs := (n112_C.map (mkCut true n112_Z),[],[],[1,3,5,10,11,14,15,16,17,18,19,20,21],[0,2,4,6,7,8,9,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_tp : TabsP true n112_R n112_T n112_t :=
  mkTabsP (cutsGood n112_Z_ok (by decide +kernel)) (by decide +kernel)
def n112_PM : List Nat := [2,8,32,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n112_QM : List Nat := [1,4,16,64,0x80,0x100,0x200,0x1000,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n112_C16 := toC16 n112_t.cuts
def n112_K16 := toC16 (n112_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_cfg : DagCfg true n112_R n112_T n112_E n112_t 10 10 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n112_PM n112_QM n112_C16 n112_K16 := mkDagCfg n112_B n112_tp (by decide +kernel)
def n112_d6_0 : List (List Nat) := [[w81,w106,w123,w151,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l6_0 : LevelN true n112_T 6 n112_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1112111100001111,0x3387650400001311,0x3333000000090033]) n112_cfg (LevelN_nil true n112_T 5) rfl rfl (by decide +kernel)
def n112_d6 : List (List Nat) := n112_d6_0
theorem n112_l6 : LevelN true n112_T 6 n112_d6 := n112_l6_0
def n112_x6 := toC16 n112_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len6 : 1 = n112_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_L : LowN true n112_R n112_T 7 :=
  lowSearch n112_B n112_l6 (by decide +kernel)

def n118_T : Nat := 0x3060f0e33f2ff0a
def n118_R : List Nat := [0,1,2,3,4,5]
def n118_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,1,5),(3,0,8),(4,3,19),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_B : baseOK n118_T n118_R n118_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s0 : SliceProp true n118_R n118_T (0x5555555555555555,9,[3,1,4,2,5],false) :=
  mkSlice (w := 0) n118_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s1 : SliceProp true n118_R n118_T (0x3333333333333333,6,[3,0,4,2,5],false) :=
  mkSlice (w := 0) n118_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s2 : SliceProp true n118_R n118_T (0xf0f0f0f0f0f0f0f,6,[5,0,3,1,4],false) :=
  mkSlice (w := 0) n118_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s3 : SliceProp true n118_R n118_T (0x5050505050505050,5,[3,4,1,5],false) :=
  mkSlice (w := 4) n118_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s4 : SliceProp true n118_R n118_T (0xffff0000ffff,6,[3,0,1,5,2],false) :=
  mkSlice (w := 0) n118_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s5 : SliceProp true n118_R n118_T (0xffffffff,7,[2,0,3,4,1],false) :=
  mkSlice (w := 0) n118_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s6 : SliceProp true n118_R n118_T (0xffffffff00000000,6,[0,3,1,4,2],false) :=
  mkSlice (w := 32) n118_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s7 : SliceProp true n118_R n118_T (0x1111111111111111,4,[3,4,2,5],false) :=
  mkSlice (w := 0) n118_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s8 : SliceProp true n118_R n118_T (0x4444444444444444,7,[3,4,5,2],false) :=
  mkSlice (w := 2) n118_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s9 : SliceProp true n118_R n118_T (0x8888888888888888,6,[4,5,2,3],true) :=
  mkSlice (w := 3) n118_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s10 : SliceProp true n118_R n118_T (0xa5a5a5a5a5a5a5a5,9,[3,1,4,0,5],false) :=
  mkEqSlice (src := 0) (dst := 2) n118_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s11 : SliceProp true n118_R n118_T (0x505050505050505,5,[5,3,1,4],false) :=
  mkSlice (w := 0) n118_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s12 : SliceProp true n118_R n118_T (0xa0a0a0a0a0a0a0a0,5,[3,4,1,5],false) :=
  mkSlice (w := 5) n118_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s13 : SliceProp true n118_R n118_T (0x55005500550055,5,[1,4,2,5],false) :=
  mkSlice (w := 0) n118_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s14 : SliceProp true n118_R n118_T (0xaa00aa00aa00aa,5,[5,1,2,4],true) :=
  mkSlice (w := 1) n118_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s15 : SliceProp true n118_R n118_T (0x5555000055550000,7,[2,5,3,1],false) :=
  mkSlice (w := 16) n118_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s16 : SliceProp true n118_R n118_T (0xaaaaaaaa55555555,8,[3,4,1,2,0],false) :=
  mkEqSlice (src := 0) (dst := 5) n118_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s17 : SliceProp true n118_R n118_T (0x55555555,5,[2,3,4,1],false) :=
  mkSlice (w := 0) n118_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s18 : SliceProp true n118_R n118_T (0xaaaaaaaa,5,[1,4,3,2],true) :=
  mkSlice (w := 1) n118_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s19 : SliceProp true n118_R n118_T (0x5555555500000000,5,[1,3,4,2],false) :=
  mkSlice (w := 32) n118_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s20 : SliceProp true n118_R n118_T (0xc0c0c0c0c0c0c0c,4,[5,0,3,4],false) :=
  mkSlice (w := 2) n118_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s21 : SliceProp true n118_R n118_T (0x4040404040404040,4,[3,4,5],false) :=
  mkSlice (w := 6) n118_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s22 : SliceProp true n118_R n118_T (0x33003300330033,4,[0,4,2,5],false) :=
  mkSlice (w := 0) n118_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s23 : SliceProp true n118_R n118_T (0xcc00cc00cc00cc,7,[4,0,2,5],false) :=
  mkSlice (w := 2) n118_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s24 : SliceProp true n118_R n118_T (0x333300003333,4,[3,0,5,2],false) :=
  mkSlice (w := 0) n118_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s25 : SliceProp true n118_R n118_T (0xcccc0000cccc,4,[3,0,5,2],false) :=
  mkSlice (w := 2) n118_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s26 : SliceProp true n118_R n118_T (0x3333000033330000,4,[0,3,2,5],false) :=
  mkSlice (w := 16) n118_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s27 : SliceProp true n118_R n118_T (0xcccc0000cccc0000,5,[2,0,5,3],false) :=
  mkSlice (w := 18) n118_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s28 : SliceProp true n118_R n118_T (0x33333333,4,[3,4,0,2],false) :=
  mkSlice (w := 0) n118_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s29 : SliceProp true n118_R n118_T (0xcccccccc,6,[2,0,3,4],false) :=
  mkSlice (w := 2) n118_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s30 : SliceProp true n118_R n118_T (0xf00ff00ff00ff00f,8,[0,1,4,5,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n118_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s31 : SliceProp true n118_R n118_T (0xf000f000f000f,5,[5,0,1,4],false) :=
  mkSlice (w := 0) n118_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s32 : SliceProp true n118_R n118_T (0xf0f00f0ff0f00f0f,8,[0,3,1,5,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n118_B n103_B n103_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s33 : SliceProp true n118_R n118_T (0xf0f00000f0f0000,5,[5,0,3,1],false) :=
  mkSlice (w := 16) n118_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s34 : SliceProp true n118_R n118_T (0x50505050,4,[3,4,1],false) :=
  mkSlice (w := 4) n118_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s35 : SliceProp true n118_R n118_T (0xf0f0f0f00000000,5,[0,3,1,4],false) :=
  mkSlice (w := 32) n118_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s36 : SliceProp true n118_R n118_T (0xff000000ff0000,7,[0,1,2,5],false) :=
  mkSlice (w := 16) n118_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s37 : SliceProp true n118_R n118_T (0xff00ff0000ff00ff,7,[0,4,1,2,3],false) :=
  mkEqSlice (src := 3) (dst := 5) n118_B n112_B n112_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s38 : SliceProp true n118_R n118_T (0xff00ff,5,[4,2,0,1],false) :=
  mkSlice (w := 0) n118_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s39 : SliceProp true n118_R n118_T (0xff00ff00000000,5,[0,1,4,2],false) :=
  mkSlice (w := 32) n118_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s40 : SliceProp true n118_R n118_T (0xffff000000000000,5,[0,3,1,2],false) :=
  mkSlice (w := 48) n118_B n59_B n59_L (by decide +kernel)
def n118_Z : List SliceD := [(0x5555555555555555,9,[3,1,4,2,5],false),(0x3333333333333333,6,[3,0,4,2,5],false),(0xf0f0f0f0f0f0f0f,6,[5,0,3,1,4],false),(0x5050505050505050,5,[3,4,1,5],false),(0xffff0000ffff,6,[3,0,1,5,2],false),(0xffffffff,7,[2,0,3,4,1],false),(0xffffffff00000000,6,[0,3,1,4,2],false),(0x1111111111111111,4,[3,4,2,5],false),(0x4444444444444444,7,[3,4,5,2],false),(0x8888888888888888,6,[4,5,2,3],true),(0xa5a5a5a5a5a5a5a5,9,[3,1,4,0,5],false),(0x505050505050505,5,[5,3,1,4],false),(0xa0a0a0a0a0a0a0a0,5,[3,4,1,5],false),(0x55005500550055,5,[1,4,2,5],false),(0xaa00aa00aa00aa,5,[5,1,2,4],true),(0x5555000055550000,7,[2,5,3,1],false),(0xaaaaaaaa55555555,8,[3,4,1,2,0],false),(0x55555555,5,[2,3,4,1],false),(0xaaaaaaaa,5,[1,4,3,2],true),(0x5555555500000000,5,[1,3,4,2],false),(0xc0c0c0c0c0c0c0c,4,[5,0,3,4],false),(0x4040404040404040,4,[3,4,5],false),(0x33003300330033,4,[0,4,2,5],false),(0xcc00cc00cc00cc,7,[4,0,2,5],false),(0x333300003333,4,[3,0,5,2],false),(0xcccc0000cccc,4,[3,0,5,2],false),(0x3333000033330000,4,[0,3,2,5],false),(0xcccc0000cccc0000,5,[2,0,5,3],false),(0x33333333,4,[3,4,0,2],false),(0xcccccccc,6,[2,0,3,4],false),(0xf00ff00ff00ff00f,8,[0,1,4,5,2],false),(0xf000f000f000f,5,[5,0,1,4],false),(0xf0f00f0ff0f00f0f,8,[0,3,1,5,2],false),(0xf0f00000f0f0000,5,[5,0,3,1],false),(0x50505050,4,[3,4,1],false),(0xf0f0f0f00000000,5,[0,3,1,4],false),(0xff000000ff0000,7,[0,1,2,5],false),(0xff00ff0000ff00ff,7,[0,4,1,2,3],false),(0xff00ff,5,[4,2,0,1],false),(0xff00ff00000000,5,[0,1,4,2],false),(0xffff000000000000,5,[0,3,1,2],false)]
theorem n118_Z_ok : ∀ s ∈ n118_Z, SliceProp true n118_R n118_T s := by
  simp only [n118_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n118_s0
  · exact n118_s1
  · exact n118_s2
  · exact n118_s3
  · exact n118_s4
  · exact n118_s5
  · exact n118_s6
  · exact n118_s7
  · exact n118_s8
  · exact n118_s9
  · exact n118_s10
  · exact n118_s11
  · exact n118_s12
  · exact n118_s13
  · exact n118_s14
  · exact n118_s15
  · exact n118_s16
  · exact n118_s17
  · exact n118_s18
  · exact n118_s19
  · exact n118_s20
  · exact n118_s21
  · exact n118_s22
  · exact n118_s23
  · exact n118_s24
  · exact n118_s25
  · exact n118_s26
  · exact n118_s27
  · exact n118_s28
  · exact n118_s29
  · exact n118_s30
  · exact n118_s31
  · exact n118_s32
  · exact n118_s33
  · exact n118_s34
  · exact n118_s35
  · exact n118_s36
  · exact n118_s37
  · exact n118_s38
  · exact n118_s39
  · exact n118_s40
def n118_C : List (Nat × List (Nat × Nat × Nat)) := [(20,[]),(22,[]),(2,[]),(3,[]),(12,[]),(24,[]),(26,[]),(28,[]),(6,[]),(23,[(1,1,2)]),(23,[(2,1,2)]),(23,[]),(31,[]),(27,[]),(1,[]),(17,[]),(4,[]),(8,[]),(9,[]),(0,[]),(36,[]),(5,[]),(16,[]),(30,[]),(32,[]),(0,[(1,3,4)]),(0,[(2,3,4)]),(11,[]),(33,[]),(35,[]),(18,[]),(21,[]),(23,[(1,1,2),(0,0,2)]),(6,[(1,0,4)]),(23,[(0,0,2),(1,1,2)]),(27,[(1,0,1)]),(3,[(0,1,2)]),(18,[(0,0,1)]),(35,[(0,2,3)]),(34,[]),(1,[(1,1,3)]),(18,[(3,0,1)]),(17,[(0,2,3)]),(33,[(0,0,3)]),(31,[(0,2,3)]),(11,[(0,2,3)]),(36,[(2,0,2)]),(36,[(1,0,2)]),(4,[(1,1,4)]),(23,[(1,1,2),(2,0,3)]),(3,[(2,1,3)]),(23,[(2,0,3),(1,1,2)]),(19,[(0,0,2)]),(38,[(1,1,2)]),(29,[(1,0,1)]),(39,[(1,0,3)]),(40,[(1,0,3)]),(19,[]),(2,[(2,1,2)]),(33,[(2,1,2)]),(35,[(2,0,1)]),(3,[(0,0,2)]),(30,[(1,0,4)]),(3,[(2,2,3)]),(3,[(1,0,3)]),(36,[(1,0,2),(1,2,3)]),(2,[(2,0,2)]),(18,[(3,2,3)]),(36,[(1,2,3),(1,0,2)]),(36,[(3,2,3),(1,0,2)]),(14,[]),(40,[(1,0,1),(1,3,4)]),(21,[(1,0,2)]),(6,[(1,0,1),(1,4,5)]),(35,[(1,0,1)]),(2,[(1,1,2)]),(30,[(2,0,4)]),(23,[(1,1,2),(0,0,4)]),(23,[(1,1,2),(0,3,4)]),(36,[(1,0,2),(0,3,4)]),(9,[(1,1,3)]),(9,[(2,0,1)]),(2,[(1,0,2)]),(11,[(1,0,1)]),(11,[(2,0,1)]),(23,[(1,1,2),(3,3,4)]),(36,[(1,0,2),(3,3,4)]),(23,[(1,1,2),(0,0,3)]),(33,[(1,1,2)]),(12,[(2,0,3)]),(23,[(1,2,3)]),(40,[(1,0,1)]),(6,[(1,0,1)]),(30,[(2,0,4),(1,0,4)]),(13,[]),(2,[(1,1,2),(2,0,5)]),(23,[(2,1,2),(2,3,4)]),(18,[(3,2,3),(2,0,4)]),(17,[(2,0,1)]),(33,[(1,1,2),(2,0,4)]),(20,[(1,1,2)]),(23,[(3,2,3)]),(3,[(2,0,3)]),(23,[(0,1,3)]),(36,[(0,0,3)]),(23,[(0,1,2)]),(39,[]),(31,[(1,0,1)]),(23,[(2,1,2),(1,3,4)]),(31,[(2,0,1)]),(12,[(1,0,3)]),(38,[]),(40,[(1,0,1),(3,3,4)]),(6,[(1,0,1),(3,4,5)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,4,5)]),(39,[(2,0,3)]),(0,[(2,0,3),(2,4,5)]),(23,[(0,2,3)]),(12,[(2,2,3)]),(36,[(0,2,3),(2,1,4)]),(23,[(0,2,3),(2,1,4)]),(2,[(1,0,2),(1,1,2)]),(2,[(1,1,2),(1,0,2)]),(33,[(1,1,2),(1,0,2)]),(36,[(0,2,3)]),(4,[(1,0,1)]),(12,[(2,1,3)]),(36,[(1,2,3)]),(23,[(2,2,3)]),(23,[(2,2,3),(2,1,4)]),(16,[(1,0,4)]),(36,[(2,2,3)]),(33,[(1,0,2),(1,1,2)]),(36,[(3,2,3)]),(18,[(0,2,3)]),(23,[(2,1,3)]),(15,[]),(10,[]),(23,[(2,0,2)]),(40,[]),(29,[]),(36,[(2,1,2)]),(8,[(0,1,3)]),(23,[(0,0,2)]),(5,[(0,3,4)]),(12,[(0,1,2)]),(23,[(2,0,3),(2,2,4)]),(34,[(0,1,2)]),(23,[(2,0,3)]),(6,[(2,2,4)]),(39,[(2,1,3)]),(23,[(1,0,2)]),(5,[(2,3,4)]),(3,[(2,1,2)]),(6,[(1,2,4)]),(23,[(0,0,2),(1,3,4)]),(6,[(0,2,3)]),(36,[(0,1,3)]),(9,[(0,0,2)]),(30,[(0,1,2)]),(39,[(0,1,2)]),(6,[(2,2,3)]),(3,[(1,1,3)]),(7,[]),(8,[(3,2,3)]),(9,[(3,1,2)]),(1,[(2,3,4)]),(8,[(2,1,2)]),(11,[(0,0,2)]),(31,[(0,0,2)]),(33,[(3,0,3)]),(6,[(2,3,4)]),(11,[(3,0,2)]),(31,[(3,0,2)]),(0,[(1,0,3)]),(17,[(1,0,1)]),(6,[(1,1,4)]),(33,[(1,0,2)]),(40,[(1,1,3)]),(0,[(3,0,3),(2,1,5)]),(12,[(0,0,2)]),(38,[(3,1,3)]),(0,[(3,0,3)]),(23,[(0,0,2),(1,1,4)]),(23,[(2,0,3),(2,0,2)]),(25,[]),(39,[(2,2,3)]),(0,[(0,3,4)]),(0,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(1,0,5)]),(29,[(1,1,2)]),(23,[(0,2,3),(1,1,4)]),(29,[(3,2,3)]),(0,[(0,3,4),(2,2,5)]),(23,[(0,2,3),(2,0,4)]),(0,[(1,3,4),(3,0,5)]),(15,[(1,0,1)]),(15,[(2,0,1)]),(33,[(2,0,2)]),(0,[(3,3,4)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(37,[]),(23,[(0,0,3)])]
def n118_t : Tabs := (n118_C.map (mkCut true n118_Z),[],[[]],[1,3,8,9,10,11,12,13,14,15,17,20,21,22,23,24,25,28,29,33,34,35,40,41,42,43,49,50,56,57],[0,2,4,5,6,7,16,18,19,26,27,30,31,32,36,37,38,39,44,45,46,47,48,51,52,53,54,55,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_tp : TabsP true n118_R n118_T n118_t :=
  mkTabsP (cutsGood n118_Z_ok (by decide +kernel)) (by decide +kernel)
def n118_PM : List Nat := [2,8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x200000000,0x400000000,0x800000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x2000000000000,0x4000000000000,0x100000000000000,0x200000000000000]
def n118_QM : List Nat := [1,4,16,32,64,0x80,0x10000,0x40000,0x80000,0x4000000,0x8000000,0x40000000,0x80000000,0x100000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n118_C16 := toC16 n118_t.cuts
def n118_K16 := toC16 (n118_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_cfg : DagCfg true n118_R n118_T n118_E n118_t 205 205 17179869183 30 34 17179869184 0x4000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n118_PM n118_QM n118_C16 n118_K16 := mkDagCfg n118_B n118_tp (by decide +kernel)
def n118_d5_0 : List (List Nat) := [[w21,w97,w125,w161,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l5_0 : LevelN true n118_T 5 n118_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [0xc386fdfbf84fdf]) n118_cfg (LevelN_nil true n118_T 4) rfl rfl (by decide +kernel)
def n118_d5 : List (List Nat) := n118_d5_0
theorem n118_l5 : LevelN true n118_T 5 n118_d5 := n118_l5_0
def n118_x5 := toC16 n118_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_len5 : 1 = n118_d5.length := by decide +kernel
def n118_d6_0 : List (List Nat) := [[w14,w106,w123,w140,w167,w174,w181],[w21,w106,w125,w161,w174],[w106,w123,w161,w166,w174,w181],[w41,w106,w123,w174,w190],[w35,w81,w100,w123,w151,w181],[w81,w100,w123,w145,w151,w181],[w81,w96,w97,w123,w151,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l6_0 : LevelN true n118_T 6 n118_d6_0 :=
  levelStep_fast (nl := 1) (nx := n118_x5) (hintWords 256 8 [0x435fcd605f601f5f,0x5e045f03035f625f,0x62434362635f635f,0x1f63636004040404,0x624343620404045f,0x6659040404044343,0x6259644b43645966,0x4b4949495c665c59,0x6e6e7a1e1e1e1e64,0x71711e1e1e1e1e7a,0x7c7c797b6e6e7b0f,0x7b6e7b4a71714a79,0x71714a6e7b717b6e,0x500050000007c,0x5949c2626949300,0xb60000059c000005,0xb6]) n118_cfg n118_l5 n118_len5 rfl (by decide +kernel)
def n118_d6 : List (List Nat) := n118_d6_0
theorem n118_l6 : LevelN true n118_T 6 n118_d6 := n118_l6_0
def n118_x6 := toC16 n118_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_len6 : 7 = n118_d6.length := by decide +kernel
def n118_d7_0 : List (List Nat) := [[w106,w123,w131,w140,w151,w174,w181],[w32,w100,w123,w140,w151,w174,w181],[w100,w102,w123,w140,w151,w174,w181],[w100,w106,w118,w123,w140,w151,w181],[w9,w100,w106,w123,w140,w151,w181],[w55,w106,w123,w140,w151,w174,w181],[w22,w106,w123,w165,w174,w181],[w97,w123,w140,w151,w174,w181],[w36,w106,w123,w140,w151,w174,w181],[w34,w123,w140,w151,w174,w181],[w106,w123,w140,w164,w174,w181],[w43,w106,w123,w140,w151,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l7_0 : LevelN true n118_T 7 n118_d7_0 :=
  levelStep_fast (nl := 7) (nx := n118_x6) (hintWords 128 9 [0,0x3000c000000c000,0x42001801801000,0x240090123008818f,0x488c0241291224,0xc489002348012a4,0x9121d3a0000c,0x234c7049c48904a4,0x21428d49f4a84e25,0x234a944a44891225,0x254c9952a4a952a5,0x912952a54a252ab,0xc02300712a5,35,0x132c0090000,0x2d000130058b9680,0x4c3c01e46796ac,0x234cc56ad0001300,0xf468c7b26470e23,0x344a959b34a95326,0x3007400042cd9b4,0x306230d83066c003,0x28503d0a1003c78c,0x1b1e3d99e4e9c78f,0x1b740c183746cd9b,0x1b366cd83060c1ba,0x3a060dd1b366cd9b,0x273eedd9f060c183,0x3a06e8183069de3c,0x3060c1ba066dd03,0x3c769c183060c183,0x7a00d80000003b,0x1d007001c00f400c,0x400d820400e80,0x200080020008002,0x1b7a6de9b3631e9b,0xc183063d36f4dbd,0x3870e1c183060c,0x600d800000000,0xf008c003003000c,0x1800d800001080,0x3630d803a0001c,0x1801f803600000,0x1e00fc01c007000c,0x4001003608100,0x3f36080020008002,0x1b7e6df9b7e6cd9e,0x1e1e3060c18fcdbf,0x79e3c3c79e,0x18006008000d80,0x2007800f007001c,0x4001000400d82,0x1b3d00d820008002,0x1b806e01b806e01b,0x403c7878c1830640,0x380001c1e78f0f,0xc186d9323600102,0x79e3cc860c,0x18006006400d80,0x2006c102007800f,0x1e646c1000400100,0x1e1ec8db236c8d9b,0x79e]) n118_cfg n118_l6 n118_len6 rfl (by decide +kernel)
def n118_d7_1 : List (List Nat) := [[w22,w106,w123,w151,w174,w181,w189],[w25,w106,w123,w140,w151,w174,w181],[w106,w123,w140,w151,w173,w174,w181],[w22,w44,w106,w123,w151,w174,w181],[w106,w123,w169,w174,w181,w190],[w106,w123,w140,w151,w167,w174,w181],[w106,w123,w140,w167,w174,w181],[w30,w106,w123,w140,w151,w174,w181],[w106,w123,w139,w140,w151,w174,w190],[w103,w106,w123,w140,w151,w174,w181],[w106,w123,w161,w174,w181,w182],[w21,w40,w106,w161,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l7_1 : LevelN true n118_T 7 n118_d7_1 :=
  levelStep_fast (nl := 7) (nx := n118_x6) (hintWords 256 8 [0x1b03031b03030303,0x1b3a03031f03031f,0xc03030c0303033a,0x1f3a3a3b030341,0x303000303003700,0x3723233021210303,0x30303030f00020f,0xc03030303424342,0x38001f2121030303,0x30003031c1f00,0x303034403030303,0xf2121300c380c03,0x1b1b0321210f0002,0x303030303031b03,0x30c0303033c033c,0x33a3a3c033b030c,0x1b3a033a031b0303,0x1e40401e0c40400c,0x1e49491e48474709,0xc1e4a404a49494a,0xc49491e1e400c40,0x1e404b49494b0c40,0x491e1e401e1e401e,0x1b49491e1e401e49,0x49494a1e49491e40,0x464e48460c1e494a,0x401b1b1b00280035,0x401b03000300401b,0x31b401b1b1b1e1e,0x1b1b1e031b21031e,0x1e1e0f4f464f461b,0x212103302323350f,0x40401b1b40401b03,0x504850355048351b,0x1b1b400f1e1e0f48,0x401b401b401b401b,0x1b1e401b401b401b,0x401b401b401b401b,0xcd354f35401b1b1e,0xf1e1e0f401e1e0f,0x3030028000028,0xc304f0c1b030321,0x5130032121031b1b,0x1b1b1b1e32321b1b,0x535352521d350f0f,0x5353212103034040,0x1e1e401d530c0c53,0xf54032121034053,0x31b000303002121,0xf0c28310c1b03,0x30280021210f1e23,0x594b333339392121,0x585b5a59595a4b59,0x5c5c5c5c5c5c5b58,0x4a594b4a594b5c5c,0x5c5c4b4b594b594b,0xb5c4b4b5c5c4b4b,0x58595b5c5c4b4b5c,0x5c0f5c5c5c5c5c59,0x5c5c5c5b5c5c5c5c,0x4b4b4b5c5c5c5c5c,0x5d4b5d1f4b044604,0x4b5e044b03034b5d,0x3434b4a4b584b58,0x4034b4b4b040304,0x403040404030403,0xa04040404ce4304,0x4434a4a431f5858,0x4304040404040404,0x434a58]) n118_cfg n118_l6 n118_len6 rfl (by decide +kernel)
def n118_d7_2 : List (List Nat) := [[w21,w106,w120,w161,w174,w181],[w21,w44,w106,w161,w174,w181],[w21,w106,w123,w159,w161,w174,w181],[w106,w123,w151,w161,w174,w184],[w106,w123,w125,w151,w161,w174],[w40,w106,w123,w161,w174,w181,w190],[w40,w106,w123,w151,w174,w184],[w40,w106,w123,w125,w151,w174],[w40,w106,w123,w174,w181,w190],[w34,w123,w151,w161,w174,w181],[w106,w123,w161,w164,w174,w181],[w41,w106,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l7_2 : LevelN true n118_T 7 n118_d7_2 :=
  levelStep_fast (nl := 7) (nx := n118_x6) (hintWords 256 8 [0x64644b64644b6464,0x644b644b640b4b4b,0x644b644b4b644b4b,0x4b4b645c4b4b644b,0x43644b644b64644b,0x6264586458640464,0x4b4b64644a436443,0x4b4b64434b4b644b,0x443044b4b4b4b64,0x404430404620443,0x4b044a0462434362,0x3034b4a4a4b4a4a,0x4b584b584b4a044b,0x30403625c4b5c43,0x304040304040304,0x4044b4b4b040304,0x43621f5858650404,0x404040404046243,0x4a4a624343620404,0x4364cf434a64044a,0x5c0f044a0404434b,0x4b6264646764435c,0x404040404036403,0x4358430443046204,0x404430404040468,0x46b6a6a6b040303,0x6a1f5b5b6c040404,0x4040304046a5c5c,0x403030403030403,0x3035c5c04030403,0x5c6b6a6b6a6b0303,0x40404046a5c5c5c,0x5c6a04045c5c6a04,0x1e0f040303046a5c,0x4046d5e5e6d0f1e,0x3041f601f600404,0x404040304040304,0x30403030403ce5e,0x1e1e0f0304030403,0x4040404041e1e0f,0x31e1e0f1e1e0f1e,0x4045e6d5e6d0303,0x6e6e0a6e0b6e0404,0x6e6e2e6e5b6e6e6e,0x6e6e1e0f6e5c5c5c,0x6e5e6f4a6e5c5c5c,0x6e6e1e6e406e5e6e,0x6e706e5e4b4b6e6e,0x36e4a716e711e6e,0xc596e710371034a,0x303030303030303,0x3030303735e0303,0x327030303030303,0x1f6b5e5e6b030303,0x3274a4a271f1f1f,0x3035e0303030303,0x6b03030303030303,0x4a6b4a4a6b5e6b5e,0x30303274a4a2774,0x327030303030303,0x3030303755e0303,0x303030303030303,0x6d5e5e6d1e27271e,0x30303031f1f1f1f,0x35e030303030303,0x1e275e1e03030303,0x27271e27271e5e6d,0x274027405e6d5e6d,0x40274070401e1e40,0x4a7140271e714a71,0xa0c40400c274a71,0x4a1e71711e487070,0x1e400c400c4a7171,0x714b0c400c71710c,0x4a1e71711e404b71,0x77010c0c714a7171,0x7701010101014b01,0x1e01780158011e01,0x14b4b774b010f01,0x774b0c774b1e774b,0x1b1b774b774b774b,0x1e1e010c010c011b,0xf771e771e0f1e01,0x4b0f1e1e0f771e77,0xc1e6e6e1e4b6e6e,0xf765858760c0c0c,0x6e4b1e6e4b0f1e1e,0x4b6e4b4b6e4b4b0c,0x1e6e4b6e4b6e4b6e,0x1e4b1b031b1e6e1e,0xc6e1e6e0f6e1e6e,0x5c1e5c1e0f0c0c0c,0x1e1e1e0f1e1e0f6e,0x1e4b030403044b1e,0x1e4b031b1b1e1e1e,0xf1e0404041e1e1e,0xc0c0c4b04044b1e,0x1e1e0f795858790c,0xc4b4b0c044b4b0f,0x4b044b044b044b04,0xc1e0f0c0c0c0c04,0x1e0f1e0f1e1ed01e,0xf1e]) n118_cfg n118_l6 n118_len6 rfl (by decide +kernel)
def n118_d7_3 : List (List Nat) := [[w43,w106,w123,w151,w161,w181],[w106,w120,w123,w161,w174,w190],[w25,w106,w123,w161,w174,w181],[w106,w123,w151,w160,w174,w181],[w5,w106,w123,w161,w174,w190],[w106,w123,w155,w161,w174,w181],[w106,w122,w123,w161,w174,w181],[w106,w123,w159,w161,w174,w190],[w7,w106,w123,w161,w174,w190],[w32,w81,w100,w118,w123,w151,w181],[w9,w32,w81,w100,w123,w151,w181],[w35,w81,w106,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l7_3 : LevelN true n118_T 7 n118_d7_3 :=
  levelStep_fast (nl := 7) (nx := n118_x6) (hintWords 256 8 [0x4b7f7f4b587e587e,0x1e7f7f1e0c0c0c0c,0x4b7f7f4b0f1e1e7f,0x1e7f7f1e0c0c0c0c,0x4b7f4b4b0f1e1e0f,0xc7f4b1e7f4b7f4b,0xf1b1b1b7f4b7f4b,0x1e7f0f0f1e1e1e1e,0x7b7b1e1e1e1e7b7f,0x761e6e6e1e7b6e6e,0x7b4a5c5c4a767c7c,0x1e7a1e6e1e7a5c5c,0x1e7b1e1e7bd01e1e,0x7a1e6e7a4a1e1e1e,0x5c7b6e7b6e7b0c6e,0x6e1e6e1e6e5c7b5c,0x7c5c5c4a6e5c5c1e,0x3034b046a6a6a6a,0x404045c03034b04,0x5c5c5c436a6a6a6a,0x40404030304434b,0x5c431f5b5b5a0404,0x30304030304435c,0x5c43040403040304,0x40404040403045c,0x435c5c43045c5c04,0xc0c0c0c4b04044b,0x825858825e5e5e5e,0x4b044b4b1e5c5c1e,0x3044b03044b044b,0x44b5c4b044b044b,0x1b4b4b835e0c0c0c,0xc5c1e0c0c0c0c03,0x58585e0c1e5c5c5c,0x1e04045c6a5c1e5e,0x7b5c7b5c7b1e5c5c,0x5c7a5c5c5c7a1e5c,0x5c7b5c7b5c7b5e5c,0x7b6e6e7b5c5c7b5c,0x5b7c7c5b816e6e81,0x7a0c6e7a5c5c5c5c,0x5c7b6e7b6e7b0c6e,0x6e856e5b5c5c7b5c,0x5c5c5c5c5c5c5c5c,0x4a4a4a4a04030304,0x1f651f6504040404,0x4034b040f1e1e0f,0x30304030304034b,0x403040403040304,0x303030404040304,0x1e5c1e0f4a4a4a4a,0x404040404040f5c,0x64640f1e1e0f0404,0x6476646464646464,0x648764586458646e,0x4b4b644b4b64645c,0x644b64034b4b644b,0x644b4b645c4b644b,0x644b644b4b644b4b,0x584b4b645c4b644b,0x876e5c5c876e586e,0xf4a6e6e4a875c5c,0x671e6e6e1e0f1e1e,0xf6f5c5c6f675b5b,0x6e6e6e6e0c1e6e1e,0x5c5c4a6e4a6e4a6e,0x1e0f1e0f5c5c5c6e,0x1e6e1e6e1e461e1e,0x5c5b5c5c5b6e5c5c,0x5c5c5c5c5c5c5c5c,0x5c5c5c5c1e5c5c1e,0x6e4a5c5c5c5c5c5c,0x5b5b1e6e6e1e4a6e,0x6e6e5c5c5c5c5b5b,0x6e4a6e4a4a6e6e1e,0x6e1e6e1e5c5c5c5c,0x5c5c5c5c5c5c5c5c,0x50005005c5c,0x5050000000d,0x500052492000000,0x50026002c000000,0x50500d100,0x505052506050595,0x2626070505950d05,0x5050505059495,0x200000005,0x500010000000000,0x100000f050000,0x2793000000050001,0x5000000d10500,0]) n118_cfg n118_l6 n118_len6 rfl (by decide +kernel)
def n118_d7_4 : List (List Nat) := [[w81,w100,w123,w147,w151,w174,w181],[w81,w100,w102,w118,w123,w151,w181],[w5,w81,w100,w102,w123,w151,w174],[w81,w100,w106,w123,w151,w181,w188],[w81,w100,w106,w121,w123,w151,w181],[w81,w106,w123,w145,w151,w174,w181],[w81,w106,w120,w165,w174,w190],[w56,w81,w97,w123,w151,w174,w181],[w36,w106,w123,w138,w151,w174,w181],[w9,w81,w93,w106,w123,w151,w181],[w106,w123,w164,w168,w174,w181],[w16,w81,w106,w123,w164,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l7_4 : LevelN true n118_T 7 n118_d7_4 :=
  levelStep_fast (nl := 7) (nx := n118_x6) (hintWords 256 8 [0xd24249224242424,0x242401019b9b9a1f,0x6245a2407240724,0x7240d07240d0624,0x505059226265a5a,0x505050594902626,0x5d2050505050505,0x500000590052405,0x2b0000059d059006,0x707942b0d0d2b,0x894812b2b929200,0x2b94812424000008,0x263434812b000094,0x9da3a3a21c34a134,0x9d9d9da1a126260d,0xd9d0000,0x2d000000a19d,0xd001c2d2c0000,0xd000000000000,0x262c00000000,0x9d002c009d002c00,0x9c050304051d1d00,0xd205050001000127,0x1000300051d0505,0x1059c010000051d,0x20505010505,0x400c53526e406e40,0x400c400c4040520c,0x6eb1b1406e406e40,0x400c520c0c0c0c52,0xb11d48b2b2760c40,0xc0c520c0c0c1db1,0x400c1d0c0c0c0c52,0xb11d4052b10c400c,0x3d00b500b2b1,0x100b60000000000,0xd30500001c060000,0x7b6b600000100,0x7000000,0x5000500050000,0x5000500050005,0x5000500000005,0x1b0c000005000005,0x1c1c060500000505,0x7050532050527b9,0xc0c4b6e6e4b0532,0x58bf1e6e6e1e0c0c,0x4b4b0f1e1e0fc058,0x4b1e6e4b6e4b4b6e,0x6e4b6e4b6e4b0c6e,0xc0c0c1b1b1b6e4b,0x1e6e1e1e1e1e0f0c,0xf6e1e6e0f6e1e6e,0x7406e6e400f1e1e,0x1c00404000070000,0xc07b1b1070c0c0c,0xc1c0c1cc10c0c0c,12]) n118_cfg n118_l6 n118_len6 rfl (by decide +kernel)
def n118_d7_5 : List (List Nat) := [[w46,w81,w106,w123,w151,w174],[w33,w81,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l7_5 : LevelN true n118_T 7 n118_d7_5 :=
  levelStep_fast (nl := 7) (nx := n118_x6) (hintWords 256 8 [0x1d00001d03030303,0xc0c0c0c00020200,0x30000031c1c1c1c,0x303000202020200,0x303030303030304,0xc000c00000000,0x2000200001c001c,0xc0c0c0c02000200,0x10001,0x1000100010001,0x202020000010001,0x11b1b0c1b010002,0x796960705060605,0x500060001000200,0x501060107000200,0x605060507019601]) n118_cfg n118_l6 n118_len6 rfl (by decide +kernel)
def n118_d7 : List (List Nat) := ((n118_d7_0 ++ (n118_d7_1 ++ n118_d7_2)) ++ (n118_d7_3 ++ (n118_d7_4 ++ n118_d7_5)))
theorem n118_l7 : LevelN true n118_T 7 n118_d7 := (LevelN_append (LevelN_append n118_l7_0 (LevelN_append n118_l7_1 n118_l7_2)) (LevelN_append n118_l7_3 (LevelN_append n118_l7_4 n118_l7_5)))
def n118_x7 := toC16 n118_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_len7 : 62 = n118_d7.length := by decide +kernel
def n118_d8_0 : List (List Nat) := [[w92,w106,w123,w140,w151,w174,w181],[w32,w106,w123,w140,w151,w174,w181],[w100,w106,w123,w140,w151,w174,w181],[w102,w106,w123,w140,w151,w174,w181],[w3,w106,w123,w140,w151,w174,w181],[w106,w123,w140,w151,w165,w174,w181],[w21,w106,w123,w140,w151,w174,w181],[w106,w118,w123,w140,w151,w174,w181],[w42,w106,w123,w140,w151,w174,w181],[w106,w120,w123,w140,w151,w174,w181],[w106,w123,w140,w151,w174,w181,w189],[w5,w106,w123,w140,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_0 : LevelN true n118_T 8 n118_d8_0 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 256 8 [0x202020200030200,0x2000c0202000a1b,0x2001c0202000c02,0x2001d0202001c02,0x200021f001e02,0xc000c0003001b02,0x1d001d001c001c00,0x20002001b020200,0x200020002000200,0x31b031b1b0c031b,0xc0c031b031b031b,0x1c1c0c0c0c0c0c0c,0x303000202001c1c,0x300030303000303,0xc00030309000303,0xcd0003031c000303,0x1e0003031d000303,0x3021f0003000200,0xc0c0300030003,0x1c00ce1f0c001f,0x3001d1d1d00271f,0x300030003000303,0x303030003000300,0x303030303090303,0x90c1c0c03030303,0x1c1d1c27270c1d0c,0x1f0323021c1c1c23,0x1f03231b28022303,0x2809230c281b2303,0x1e281f1f230c2309,0x231c1e231d281d23,0x1f09231f23ce1f09,0x2309280923282312,0x281f231c231c1f23,0x120a1f09232823cf,0x2323d01c1f1c1f1c,0x1f091f1c1f1c1c2f,0x232312301f090909,0x23301f121f121f12,0x909090909302309,0x1e1e23d1302f2330,0x1e030f031e020f1d,0x1e030f031e1b0f02,0x1e1e0f091e1e0f1b,0x1e1e0f1c1e1e0f0c,0x1d27271d1e1e0fd2,0x35281f351e1e1e1e,0x1f1e091f281fcf28,0xf0f0f1e0f1e1e1e,0x271d271d351d271d,0x1e1e0f271e1e1e0f,0x1e1e1e1e1e091e1e,0x9350f1e1e1e1e0f,0x1e0f0f1e1e0f0935,0x1d02211e1e1e0f1e,0x1e1b21021d032103,0x1d0c211b1d032103,0x1d1d210c1d1d2109,0x1d1d21361d1c211c,0x1e1f1d1d1d1d1d1d,0x382837281f371f1e,0x1f1e1d211e1e1f38,0x1d1d1d1d3939391e,0x21211d1e1d1d1d1d,0x1e0909091e371e1d,0x2121121e1e381e12,0x211e093738371e1d,0x3021e21211e1e21,0xc0c030303030203,0x30303030c030c0c,0x1d271f1c1c1f0c03,0xc0202030303271d,0x203030303030202,0x302030c02030203,0xc03030303030303,0x9030303030303d3,0x30303030a030303,0x202030303030303,0x1d0c0c0c0c0c0c02,0x303030c030c0c0c,0x303031e0303030c,0x1c1d1c2703030c,0x200091f020002,0x202020200d40902,0x202000302020a1b,0x202001c0202001c,0x1e0202001d,0xc000c0003001b00,0x1d001d001c001c00,0x20202001b020200,0x20002000c0202,0x3031b1d02000202,0x31b03031b1b3e0c,0xc0c031b031b031b,0x1c1c0c0c0c0c0c0c,0xd5001f0002001c1c,0x1b000000000200,0xd01c000c000c0003,0x1d001d001c1c00,0x2e1b0202020200,0x20c0202000c0202,0x2001d0202000302,0x2001b02021e02,0x20202001c020202,0x1b0c031b02000200,0x31b031b031b031b,0xc0c0c0c0c0c031b,0x3031c1c1c1c0c0c,0x3031c0303031c03,0x303030303030303,0x303031c03030303,0x1c0303030202020c,0x20303021e030303,0xc1f1f0c03030303,0x271d1d271c1c1c1c,0x203020302030303,0x3021c0202030302,0x32f030303030302,0x303030303030303,0x1d0c1c0c1c0c0303,0x1c1d1c1c1c1c270c,0x360009021f000200,0x200d602,0xc000c0003001b,0x1e001e0f001c001c,0x1b0202020200001d,0xd70c020202001a,0x20200090c020202,0x1c020202002f1c02,0x1b0202030202d8,0x2000202000c02,0x20202001e020202,0x31b031b1b1e031b,0x3031b03031b031b,0x1e0c1e0f0c0c0c0c,0x3020f1e1e0f1e0f,0x1f0c030303030203,0x211e1f1c1c1f0c1f,0x32103211f031e21,0x203020303031f03,0x1e02020302030203,0x303030303030202,0x3030303d9030303,0x303032121030303,0xc03030321032103,0x31e21211e410c1c,0x1eda03032103210c,0x210321db031e2121,0x2000202021c0303,0x200270002002700,0x20200161b020202,0x202000c0202000c,0x302021c0202001c,0x3001b00000000,0x1c001c000c000c,0x202001d2100271e,0x200020002001b,0x1e02020202020002,0x31b031b1b0c031b,0x3032103211b031b,0x210c211e0c0c0c0c,0x1e21211e0c1e]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_1 : List (List Nat) := [[w44,w106,w123,w140,w151,w174,w181],[w106,w123,w151,w169,w174,w181],[w22,w106,w123,w140,w151,w174,w181],[w22,w106,w123,w151,w174,w181],[w106,w123,w137,w140,w151,w174,w181],[w106,w123,w139,w140,w151,w174,w181],[w6,w106,w123,w140,w151,w174,w181],[w106,w123,w140,w151,w174,w181,w190],[w24,w106,w123,w140,w151,w174,w181],[w106,w123,w140,w151,w171,w174,w181],[w9,w106,w123,w140,w151,w174,w181],[w21,w106,w123,w161,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_1 : LevelN true n118_T 8 n118_d8_1 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 256 8 [0x1d0303031d030303,0x303030303030303,0x31d030303030303,0x31c0303030c0303,0x3020202021d0303,0x1f0c030303030203,0x1e0f1f1c1c1f0c1f,0x303020303030f1e,0x203020302031d02,0x3031e0202030302,0x303030303dc0303,0x1c0c030303030303,0x1e0f0f1e1e0f450c,0x1f0c0c03030c0f1e,0x1f091f03031f0c09,0x90c1e091f1e1f09,0xc120a03033e0c03,0x46030c031e030c03,0x91e090c090c1209,0x120312121e090cdd,0x2f1e031e031e0312,0x1b1b461b1b1b1e2f,0x3030303021b461b,0x303031b1b1b021b,0x461b1b1b1c1b1b1b,0x1e1b1b1b1d1b1b1b,0x46031b1b1b03031b,0xc46460c1b1b4603,0x1e091f1e1f091f09,0x31b03031b1b1b03,0x1b031b031b031b03,0x3124603031b1b03,0x1b1b46031b1b0c03,0x1b1b46031b1b4603,0x461e460c460c4603,0x461b1e2f2f1e1e0c,0x1b0a1b091b1b461b,0x1b461b461b091246,0xc1b09091b461b46,0x9090909090c0909,0xc1bd30c1b090909,0x1bd91b2f1b2f1b4c,0xc090c090c090cdc,0x3031b2f2f2f2f09,0x1b121b1f1b1b1b1b,0x4d1f461b03031b1b,0x1e1f121c1c123046,0x1b0303021b1e121f,0x31b1b1b03030302,0x3031b03031b031b,0x1b1b1b1b031b031b,0x30c1b1b1b2f1b1b,0x1b1b1d1b1b1b0303,0x31b1b12031b1e1b,0x1b03031b1b1c0303,0x461c1c4646031b03,0x301c1e1e462f1e30,0x1b1b1b1b03031b1e,0x3031b1b1b121b1f,0x121f12464e1f461b,0x1b0f121e1e1e0f1f,0x30303021b030302,0x31b031b031b1b1b,0x3031b03031b031b,0xde1b1b1b1b1b1b1b,0x1b090c1b1b1b1bdf,0x3e01b1b1b1c1b1b,0x31b1b1e031b0303,0x1b1e0303031b031b,0xf4f464f4603031b,0x1e1e0f1e0f1ee11e,0x1b1b211e1b1b210f,0x1b0321030302211e,0x1e1b1b211b1b1b02,0x1e1b1b211e1b1b21,0x1b0303211e1b1b21,0x371b03031b1b0303,0x1e1f38381237551f,0x1b1b031e1d21211e,0x31b031b031b031b,0x31b03032103211b,0x31b031b031b1b1e,0x371e030303211b1b,0x1e211d211e563738,0x1d1d0c1e21211e1e,0x9090c091e1e090c,0x21211e093838090c,0x1d1d211d21091d1e,0xc1d0c0c3939391f,0xc1e1d0c1d0c1d0c,0x321020c1e0c2121,0x91e1e0c031d0221,0x381e2f1e1e0946dd,0x1d1e1d2121e11e1e,0xc031e1b2103211b,0xc211e0c1e090c38,0x21211e1e1e1e1e1e,0x1d1d211c212f1d1e,0x1f1e1e0f0c0c211c,0x31e020f091e1e0f,0x31e1b0f021e030f,0xf1d1e1e1b1e030f,0xf2f1e1e0f1c1e1e,0x1e1e0c27270c1e1e,0x9090c09090c1e1e,0xf0f0f1e1e0f0909,0xc270c0c0c0c0c0f,0x1e0f0c1e1e1e0f27,0x1e1e1e1e091e1e1e,0xc0f1e1e1e1e0f1e,0x1e1e1e1e0f090c09,0x271c0f1e1e0f1e0c,0x57351e1e1e1e1c27,0x361e1f1e1e0f3557,0x1e0f301c1c301e0f,0x1c271c0f0f0f0f1e,0xf021e031e020f35,0x1e1e0f1c1c1c1c03,0xf1e2f1e1e1e1e0f,0x1e030f1b1e031e1b,0xf0f1e1e0f1e1e1e,0x351e0f0c1e2f1e1e,0x1e0f1e1e0f301c1c,0x1e1c1e1e1e0f1d1e,0x1f1d1d211e0f1e1e,0x31d0221e21d1d21,0x31e1b21021c0321,0x2f1d0c211b1d0321,0x211e1e1e0c1d1d21,0x1e511c1d1d1c1c1c,0xd13037333337331e,0x1e21211e302f1c1c,0x1c1d1c1d1c393939,0x21211e1d1c1c1d1c,0x301e2f2f2f1e371e,0x371e21211e1e1c1e,0x1e1e21211e301c1c,0x3e4b1e1c1e1c211e,0x4b0b3e4b3e3e4b3e,0x11113e3e4b3e043e,0x4be34a4b584b584b,0x40b4b04044b4a3e,0x4a0b0b58580b0b04,0x44b3e043e4b0b4a,0xe54b044b044be44c,0x4580414e6044b04,0x584a5814044a04e7]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_2 : List (List Nat) := [[w106,w116,w123,w151,w161,w174,w181],[w40,w106,w123,w151,w161,w174,w181],[w40,w106,w123,w151,w174,w181],[w106,w120,w123,w151,w161,w174,w181],[w106,w123,w151,w161,w174,w181,w189],[w5,w106,w123,w151,w161,w174,w181],[w44,w106,w123,w151,w161,w174,w181],[w106,w123,w161,w174,w181,w190],[w106,w123,w151,w159,w161,w174,w181],[w7,w106,w123,w151,w161,w174,w181],[w92,w106,w111,w123,w151,w174,w181],[w32,w81,w92,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_2 : LevelN true n118_T 8 n118_d8_2 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 256 8 [0xc4b040404040c4b,0xc0c0c0c4b04044b,0x6958586904040404,0x4b04044b1e4a4a1e,0xc4b4b04040b0c4b,0x4b0a04040404043e,0x4b04040c4b04040c,0x4b04040c4b04041e,0x43e0c4b4b04044b,0x4b0404044b040404,0x1b044b044b044b04,0xc1e0c0c0c0c1b1b,0x40404041e0c0c4a,0x1e4a581e04040404,0xa0404030b040403,0x5e04040403040403,0x40b0c0404040311,0x403140404030404,0xe86a040404032e04,0x304e91e04040403,0x5e040c5e5e0c0403,0x1f0a5e0404040404,0x4041e0a1f1e1f0a,0x403e45e04040403,0x404041204030304,0x304030403040304,0x1e5e0c5e0c030303,0x45e041e5e0cea5e,0x45e0404045e0404,0x2e2e1e04045e0404,0x912031f031f031e,0xc0a03110a725e03,0xeb27032e032e030a,0xc0c03030cec2703,0x271f0a1f0a0c0a1f,0xc0a030a0c270a1f,0xc030c030c034c4c,0xc0a0c0a0c030c03,0x2e2e27270a0ced0a,0x1e0b1e0b1e1e4b27,0x4044b1e4bee1e76,0x4041e0c0c0c0c4b,0x1e1e0f765858761e,0x1e4b0c1e4b0f761e,0x1e1e1e4bef0c1e1e,0x12041e041e4b0b0c,0x1e4bf01e1e1e044b,0x1e1e1e4b14141e1e,0x44b4b040404f17d,0x44b04e50c4b4b0c,0x44b044b0c044b1e,0x1b04041e4b1e0404,0x1e0f0c0c0c0c1b1b,0x1e1e0f1e1ef21e0c,0x41e04040f041e04,0x303040f1e1e0f04,0x404040c6a6a0c04,0x5c5c1e1f5b5b5a04,0x4045c045c5a041e,0x40304040304040b,0x403040303040303,0x403045c1e040403,0x6a0c030303040403,0x1e5c5c5c5c1e6a0c,0x45c045c0b040c04,0x4040404f3046a04,0x45c0404045c5c04,0x1e5c5c1e0404045c,0x1404045c045c8004,0x4b0b0c0c4b040c5c,0x4b4b1e1e4b810c0c,0x3e0c4b4b0c0c0b0c,0x12040c040c4b0c0c,0xc4bf45e0c0c044b,0x45c840c0c4b140c,0xc0c0c4b04044b04,0x585881810404810c,0x4b1e6a5c5c811e81,0xc044b044b4b044b,0x4b044b044b0c044b,0x1b1b1e0404045c1e,0xc5c1e0c0c0c0c1b,0x4840c1e5c5cf55c,0x4045c045c1e0458,0xb0404031e5c5c1e,0x304040365040403,0x40403f66f040404,0x3040404030b0c04,0x314040403040404,0x3041e0404860404,0x4040c6f6f0c0403,0x1e0f1f651f650404,0x404040304040f1e,0x30403030403e66f,0x304040304030403,0xc0303031e040404,0x1e1e1e1e0f6f0c6f,0x40404040404040f,0xb0b4a0f1e1e0f04,0x5b5b0b0b1e1e0b4a,0x5c5c6f1e5c5c1e0b,0x4aedea1edd1e4a6f,0xf55c5cf21e144a5b,0x144a3e5c5cf74a1e,0xf95c5cf81e1e5b1e,0x1e1e835c5c116f1e,0x5c5b5c5c5b1e5c5c,0x5e6a670404670b0b,0x671e0b1e1e0f6a5e,0x67671e04041e1e0f,0x5e6a0f1e1e0f6767,0x4041e0f04e75e04,0x41e040404040c1e,0x40f046804685e04,0x111e5e1e1e0f041e,0xf0f1e0f0b1e0c1e,0x5e1e0f5e6a5e6a0f,0x1e1e1e0f1e1ef81e,0x1e1e0f141e1e0f1e,0x41e041e04040468,0xf04041e1e1e0404,0x5c1e1e6a5c0f1e1e,0x5c04040c5c1e1e6a,0x1e0b0c5c5c1e1e04,0x1e1e1e836a5c5c1e,0x6a5c1e1e6a5c1e1e,0x4044a04045c1e1e,0x4041e6a6a6a6a4a,0x5c5c1e885b5b881e,0x4044a4a044a4a1e,0x4a044a5e04041e04,0x1e391e045c5c1e04,0x5c6a5c1e6a6a6a6a,0x1e041e1e1e5c5cf9,0x1e0404045c1e1e04,0x20402001e5c5c1e,0x2000202000a1b02,0x2000c0102000c01,0x2001c0502001c05,0x11e0702001d07,0x200021f000001,0x100010001000102,0x202000001000100,0x1b1b0c1b01000202,0x1b1b070506060501,0x6000100020007,0x106010700020005,0x5060507010c0105,0x203000001000106,0x1000102030016,0x1000100010001,0x200000202020200,0x304030100020202,0x307050606050103,0x102000202000703,0x5000502000c0100,0x702001d07001c,0x5000600010002,0x105010601070002,0x605060507010c]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_3 : List (List Nat) := [[w81,w91,w106,w123,w151,w174,w181],[w57,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w174,w181,w186],[w1,w81,w106,w123,w151,w174,w181],[w32,w81,w106,w123,w131,w151,w174,w181],[w81,w106,w123,w131,w151,w174,w181],[w81,w106,w123,w151,w174,w181,w183],[w0,w81,w106,w123,w151,w174,w181],[w32,w81,w100,w123,w151,w174,w181],[w3,w32,w81,w123,w151,w174,w181],[w32,w81,w106,w118,w123,w151,w174,w181],[w9,w32,w81,w106,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_3 : LevelN true n118_T 8 n118_d8_3 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 256 8 [0x30212021b020200,0x100000102001102,0x1b01000202020200,0x5060605011b1b0c,0xe0200071b1b07,0x2000c0102000202,0x702001c02050c01,0x200000f07020008,0x100010001000200,0x10001000100,0x5000600010002,0x105010601070002,0x50605060507010c,0x503060405040603,0x51c050d050d0503,0x502060305030602,0x50c061f051c060c,0x80508060f050202,0x1b02051b0d050f06,0x1b8b1f1b021c1b1c,0x1d1b050606050c1f,0x21c051c0d051f1b,0x5051f050d050d05,0xc020d050d05051c,0x502060602050c02,0x50606051c021c02,0x51c06058b0c1d0c,0x1b02071b3907061d,0x1b6a391b02391b1d,0x807391b391b3939,0x808080803070708,0x21d071d1d070407,0x8c071c070c076a07,0x1f07070807071f07,0xc020f0708070807,0x2071c021c020c02,0x808020707020208,0x6a0c1c0c03070202,0x8080c0707080807,0x70808076a070808,0xd07080808088c07,0x1b02020200020207,0x16030202020012,0x102000202002702,0x502000c0102000c,0x802071c0502000d,0x202020001000001,0x11b1b0c1b010002,0x708080705060605,0x1000200020000,0x1000100010001,0x600010002000001,0x601070002000500,0x605070108010501,0x500050605,0x500050d00000000,0x305000003050000,0x600000000050005,0x3040006,0x1f00000000020000,0xe05000005,5,0x6000100010006,0xcd03000500000506,0x604060300008f03,0x9003900403040003,0x304030506060504,0x2000000000004,0x500050d000e000d,0x5000e05000e0500,0x3000200000500,0x3000300030002,0x3000305000306,0x6100090060c0003,0x8060f000303050c,0x50606050f060800,0x605060527909027,0x31d030007000007,0x439036a04030039,0x808080704030403,0x800080003070407,0x7000000000407,0x2707000700070007,0x800270000080700,0x30003000f000200,0x8080003000300,0x200080002000307,0x8076a6a6a6a0300,0x8000c076a070808,0x70808076a070800,0xd07080008008c07,0x103080801080807,0x8081f0801030808,0x108016a01080103,0x508010d0508010c,0x10303010808078c,0x301030303030303,0x506060501030304,0x301030107080807,0x501050101010101,0x103030107010701,0x808030705060605,0x801050106010708,0x2401060506050701,0xd0e0101240e0112,0xd0d2402010d0118,0x501010e010b0101,0xe010e050d010d0e,0x124920191070107,0x9201241124ce2424,0x5060605010b240b,0xd24020107249207,0x1010c01020d0d01,0x1d07011f1f050c01,0x5011c2401071d01,0x1c2407058e0606fa,0x10b05010b060107,0xfb058e060507010b,0x20115271d010106,0x2013f0177010f01,0xc01021d1d011d3f,0x1051d010c010101,0x13f011d1d078d05,0x10101011d273f3f,0x1d070f0105010501,0x3f1d3f3f0f270701,0x1273f0b77013f1d,0x796960705060605,0x5060605011d3f01,0x601071d96961d07,0x605070196010501,0x500050605,0x5000500000d0000,0x305000003050000,0x3000005000500,0x400000003000304,0x2000003,0x50000000002,0x5000000fa05,0x1d00050001000c00,0x105000005000700,0x5080005fc000508,0x105030504050301,0x300011d0005001d,0x505010595010005,0x5050f051e050605,0x5056a0595050d05,0x805058c05050527,0x50527951d1d0f05,0x5fb050597051c05,0x505050532059605,7]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_4 : List (List Nat) := [[w81,w106,w123,w146,w151,w174,w181],[w52,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w174,w181,w187],[w2,w81,w106,w123,w151,w174,w181],[w81,w100,w102,w123,w151,w174,w181],[w81,w100,w106,w118,w123,w151,w181],[w81,w100,w106,w123,w151,w174,w181,w189],[w5,w81,w100,w106,w123,w151,w174,w181],[w9,w81,w100,w106,w123,w151,w181],[w81,w106,w123,w147,w151,w174,w181],[w51,w81,w106,w123,w151,w174,w181],[w55,w81,w106,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_4 : LevelN true n118_T 8 n118_d8_4 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 512 7 [0xc06030180c0603,0xc06030180c0603,0x1006030180c0603,0xc06030180c0603,0xc1a030180c0603,0xc060d0180c0603,0x341a0d0100c0603,0x341a0d068341a0d,0xc06030180c1a0d,0x34060301a600603,0xc06030180c0603,0xc06030600c0603,0x601a030180c0698,0xc06020180c0603,0xc10030400c1e03,0x9c4e0d068341a03,0x9c1a0d068344e27,0x48360201008000d,0x2203010080400,0x400018080002,0x402000601a02,0x300402000300402,0x80400018080400,0x8000801008000d,0x36000006c1e02,0x6c3600010080402,0x6c361b0d86c360c,0x8001b0d86c361b,0x340002068000400,0x1a00068001a00,0x30040000034000d,0x402000080400,0x340400010001a02,0x30180c060341a0d,0xe47207068341a0d,0xe472390e8e47207,0xe472391c9a87239,0x1c1008038e47239,0x1c1008040200607,0x343a07068340e04,0x1c1a070681c1a07,0x200e07040340e0d,0x1c28080681c1007,0x74100f038200e08,0x341a0d068743a1d,0x200407038201007,0x341a03038081008,0x1c10080401c1a0d,0x201008040300e6a,0x2010080681cd407,0x201008040340e07,0x2002080401c1e07,0x201001090101008,0x41c08008580608,0x810080080c1002,0x41001350041001,0x201007460200a0c,0x747239008e47201,0xe4d439008e47239,0x1c0a06030140239,0x43a0d0081c1008,0x40201008041a1d,0x40e08008140205,0x14021d0e8041007,0x1c1008038140c06,0x41001028040c01,0x940206028180a07,0x4541215004022a,0x94222a67894540e,0x14020b1502c4a01,0x1c542a038140c06,0x200214070340201,0x41a01068041a01,0x5320e028040201,0x340e08008201a07,0x5280e00bf52801,0x140201070041601,0x1c1c05068041a0e,0x14020b4a0041a0d,0x2440e054f0180cfe,0x2c0c0103bfd188c,0x1c028c0082c0a01,0x140c9102a440c05,0x12000028145a0d,0x405a10168011e05,0x11e2d680b40000,0xb4589016a41202d,0x381c02a7c5a26,0x6050c0601a05,0xc0a0306834000d,0x141a05068141a00,0x401a00000340a0d,0x2400000068002000,0x15200002801f400,0xa007f0140090,0x2405800068340090,0x20026000b14000,0x5800160004c10,0x2405826160980026,0x7d24920200c0803,0x7d188c5207cb41f,0x30040301808381c,0x201e8c0f830b45a,0x201a0e460041e08,0x35180d040200208,0x70388c2d07c4824,0x341c8c00a31181f,0x704c2606a301a01,0x16918070381c3807,0x153a9d2d0051801,0x35180602818208c,0x7024120e070381c,0x70040100045481c,0x43802068001a0d,0x701a0d068700227,0x7102010381c1c01,0x180006080140001,0xc0803460700a0d,0x205021c0e2950204,0xc06000e0714c8c,0xc40a041800,0x204381c07820100f,0x2314e000e0700081,0x700e000023118ff,0x275028c408700e1c,0x140a34028d00a9d,0x3c0a0d028541a10,0x141a05068400a05,0x4044c05130400a10,0x275421002a554205,0x140a34068141a0d,0x14468a8028d12a0d,0x2552a34132a068d1,0x1d3a9d03a852a34,0x144e0d02a311805,0x141a05068141a27,0x3c1a07028340e0f,0x141afb02a541a05,0x2440a0d4a8152a0d,0x992a264881c0a07,0x2740e074ea740ea1,0xc06030180c0e9d,0xc06030180c0603,0xc06030180c0603,0xc06030180c0803,0xc06030180c0603,0x7c06030180c061f,0x1bc04030400c0603,0x7c3efd0f9bc3e1f,0x743a1d0e83c3e1f,0xc06030180c060f,0xc06030180c0603,0xc06030180c060f,0xc065a0180c060c,0xc1a030180c3003,0x2006150780c0603,0x168de03018080603,0x3c1e1d0e83cb46f,0x804020003c3a1d,0xc040201000241b,0x80003000080011,0x80002010004e00,0x1802010001802,0x700402000340402,0x80400040080400,0x8001b00000360f,0x30361b000080402,0x6c361b0d86c361b,0x4000d86c361b,0x1800060004e00,0x74000f00070001c,0x80002000080000,0x80002010000400,0x301e0c06030180f,0x141e1c0e03c1e0c,0xc0c04028100c03,0x141a05068141005,0xc0a03030080a0e,0x152a06060140406,0x141e0f028300c10,0x3c0c08028200c0f,0x3483c0f0283c3c05,0x3d2a1e07879500f,0x3c0a06030143c95,0x340a0d0283c1e0f,0x141c05068141a05,0x3c0a0d028141c05,0x9c0c0537a544e6f,0x3d188c0789c0a06,0x231180f028180c05,0x3c0c050303c0a0f]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_5 : List (List Nat) := [[w81,w102,w106,w118,w123,w151,w174,w181],[w5,w81,w102,w106,w123,w151,w174],[w3,w42,w81,w106,w123,w151,w174,w181],[w3,w5,w81,w106,w123,w151,w174],[w106,w123,w151,w165,w169,w174,w181],[w81,w106,w120,w151,w165,w174,w181],[w44,w81,w106,w151,w165,w174,w181],[w81,w106,w123,w165,w174,w181,w190],[w81,w106,w123,w151,w174,w181,w191],[w8,w81,w106,w123,w151,w174,w181],[w81,w97,w123,w151,w174,w181],[w81,w106,w123,w151,w174,w181,w182]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_5 : LevelN true n118_T 8 n118_d8_5 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 512 7 [0x143c050280c0805,0x743a05078141e1e,0x80001028144e90,0x141e0500c080a05,0x140005018000400,0x140a05028300a90,0x140a01028040000,0x143a0002815fc05,0x40a90008180a00,0x740e05040140a05,0x2a40000000140a05,0x9c4e2713aa40027,0xd000340000,0x15400550001e0f,0x2a4080f548ac002b,0x3c00002a4080f,0x79520013aa44ea9,0x2a43ca90f09d5281,0xc4e0004020101e,0x3d026f07800060f,0x4e0f1583d5427,0x14e00550000000,0x1020015801fea7,0xac002b002a800aa,0x200a0140aa856aa,0x141005008700a05,0x140605020140605,0x22c0a020280c0a05,0x140a05028141805,0x14020f028780a0d,0x151601030140205,0x201005028140a01,0x22c3a1d0a81c0a05,0x740a05028147e27,0x2b156ab028740a05,0x201608040200005,0x200808040200008,0x200027040201008,0x201000040200608,0x20100804020d408,0x200008040001008,0x20000d040000008,0x20001d040001000,0x2b41000040001000,0x2b43aad000e40000,0xe55a6a1cab40039,0x39568e55a39,0x1a800ae00074001d,0x2b80000558011800,0x2b95600558015c00,0xc0603019a95cab,0xc180306030180c,0xc060c0180c0603,0x9c3e1f0f87c0603,0xc18030189c4e27,0xc06030180c0603,0xc0603018280603,0xc06030180c1803,0x34c060c018f8060c,0x9c180c06030180c,0x28060301830180c,0xc18030180c1803,0x300603018780603,0xc06030180c0603,0x9c4e030180c0603,0x808030200c4e27,0x1006020600c181b,0x30060302030060c,0x1006040180c1803,0x80804018100803,0x30180206030180c,0x1d8180301830180c,0x743a6f5807c381c,0x8180c060096076,0x30180c05830180c,0xc180c010301802,0x301802010080603,0x40c3a0c062c0180c,0x30060c062c0180c,0x2018080180d6003,0xd601d0e2c00603,0xc06030180c0603,0xc06030180c0603,0xc06080180c060c,0xc06030185c0603,0xc0603018300603,0xc0603018100603,0xc06030180c0603,0x3006030180c0603,0xc060301830de6f,0x743ab00f87c3e1f,0x30de0c0187406b0,0x2c03a0c0e875606f,0xc06030180c0603,0x7560030400c0608,0x100dc4037101601d,0x10080400e9003a40,0x788027203744e1e,0x2c5624037100dc40,0x100186e58ac4806e,0x2c1840200301840,0x7562b10e92166b3,0x1a83a400eac5621d,0x74180c20030800c,0x303a40062c56303,0x74800258ac43a02,0x3c180c20030800c,0x30180f2003162b1,0x3c800258ac42e1d,0x2c5621d0eac5621d,0xc060306031621d,0xc06030180c0603,0xc0603018100603,0x2010080400c0603,0x201008040200608,0x1a818030180c0603,0x21188c46230186a,0x20101f040201008,0xc0603068201008,0xc10030180c0603,0x201008040201008,0x20d40c350301003,0x20106a040201008,0x20108c040201008,0x201008068201008,0x202404040201008,0x201016018201008,0x204e08040201a08,0x201017018201002,0x301008040081008,0x201008078200408,0x20108c04020100d,0xc0604018100608,0x300803018e4060c,0x100604018107203,0x300808040201008,0x30180c060300603,0x204e0846231188c,0xc1803060201008,0x20100801830060c,0x301808018201008,0x20100804020180c,0x2d0360804020100c,0x2d036d40d8081c1b,0x30161b0582c3602,0x6c3a1b4706c381b,0x2c18020702c04b4,0x391c1c0e038180e,0x30040c014103a1d,0x83a020e0083802,0x74180b06070181d,0x6c381d0e238160c,0x6c3a1b010e43639,0x38cd4391c86c0439,0x6c721b1c8e4721b,0xc1008040201039,0x80808040201008,0x30d46a060083a1d,0x20100846070388c,0x201008040381008,0x30041d060081a08,0x8041c01070041d,0x81008010081008,0x804080402c1002,0x1a8181c060200608,0x20d408040201008,0x1a8100804020100f,0x201008040211808,0x34100804020108c,0x80402]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_6 : List (List Nat) := [[w21,w81,w106,w120,w151,w174,w181],[w21,w44,w81,w106,w151,w174,w181],[w106,w118,w123,w138,w151,w174,w181],[w36,w81,w106,w118,w123,w151,w174,w181],[w36,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w174,w181,w188],[w4,w81,w106,w123,w151,w174,w181],[w81,w93,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w174,w181,w185],[w9,w42,w81,w106,w123,w151,w181],[w34,w81,w123,w151,w174,w181],[w81,w106,w123,w151,w164,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_6 : LevelN true n118_T 8 n118_d8_6 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 512 7 [0x402000080400,0x2000000400,0x800020002c0402,0x80002000300402,0x80400040080400,0x8001b000003602,0x6c361b000080402,0x6c361b0d86dca0c,0x6c361b0d86c361b,0x8000200000361b,0x3800060001800,0x743a0037988001c,0x80002010080000,0x80002010001802,0x30180c0e8080402,0x30c40c06030c40c,0x743a1d310703862,0x83a03010743602,0xc061d0e8083a1d,0x74041c010700403,0xc0603310200408,0x30061d018740603,0xc380306030061d,0xc080301008041d,0xdcc6f020100604,0x10060401810086f,0x1bcde0c0200c0803,0x74c41f0e070ca0c,0x188de0c0e030c41d,0x1883a1c31188181d,0x20a005c0000400,0xa00000000002,0x140005000140005,0xa000e0140010,0x80402010000005,0x1802010005c1b,0x802028300402,0x780402000740402,0x402000080400,0x3802010080002,0x80002000080a02,0x14361b0d830361b,0x6c361b0d814361b,0x30180c028301805,0xa1c028700a0c,0x340000000000005,0x140005000000000,0x140000018140000,0x500014001c,0x11e000dc14001b,0x800000d8300000,0x140000010000000,0x80140000,0x4000c000000005,0xe000e8000a00,0x100003008000005,0x80400018000801,0x600018000400,0x380290000300202,0x41a00018041800,0x20000f00860000d,0x1078001001,0x11e1b6a86c0001,0x1402900da412001,0x1c361d038140c06,0x40400000000400,0x38020c00004000c,0x740001080000200,0x4000c000003a01,0x3a00028000c00,0x740205008180207,0x6c0c05030140e01,0x6c3a1b010e43639,0xe4366a1c86c0439,0x2010390d8e43639,0x201008018201008,0x83a1d010101008,0x72008c061a8d40c,0x20100804231181c,0x201008040201c08,0x70040c01030040d,0x2004020e870041d,0x201002010200402,0x30380c018200402,0x30100804020106a,0x20d408040201008,0x230100804020108c,0x81e08040201008,0x6c0402010000402,0x580602010080012,0x400068000400,0x8040001008000e,0x80a0c01008000c,0x504008041c,0x402010080005,0x14361b0d830361b,0x20100804014361b,0x140005000000000,0x3805000400a00,0x400000140005,0x80a00010080002,0x301805010000400,0x200a08040201005,0xc0804018041005,0x40604008100203,0x4061c018700603,0x180a010f80d1604,0x40e030201c0a06,0x40603010040603,0x7c020c008081a03,0x140401060043801,0x3c021c02834020d,0x41e07040041007,0x4020d018040603,0x1402050e0040201,0xc02070081c021c,0x700c060e014021c,0x1802070e00c0e05,0x140e01458040a01,0x100606830143806,0xe4061c0180c0803,0x107203350100603,0x2010080200c0803,0x201003040101008,0xc061c020201008,0x70386a351a8d41c,0x20100813820381c,0x2010080409c1008,0x70061c018701a08,0x2010080400c3803,0x201008010200608,0x70381c0e00c1002,0x20d408040201008,0x1a8100804020100c,0x201008040203808,0x3c100204020101c,0x703a05028201008,0x1fc0a0f028080a15,0x140a05028146405,0x83a1c028746402,0x7038ac0e8143a05,0x144e05190146405,0x143a8c194180a05,0x71580f028700a1c,0xc8fe05078703805,0xc83a320e8c86405,0xc8fe2719050fe32,0x700a32029fd58ac,0x1558055d8157405,0x2b038320e0c8381d,0x6c3aac5607464ac,0x84e270106c3c1e,0x70380e060391a0c,0x6c040f0e8741e8d,0x3b83c1b012f436d6,0x78361e0d8797a1b,0x818020786c1e1b,0x74041c01070040c,0x3cf00c0e0301e02,0x3c3a1c0783c181d,0x3036020f06c3c1b,0x783c1b0d808181b,0x797c0c0d86dde0c,0x4818040f00c361e,0x6c081e08830061b,0x3c360f0d878361e,0x30180c010301802,0x30180c061d81876,0x1d81a0c070301a0c,0x3c3a1d079d8381c,0x300402060300402,0x8040306008040c,0x8180206008060c,0x3004020103c040c,0x1f4180c06070180c,0x3c180c0e8301e0f,0x34180d06030180f,0x30100c0783c200c,0x3c3a1c0780c1e08]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_7 : List (List Nat) := [[w81,w106,w123,w164,w174,w181],[w43,w81,w106,w123,w151,w174,w181],[w43,w81,w106,w123,w151,w181],[w81,w106,w120,w123,w151,w174,w189],[w81,w106,w120,w123,w151,w174,w190],[w81,w105,w106,w123,w151,w174,w181],[w5,w81,w106,w123,w151,w174,w189],[w25,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w173,w174,w181],[w5,w82,w106,w123,w151,w174,w181],[w81,w104,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w152,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_7 : LevelN true n118_T 8 n118_d8_7 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 512 7 [0x35c36020f06c3c1b,0x6e0e1e0d8097c1b,0x6c3c1b0f06c3cbe,0x84e270103c360f,0x70388d06234ec0c,0x30040f0e8741e76,0x838020e0081802,0x420181c0603c041d,0x74380f078303a0f,0x100a040f00c0a0f,0x141a0507014061b,0xc3802028700a0d,0x701805010080605,0x80a0c060400a1c,0x200a080e00c0a02,0x80a1b0f0141e0f,0x7836020e06c381b,0x7836050f1f4367d,0x3c361e0286c361e,0x1404050e0141e1b,0x700a10028300aba,0x143a05080143805,0x80a0c01030040f,0x8380501008381c,0x70380c0283c041c,0x303a0f08014180c,0x740a1c0e03c0a0f,0x40361e0f06c1e0f,0x8381c01070201c,0x74380f06040380c,0x6c041e0d878360f,0x3c43c1b0130836d8,0x3c360f0d879841b,0x30d860c0109c4e02,0x30040f0e8741e0c,0x3c1e020e8081802,0xc00000183c181d,0x2010080400,0xc0600010080402,0xc06030180c0604,0xc0608018200603,0x2000080000,0x1800060000000,0x3e0300070001c,0x402000000608,0x80002010000402,0xc0402010080002,0x80400018080109,0xc0402010000400,0xc100306030180c,0xc1008018300608,0x30a6520f14c3c53,0x14c1853291481853,0x3c8181e0f14ca40c,0x14c3c530f0781853,0x103c0802020a61e,0x148a40c060301852,0x30180c06148180c,0x20de1d3b2c96476,0x1481008290743a08,0x30180c29030180c,0x30185206030a40b,0x30180c29074180c,0x30a40c06030a503,0x1481003041481852,0x30180c0600c1808,0x2c810080e83c1e0f,0x40603020100601,0xc0601018100204,0x16808010187c061f,0x140c06028043e03,0x201001038201007,0x7406010180c0401,0x38021f008300202,0x41a05070041801,0x200e0f0087c0a0d,0xc06010781c0401,0x40201008740601,0x43e05008141c01,0xc0207040041007,0x1c0a0603014021d,0x1802070f820101f,0x140e01040040a01,0x402000180a06,0x402,0x400010000402,0x581002010080002,0x80400018000003,0xc0803018000402,0x2006030180c0603,0x3040201008,0x70000c000300000,0x20001f040003800,0x400010000008,0x301002010080002,0x20100804030180c,0xc1008040201808,0xc0604020100803,0x1a81a6a069a81c6a,0xc060301808186a,0x40d40804020040c,0x1a8d46a069a81a6a,0x3c180204020100f,0x36806030200c0803,0x1a808040180d8803,0x100604021a806f3,0x3008080400c0803,0x30d46a060300603,0x20106a0fa31185a,0xc060c0180c186a,0x1a8180c01830060c,0x1a8186a018301008,0x20100804030d40c,0x100a6a04020d46a,0x31406db0180c0a03,0x110003400100603,0x140603020100605,0x200605018100a04,0x143805018140808,0x340a0e029a80aba,0x142005068151805,0x2300a08028151805,0xc040501870061c,0xc0a03028083803,0x20101c018143803,0x30d48c460300a03,0x1a80a1c0e0142005,0x141008029a81008,0x3c380202820100f,0x83808028201005,0x9c0002000583602,0x80400138000400,0x80400060080400,0x8001c01008000c,0x3608010083802,0x80402010003600,0x6c361b0606c3600,0x2010080d86c361b,0x6c1008,0x70001c00030000c,0x10080009c1000,0x400010000400,0x80402010080002,0x20100c060301808,0x201008060201008,0xc00040000c0208,0x200000040801,0x9c02001386c4e1b,0x180c050089c3681,0x80007040200e05,0xc0003000080002,0x50200060040400,0x340027008300027,0x1e01080001a01,0x8000f000200208,0x1801010000000,0x4000e008300001,0x200208000050200,0x180001000300000,0x40e00040000a00,0x1c0208008140206,0x6c4e1b030140c05,0x8181b0606c0427,0x6c180c0d830181b,0xc3612060101803,0x6c381b02030220c,0x300439040203627,0x30180c06030040c,0x34182706034180c,0x20106a408703881,0x30040206008046a,0x300402018300402,0x30040c010300403,0x80402350300408,0x20100c06030180c,0x34180c060301008,0x201e0c138301a0c,0x20d40f060201008,0x3808]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_8 : List (List Nat) := [[w81,w106,w123,w151,w172,w174,w181],[w5,w44,w81,w106,w123,w151,w174],[w5,w81,w106,w123,w151,w174,w190],[w5,w24,w81,w106,w123,w151,w174],[w81,w106,w123,w151,w155,w174,w181],[w81,w106,w119,w123,w151,w174,w181],[w81,w106,w122,w123,w151,w174,w181],[w45,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w128,w151,w174,w181],[w81,w106,w115,w123,w151,w174,w181],[w81,w106,w123,w151,w174,w179,w181],[w12,w81,w106,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_8 : LevelN true n118_T 8 n118_d8_8 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 512 7 [0x7036020286d7405,0x6d08270d808381b,0x6c081c018141827,0x14361c028100a03,0x1438051c820101b,0x9c0a0c02ae80a02,0x141a050e0141a05,0x2300a08028140a05,0x700405060081802,0x80a03028080403,0x8100202808041c,0x30181c0e0300a1c,0x300a0c0e0144e05,0x140402029a81008,0x3c380802820100f,0x83808028201005,0x402004240602,0x402,0x400010000402,0xc0603018080002,0xc00000180c0603,0x30060301020041d,0xc06030180c0603,0x80400018000003,0xc0803018000402,0x6030180c0603,0x1800060000000,0x40000070001c,0x301802000080002,0x20a40804148180c,0x20a40829020a408,0x20a40804020a40c,0x1481052041481808,0x201008290201008,0x14ca439298e4a617,0xe47253290e4a60c,0x14c72391c94dea0c,0x201008040e4a639,0x30a40c061480808,0x23164b246030180c,0x1481008040210208,0x30a40c06148180c,0x1481008041481852,0x30180c060200608,0x201008040201808,0x1081854211a8180c,0x1081842061081854,0x30840c061081e0f,0x3ca80c21030840c,0x1a84e0f2a0101e04,0x3c060c211a8d40f,0x31c1e08040208403,0x1083c540f150d40f,0x78a842061501854,0x1503c540f030a80c,0x30184206030841e,0x10902c763a04180c,0x30840c21030840c,0xc080306030180c,0xc3a030e80c0604,0x1bc06f6378100803,0xc08040180c0804,0x100604018100803,0xc060c0200c0803,0x1bc3a0c379bc180c,0x1941a1d0e8741a1d,0x3c3a1d0787cca1f,0x3006030600c060c,0xc0602060200602,0xc180f01830060c,0x3006030180c180c,0x303a0f079bc186f,0x741a1d378741e0f,0x203a0f078743a0d,0x743a0f0103c100c,0xc0a05018100a0f,0xc08050180c0804,0x1006030e80c3a03,0xc0805022180686,0x740a04018100605,0x141a05070141a05,0x1bc0aba028700a03,0x140a86028142005,0xc06020283c0a1d,0x741805010701005,0xc0a0c0e8740a86,0x200a080e0080a03,0x14061c018701e0f,0xc1e03028700603,0x3c0a1c0e014061c,0x14380f0283c3a1d,0x36000006c1e0f,0xc04120106c0402,0x80400010002202,0x30361b0d8000402,0x6c361b0d86c36f7,0x36080406c361b,0x8000e000340002,0x30000c000000000,0x3a000e0003800,0x80002010000008,0x804000b8300402,0x1a02010000602,0x200402000700402,0x80400018080400,0x8000201008000c,0x80008010000400,0x20180c060301802,0xc3808040701808,0xc06030180c0603,0xc06030680c0603,0xc060304020101d,0xc06020180c061d,0xc3a030180c1a03,0x2010170400c1003,0xc0603018080603,0xc06030180c0603,0xc06030180c0803,0xc06080400c0603,0x30de6f0600c0603,0x20101d0fa31181f,0xc3a030180c061d,0x2006030180c0603,0x23018030400c1008,0x743a0804030de0c,0xc0603018741008,0xc06030180c0603,0xc06030180c0603,0xc0603018100603,0xc06030180c0603,0xc3e030180c0603,0x1a8180d0180c0603,0x3c3e1f0f87c186a,0xc06030183c3a1d,0xc06033500c0603,0xc060f0180c0603,0x2006020180c0603,0xc30030180cd403,0xc0603018340603,0x806030400c2e0f,0x3cd40c350300603,0x741e0f0e8303a1d,0x36000006c1e1d,0xc04120106c0402,0x80400010002202,0x6c181b0d8000402,0x6c361b0d86c361b,0x3400020006c361b,0x10004e00,0x3800060001800,0x1d0003c001c,0x1802010000402,0x3404020000c0402,0x804000e0080400,0x8000f010080008,0x40001008000c,0x3c0400010080002,0x30180f06030180c,0xc060f0e0701e0f,0xc06030180c0603,0xc06030200c0603,0xc06030180c0603,0xc06030180c0603,0x1bc06030180c0603,0x230381c461bc3e1f,0xc06030180c3e03,0xc060f0e8741e0d,0xc06034600c0603,0xc1e030180c0603,0x230381c4600c0603,0xc06030180c1803,0x230060f0e8741e80,0x3c04030400c0603,0x3c060f0e8743a1c,0x6030100c1003,0x800120d8080402,0x4000880c0402,0x8002700008000d,0x8000c010080002,0x602010001802,0x200402000700402,0x1b078080400,0x40201008001b,0x6c361b0d830361b,0x6c361b0d86c361b,0x30000c000000000,0x1e000e0003800,0x40001000001d,0x8001c010000402,0x30180c078080002,0x701e0f060301e0c,0x1e1c]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8_9 : List (List Nat) := [[w9,w81,w103,w106,w123,w151,w174,w181],[w81,w103,w106,w123,w151,w174,w181],[w81,w106,w123,w124,w151,w174,w181],[w81,w106,w121,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l8_9 : LevelN true n118_T 8 n118_d8_9 :=
  levelStep_fast (nl := 62) (nx := n118_x7) (hintWords 512 7 [0x340a051c8147205,0x200a05028200205,0x14d4010e8143a05,0x780a06028140a01,0x14726a1c8740a0f,0x1a80a1c028740a05,0x140a0f02814d405,0x200a08028151805,0x141005028400a05,0x40e05028140a1d,0x1002031c8114803,0x388a239008e41a01,0xe52a95008755039,0x1c0a06030140295,0x410080081c1008,0x83a030080d7402,0x41c014a8041801,0x34020d0283c020c,0x41007078042005,0x34020d0083c0e08,0x141c01008040201,0x41007008400a01,0x14021d4a8040e08,0x1c1008038140c06,0x41001028040c01,0xc0606028180a07,0xc06030180c0603,0xc06030180c0603,0xc06040180c0603,0x2006030180c0603,0xc06030180c0608,0x3406030180c061d,0x70381f3507c3e6a,0x20101d040203a1f,0xc3a030180c0608,0xc06030180c3a03,0x300603040201008,0xc06030e80c0603,0xc06020180c061d,0xc1008040200403,0x203a100e070d403,0x6c3808040743a08,0x6c04020006c0000,0x2202018082402,0x402010080002,0x6c361b0d830361b,0x6c10080d86c361b,0x1602068000400,0x200428040e,0x70000c000300000,0x3a000e0700101,0x80002010000008,0x1802010001802,0x80400018080402,0x200402000543802,0x300400018080400,0x80402000080400,0x2004000e0080400,0x30180c060080400,0x20101c06020100c,28]) n118_cfg n118_l7 n118_len7 rfl (by decide +kernel)
def n118_d8 : List (List Nat) := (((n118_d8_0 ++ n118_d8_1) ++ (n118_d8_2 ++ (n118_d8_3 ++ n118_d8_4))) ++ ((n118_d8_5 ++ n118_d8_6) ++ (n118_d8_7 ++ (n118_d8_8 ++ n118_d8_9))))
theorem n118_l8 : LevelN true n118_T 8 n118_d8 := (LevelN_append (LevelN_append (LevelN_append n118_l8_0 n118_l8_1) (LevelN_append n118_l8_2 (LevelN_append n118_l8_3 n118_l8_4))) (LevelN_append (LevelN_append n118_l8_5 n118_l8_6) (LevelN_append n118_l8_7 (LevelN_append n118_l8_8 n118_l8_9))))
def n118_x8 := toC16 n118_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_len8 : 112 = n118_d8.length := by decide +kernel
def n118_d9_0 : List (List Nat) := [[w106,w123,w140,w151,w174,w181],[w106,w123,w151,w161,w174,w181],[w81,w92,w106,w123,w151,w174,w181],[w32,w81,w106,w123,w151,w174,w181],[w81,w100,w106,w123,w151,w174,w181],[w81,w102,w106,w123,w151,w174,w181],[w3,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w165,w174,w181],[w21,w81,w106,w123,w151,w174,w181],[w81,w106,w118,w123,w151,w174,w181],[w42,w81,w106,w123,w151,w174,w181],[w81,w106,w120,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l9_0 : LevelN true n118_T 9 n118_d9_0 :=
  levelStep_fast (nl := 112) (nx := n118_x8) (hintWords 512 7 [0x48121204b3812cd,0x259e09048241209,0x4412d104b40122f,0x35012d3690242211,0x365b0d76b3545e2f,0x37412dc6db682409,0x49be126f0485e12,0x25c009178245e09,0x2c162f718bdc4e1,0x2c160b0582c160b,0x2c160b0582c160b,0x2c160b0582c160b,0x49b4127282dc80b,0x3a028140a051cee6,0x2c220b05badd4e9,0x2dd80b0582c160b,0x3b4241409050160b,0x5028140a049dc12,0x6d14ef0906c2202,0x7c3612010442211,0x4436cd0d8083e1b,0x30161b0582c3602,0x6c3a1b0906c381b,0x2c160205bc03e12,0x302e02058301602,0x6004140e3c4040b,0x9e61d0a809e41c,0x7c160b0f8543af4,0x301c1f0602c04f0,0x743a0e0f870380e,0x70040c01030041f,0x303a020e8083802,0x2c181d0602c181c,0xc22030e074388d,0x3c03e11018480612,0x2c2e030582c060b,0x60060b0582c060b,0xdecf50a00c288e,0x544ef801bdc4e15,0x33806030200c0803,0xc16040180c2203,0xc08030200c080b,0x2c06f00f8100604,0x383e0b0702c161f,0x7c1c1f7c838161f,0x9df40e0587c4e0b,0x23806fb0182c060b,0x2c16031380c4e03,0x9c4e0b0589c160b,0x481a110709df88e,0x2c1a0e09038220d,0x459e12088441c0d,0x2c160b0582c2411,0x491a1006834200b,0x3c41c0b0a0342411,0x39fc0d0c039fa0d,0x2c1a0b0702c1a0b,0x3fc1a150702c160d,0x2c1a0e0a836000e,0x38160d07035f20e,0x501a0b058341a0b,0x341c0d80838160d,0x408200b0582c160b,0x412068d080501a0d,0x2c200d05834208d,0x501a100582c160b,0x481e15078360a10,0x3c3c0f0b03c220f,0x78220f680781e1e,0x3c3c0b0782c3c0f,0x3c1e0f078781e1e,0x4184e150782c2a0e,0x1bc2a0f8389c2a0f,0x541e0b378541e0b,0x3e10150a83c2815,0x1bc1627138382a15,0x381701071bc1c0b,0x541c1505854160b,0x424de0b139bc2a0f,0x9c4e150789d3c27,0x3c166f059bc1f0a,0x3c2a150783cde6f,0xe42408090e42c08,0x75e8080a8541c8d,0x2c108d0ebe0108d,0x20166a05820166a,0x2351814040511900,0x38720b1c82c1608,0xe43a111cb442439,0x230726a058e4160b,0x747208040e42439,0x2cd41d7d038160b,0x38168c46038d40e,0x742a0b0a82c1015,0x42c3a8c0e9a83a0b,0x1a83b0c040211a1d,0x1a810083502cd48c,0xc080346020108c,0xd5e036900c0604,0xc080b0182c0803,0x4406da868480611,0xc08030900c22af,0xc1804018100604,0x30180b0f8301803,0x2c180b0182c060b,0x2c3e270f82c3e0b,0xc2e0c0582c1827,0x30060c0b85c0617,0x43c060c01c381803,0x2c180b0605c2e0c,0x304e0b06440160c,0x600614060500614,0xe240c8880c2a0c,0x5c04270a0504e15,0x6c2e02450482e1b,0x5c2e17010442217,0x2c2e170b808160b,0x2c2e0c0585c0513,0x702e020a0702e02,0x5c05140e85c0414,0x8161b0586c2a1d,0x2c36025b86da61b,0x2c180b0db9016b7,0x6c3a1b0a06c381b,0x2c18020582c04b7,0x2c161c0e02c180b,0x5c18170102c3a1d,0x70041c0105c2e0c,0x322c1d010762a02,0x2c181d0602c181c,0x6d201b0e0743814,0x22a2e120d844048f,0x8240208a24221b,0x5036024486da81b,0x6c381b060503614,0x3c404890d8743610,0x816028cc601690,0x31209006009f690,0x42420140e0720410,0x83018012403a1d,0x2c181701050180b,0x4683a1501060301c,0x818020a8763602,0x7030020a050380c,0x70181d010740418,0x40280c0e830200c,0x480618018703a1c,0x7030030880c3003,0x60071c0e060060b,0x6006140e05c0614,0x6006140c070161c,0xc2a1c0c00e3a1c,0xdaa03018100604,0x5006140200c0689,0x100604018100604,0x22c3803018700803,0x7c381c0807d161f,0x70061c13c2c3e27,0x603818018603803,0x7020030e00c3818,0x9c4e8b0a09c201c,0x78361c8f040281c,0x54241b0a8083c1b,0x5804110a844368a,0x6c04bc0db583602,0x78361e5e06dd01e,0x3c36bc0786c3c1b,0x2c2a0b0a8540415,0x82a028f8551a15,0x30ec76060084e27,0x742a0f3b070388d,0x834150103d1a1d,0x5c0521900541815,0x702a020582c2a0c,0x543818010502815,0x3004150a83e4722,0x8380206454050e,0x3c2a020ac903a1c,0x741e7d060701815,0x74380f0a83c1925,15]) n118_cfg n118_l8 n118_len8 rfl (by decide +kernel)
def n118_d9_1 : List (List Nat) := [[w81,w106,w123,w151,w174,w181,w189],[w5,w81,w106,w123,w151,w174,w181],[w44,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w174,w181,w190],[w24,w81,w106,w123,w151,w174,w181],[w81,w106,w123,w151,w171,w174,w181],[w9,w81,w106,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l9_1 : LevelN true n118_T 9 n118_d9_1 :=
  levelStep_fast (nl := 112) (nx := n118_x8) (hintWords 512 7 [0x35c06030200c0803,0xdd2040180c3203,0xc08030200c0819,0x481011018101008,0xc061d0900c2c08,0x232066a2d07cd41d,0x7c4e080409c3e8c,0x2c3ef80402c1126,0x74061d01874061d,0xe4e080ac903a03,0x1a9186a0a8540615,0x2cd46a04020d480,0x232506a0b8222208,0x501129462301008,0x49c34080a2303008,0x914129506c2c02,0x3d00411088683612,0xa5627058081627,0xa580c058082a15,0x50391b0102c1817,0x664e08968703002,0x36036025286d021b,0x6dd41a0d808341b,0x6d8c1b0e06c181a,0x9c041a1c8203408,0x4101881408300427,0x20110a13a04381c,0x81802060084f0c,0x49c101501070041c,0x210181c060565c1d,0x232606a044bc100c,0x480615018701008,0x742a030880c2c03,0x54068d0e854060b,0x5407310e85c0619,0xc281d0c00c161d,0xc2a1507cc83a15,0xdb203018100604,0x32006eb0200c06c8,0x100604018100604,0x1bc3a03018740803,0x7d0c1f469bcca1f,0x43c061d078743a0f,0xc3a030e80e2c1d,0x565c1d0a80c2a0f,0x743a0f431bd0c6f,0x2c720f0e8741e0f,0x32472e0648e41639,0xe5d80b6482c721d,0x50728c1c82cd40b,0x2022391c8201039,0x2c3a121c8581012,0x2cd40b059a83a0b,0x1bc10083782d188c,0x1bc160805820166f,0x2cd41d8802c3a0b,0x224a1d0a075181d,0x44411330e8765e08,0x1a9186a9a0742e08,0x1a816080a82cd40b,0x20108c0a854d415,0x50101404051188c,0x541e0b05820288c,0x3c220f0b03c240f,0x2cd4150782cd415,0x1a82a0f9a9a82e0f,0x1a82a0f05854d536,0x541e14350541e14,0x781e1e078781e15,0x2c3c0f0f3281ee1,0x781e1e07878160f,0x9c4e0b0783c1e0f,0x2c166a0582cd40b,0x1a81e6a3503c160b,0x9c28270a1a81627,0x1a81f30351a82a0f,0x54d4150782cd40b,0x3cd46a07855966a,0x3883c0f0f03c3c0f,0x3c281e07879120f,0x3c240f0a83c3c14,0x781e1e078581e11,0x9c4e8d0783c1e0f,0x541e6f66330decc,0x402a0f46a30168c,0x3d188c07841188c,0x2302a0f378504e6f,0x230201807ce11937,0x3c1e8c4603c4e8c,0x541e0b460511815,0x231180f08231186f,0x542a0f0a055180f,0x541e1546054288c,0xe42408090e42c08,0x2c100b4ac001011,0x22761d8d8227539,0x50d40b044f03a18,0x542a8c059a82808,0x2a072951c8502808,0xe43a891cb8d1239,0x230726a0a0e42814,0x747208040e42039,0x1a92a9535075f895,0x542014462320a10,0x1a83a140e8541008,0x763c100e851181d,0x40d48c350741008,0x202a8c35020106a,0xa8511814]) n118_cfg n118_l8 n118_len8 rfl (by decide +kernel)
def n118_d9 : List (List Nat) := (n118_d9_0 ++ n118_d9_1)
theorem n118_l9 : LevelN true n118_T 9 n118_d9 := (LevelN_append n118_l9_0 n118_l9_1)
def n118_x9 := toC16 n118_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_len9 : 19 = n118_d9.length := by decide +kernel
def n118_d10_0 : List (List Nat) := [[w81,w106,w123,w151,w174,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l10_0 : LevelN true n118_T 10 n118_d10_0 :=
  levelStep_fast (nl := 19) (nx := n118_x9) (hintWords 256 8 [0x11cd1311110b0b11,0xb1311ce130b1313,0x1311131189141411,0xb0b0b0b0bd00bcf,0xbd30bd20b140bd1,0xd71414d60bd5d40b,0x140b140bdbdad9d8,0x14df14dedd0bdc0b]) n118_cfg n118_l9 n118_len9 rfl (by decide +kernel)
def n118_d10 : List (List Nat) := n118_d10_0
theorem n118_l10 : LevelN true n118_T 10 n118_d10 := n118_l10_0
def n118_x10 := toC16 n118_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_len10 : 1 = n118_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_L : LowN true n118_R n118_T 11 :=
  lowSearch n118_B n118_l10 (by decide +kernel)


def raw : Nat := 18228865888059982069
def wit : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [15, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n118_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 13)
    (by decide +kernel) (by decide +kernel) n118_B n118_L h hlt

end PEqualNP.Outside.V_meta_128119__k13

theorem PEqualNP.Outside.V_meta_128119__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228865888059982069 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228865888059982069 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128119__k13.upper, PEqualNP.Outside.V_meta_128119__k13.lower⟩
