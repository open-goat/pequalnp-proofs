import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128060__k12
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


def w0 : Nat := 0xffff0000

def w1 : Nat := 0xaaaaaaaaaaaa

def w2 : Nat := 0xc000c000c000c

def w3 : Nat := 0x22002200220022

def w4 : Nat := 0x22222222222222

def w5 : Nat := 0xaa00aa00aa00aa

def w6 : Nat := 0xaaaaaaaaaaaaaa

def w7 : Nat := 0xcc00cc00cc00cc

def w8 : Nat := 0xcccccccccccccc

def w9 : Nat := 0xf000f000f000f0

def w10 : Nat := 0xfc00fc00fc00fc

def w11 : Nat := 0xff000000000000

def w12 : Nat := 0xff000000ff0000

def w13 : Nat := 0x202222222222222

def w14 : Nat := 0x300030003000300

def w15 : Nat := 0x700070007000700

def w16 : Nat := 0x80a080a080a080a

def w17 : Nat := 0xa000a000a000a00

def w18 : Nat := 0xa0a0a0a0a0a0a0a

def w19 : Nat := 0xa0aaaaaaaaaaaaa

def w20 : Nat := 0xace0ace0ace0ace

def w21 : Nat := 0xc000c000c000c00

def w22 : Nat := 0xc0c0c0c0c0c0c0c

def w23 : Nat := 0xc0ccccccccccccc

def w24 : Nat := 0xcae0cae0cae0cae

def w25 : Nat := 0xccc0ccc0ccc0ccc

def w26 : Nat := 0xcf00cf00cf00cf0

def w27 : Nat := 0xcfc0cfc0cfc0cfc

def w28 : Nat := 0xd000d000d000d00

def w29 : Nat := 0xf000f000f000f00

def w30 : Nat := 0xf020f020f020f02

def w31 : Nat := 0xf080f080f080f08

def w32 : Nat := 0xf0c0f0c0f0c0f0c

def w33 : Nat := 0xfcc0fcc0fcc0fcc

def w34 : Nat := 0xff00ff00ff00ff0

def w35 : Nat := 0x1030103010301030

def w36 : Nat := 0x1144114411441144

def w37 : Nat := 0x2020202020202020

def w38 : Nat := 0x20a020a020a020a0

def w39 : Nat := 0x20f020f020f020f0

def w40 : Nat := 0x2200220022002200

def w41 : Nat := 0x2200222222222222

def w42 : Nat := 0x2202220222022202

def w43 : Nat := 0x2222000000000000

def w44 : Nat := 0x2222222222222222

def w45 : Nat := 0x2222aaaaaaaaaaaa

def w46 : Nat := 0x222a222a222a222a

def w47 : Nat := 0x2288228822882288

def w48 : Nat := 0x22a222a222a222a2

def w49 : Nat := 0x22aa222222222222

def w50 : Nat := 0x22aa22aa22aa22aa

def w51 : Nat := 0x22f222f222f222f2

def w52 : Nat := 0x22ff222222222222

def w53 : Nat := 0x2a0a2a0a2a0a2a0a

def w54 : Nat := 0x2a2a2a2a2a2a2a2a

def w55 : Nat := 0x2e2e2e2e2e2e2e2e

def w56 : Nat := 0x2f222f222f222f22

def w57 : Nat := 0x3000300030003000

def w58 : Nat := 0x3030303030303030

def w59 : Nat := 0x30ba30ba30ba30ba

def w60 : Nat := 0x30f030f030f030f0

def w61 : Nat := 0x30fc30fc30fc30fc

def w62 : Nat := 0x3300330033003300

def w63 : Nat := 0x3330333033303330

def w64 : Nat := 0x3333000000000000

def w65 : Nat := 0x3333000033330000

def w66 : Nat := 0x33cc33cc33cc33cc

def w67 : Nat := 0x33f033f033f033f0

def w68 : Nat := 0x33ff000000000000

def w69 : Nat := 0x33ff000033ff0000

def w70 : Nat := 0x33ff330033003300

def w71 : Nat := 0x3b003b003b003b00

def w72 : Nat := 0x3b0a3b0a3b0a3b0a

def w73 : Nat := 0x3f003f003f003f00

def w74 : Nat := 0x3f0c3f0c3f0c3f0c

def w75 : Nat := 0x3f303f303f303f30

def w76 : Nat := 0x4444cccccccccccc

def w77 : Nat := 0x44cc44cc44cc44cc

def w78 : Nat := 0x4c4c4c4c4c4c4c4c

def w79 : Nat := 0x5050505050505050

def w80 : Nat := 0x50f050f050f050f0

def w81 : Nat := 0x54fc54fc54fc54fc

def w82 : Nat := 0x55ff000000000000

def w83 : Nat := 0x55ff000055ff0000

def w84 : Nat := 0x5f005f005f005f00

def w85 : Nat := 0x5f4c5f4c5f4c5f4c

def w86 : Nat := 0x7070707070707070

def w87 : Nat := 0x70f070f070f070f0

def w88 : Nat := 0x7700770077007700

def w89 : Nat := 0x7770777077707770

def w90 : Nat := 0x7777000000000000

def w91 : Nat := 0x8080808080808080

def w92 : Nat := 0x80a080a080a080a0

def w93 : Nat := 0x80f0808080808080

def w94 : Nat := 0x80f080f080f080f0

def w95 : Nat := 0x8800880088008800

def w96 : Nat := 0x8800888888888888

def w97 : Nat := 0x8888888888888888

def w98 : Nat := 0x8888aaaaaaaaaaaa

def w99 : Nat := 0x88a888a888a888a8

def w100 : Nat := 0x88aa888888888888

def w101 : Nat := 0x88aa88aa88aa88aa

def w102 : Nat := 0x88f888f888f888f8

def w103 : Nat := 0x88ff888888888888

def w104 : Nat := 0x8a0a8a0a8a0a8a0a

def w105 : Nat := 0x8a8a8a8a8a8a8a8a

def w106 : Nat := 0x8f888f888f888f88

def w107 : Nat := 0xa0a0a0a0a0a0a0a0

def w108 : Nat := 0xa0aaa0aaa0aaa0aa

def w109 : Nat := 0xa0eca0eca0eca0ec

def w110 : Nat := 0xa2a0a2a0a2a0a2a0

def w111 : Nat := 0xa2a2222222222222

def w112 : Nat := 0xa2a2a2a2a2a2a2a2

def w113 : Nat := 0xa2aaa2aaa2aaa2aa

def w114 : Nat := 0xa8a8888888888888

def w115 : Nat := 0xaa00aa00aa00aa00

def w116 : Nat := 0xaa00aaaaaaaaaaaa

def w117 : Nat := 0xaa08aa08aa08aa08

def w118 : Nat := 0xaa0aaa0aaa0aaa0a

def w119 : Nat := 0xaa22222222222222

def w120 : Nat := 0xaa22aa22aa22aa22

def w121 : Nat := 0xaa88888888888888

def w122 : Nat := 0xaa88aa88aa88aa88

def w123 : Nat := 0xaaa0aaa0aaa0aaa0

def w124 : Nat := 0xaaaa000000000000

def w125 : Nat := 0xaaaaaaaaaaaaaaaa

def w126 : Nat := 0xae0cae0cae0cae0c

def w127 : Nat := 0xb030b030b030b030

def w128 : Nat := 0xb300b300b300b300

def w129 : Nat := 0xb3a0b3a0b3a0b3a0

def w130 : Nat := 0xba30ba30ba30ba30

def w131 : Nat := 0xbb00330033003300

def w132 : Nat := 0xc000c000c000c000

def w133 : Nat := 0xc0c0c0c0c0c0c0c0

def w134 : Nat := 0xc0ccc0ccc0ccc0cc

def w135 : Nat := 0xc0eac0eac0eac0ea

def w136 : Nat := 0xc0f0c0c0c0c0c0c0

def w137 : Nat := 0xc0f0c0c0c0f0c0c0

def w138 : Nat := 0xc0f0c0f0c0f0c0f0

def w139 : Nat := 0xc3ccc3ccc3ccc3cc

def w140 : Nat := 0xc4c4c4c4c4c4c4c4

def w141 : Nat := 0xc4ccc4ccc4ccc4cc

def w142 : Nat := 0xcc00cc00cc00cc00

def w143 : Nat := 0xcc00cc00cccccccc

def w144 : Nat := 0xcc00cccccccccccc

def w145 : Nat := 0xcc08cc08cc08cc08

def w146 : Nat := 0xcc0ccc0ccc0ccc0c

def w147 : Nat := 0xcc44cc44cc44cc44

def w148 : Nat := 0xccc0ccc0ccc0ccc0

def w149 : Nat := 0xcccc000000000000

def w150 : Nat := 0xcccc0000cccc0000

def w151 : Nat := 0xcccccccccccccccc

def w152 : Nat := 0xcceecceecceeccee

def w153 : Nat := 0xccf0ccf0ccf0ccf0

def w154 : Nat := 0xccfcccfcccfcccfc

def w155 : Nat := 0xccffcccccccccccc

def w156 : Nat := 0xccffccccccffcccc

def w157 : Nat := 0xce0ace0ace0ace0a

def w158 : Nat := 0xcecccecccecccecc

def w159 : Nat := 0xcf00cf00cf00cf00

def w160 : Nat := 0xcfcccfcccfcccfcc

def w161 : Nat := 0xd0d0d0d0d0d0d0d0

def w162 : Nat := 0xd0f0d0d0d0d0d0d0

def w163 : Nat := 0xd0f0d0f0d0f0d0f0

def w164 : Nat := 0xdcdcdcdcdcdcdcdc

def w165 : Nat := 0xdd00dd00dd00dd00

def w166 : Nat := 0xddd0ddd0ddd0ddd0

def w167 : Nat := 0xdddd000000000000

def w168 : Nat := 0xddff000000000000

def w169 : Nat := 0xddff0000ddff0000

def w170 : Nat := 0xe0c0e0c0e0c0e0c0

def w171 : Nat := 0xe0e0e0e0e0e0e0e0

def w172 : Nat := 0xeac0eac0eac0eac0

def w173 : Nat := 0xeca0eca0eca0eca0

def w174 : Nat := 0xecececececececec

def w175 : Nat := 0xee22ee22ee22ee22

def w176 : Nat := 0xee88ee88ee88ee88

def w177 : Nat := 0xeeaaeeaaeeaaeeaa

def w178 : Nat := 0xeecceecceecceecc

def w179 : Nat := 0xeeeecccccccccccc

def w180 : Nat := 0xeeeeeeeeeeeeeeee

def w181 : Nat := 0xf000f000f000f000

def w182 : Nat := 0xf030f030f030f030

def w183 : Nat := 0xf0ccf0ccf0ccf0cc

def w184 : Nat := 0xf0f0000000000000

def w185 : Nat := 0xf0f0f0f0f0f0f0f0

def w186 : Nat := 0xf0faf0faf0faf0fa

def w187 : Nat := 0xf0fcf0fcf0fcf0fc

def w188 : Nat := 0xf200f200f200f200

def w189 : Nat := 0xf222f222f222f222

def w190 : Nat := 0xf2f2222222222222

def w191 : Nat := 0xf2f2f2f2f2f2f2f2

def w192 : Nat := 0xf300330033003300

def w193 : Nat := 0xf300f300f300f300

def w194 : Nat := 0xf3f0f3f0f3f0f3f0

def w195 : Nat := 0xf4fcf4fcf4fcf4fc

def w196 : Nat := 0xf500f500f500f500

def w197 : Nat := 0xf5c4f5c4f5c4f5c4

def w198 : Nat := 0xf700f700f700f700

def w199 : Nat := 0xf7f0f7f0f7f0f7f0

def w200 : Nat := 0xf800f800f800f800

def w201 : Nat := 0xf888f888f888f888

def w202 : Nat := 0xf8f8888888888888

def w203 : Nat := 0xf8f8f8f8f8f8f8f8

def w204 : Nat := 0xfaf0faf0faf0faf0

def w205 : Nat := 0xfc00fc00fc00fc00

def w206 : Nat := 0xfc54fc54fc54fc54

def w207 : Nat := 0xfcf0fcf0fcf0fcf0

def w208 : Nat := 0xfcf4fcf4fcf4fcf4

def w209 : Nat := 0xfcfccccccccccccc

def w210 : Nat := 0xfcfcfcfcfcfcfcfc

def w211 : Nat := 0xfdf0fdf0fdf0fdf0

def w212 : Nat := 0xff00000000000000

def w213 : Nat := 0xff000000ff000000

def w214 : Nat := 0xff00ff00ff00ff00

def w215 : Nat := 0xff0aff0aff0aff0a

def w216 : Nat := 0xff0cff0cff0cff0c

def w217 : Nat := 0xff22222222222222

def w218 : Nat := 0xff22ff22ff22ff22

def w219 : Nat := 0xff30ff30ff30ff30

def w220 : Nat := 0xff88888888888888

def w221 : Nat := 0xff88ff88ff88ff88

def w222 : Nat := 0xffa0ffa0ffa0ffa0

def w223 : Nat := 0xffc0ffc0ffc0ffc0

def w224 : Nat := 0xffcccccccccccccc

def w225 : Nat := 0xffccffccffccffcc

def w226 : Nat := 0xfff0fff0fff0fff0

def w227 : Nat := 0xffff000000000000

def w228 : Nat := 0xffff0000cc000000

def w229 : Nat := 0xffff0000ffff0000

def w230 : Nat := 0xffffaa00aa00aa00

def w231 : Nat := 0xffffcc00cc00cc00

def w232 : Nat := 0xffffffff00000000

def w233 : Nat := 0xffffffffcc00cc00

def n11_T : Nat := 0x2e2e2e2e2e2e2e2e
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,32]
def n11_QM : List Nat := [1,16,64,0x80]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 15 4 4 16 0x1111 0xffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d2_0 : List (List Nat) := [[w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2_0 : LevelN true n11_T 2 n11_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 1) rfl rfl (by decide +kernel)
def n11_d2 : List (List Nat) := n11_d2_0
theorem n11_l2 : LevelN true n11_T 2 n11_d2 := n11_l2_0
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 1 = n11_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 3 :=
  lowSearch n11_B n11_l2 (by decide +kernel)

def n12_T : Nat := 0x7e7e7e7e7e7e7e7e
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,16,32,64]
def n12_QM : List Nat := [1,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 3 6 2 4 0x555 0xfff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d2_0 : List (List Nat) := [[w97,w180,w185],[w125,w151,w191],[w105,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 1) rfl rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 3 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w97,w125,w151,w185],[w125,w151,w180,w185],[w18,w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 3) (nx := n12_x2) (hintWords 16 16 [0xb400]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 3 = n12_d3.length := by decide +kernel
def n12_d4_0 : List (List Nat) := [[w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 :=
  levelStep_fast (nl := 3) (nx := n12_x3) (hintWords 32 12 [0x8a1497088359420]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)

def n13_T : Nat := 0xacacacacacacacac
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,32,0x80]
def n13_QM : List Nat := [1,2,16,64]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 15 4 4 16 0x1111 0xffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d2_0 : List (List Nat) := [[w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 3 :=
  lowSearch n13_B n13_l2 (by decide +kernel)

def n15_T : Nat := 0x2efc2efc2efc2efc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n15_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n15_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n15_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n11_B n11_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(1,[]),(1,[(1,0,1)]),(1,[(3,0,1)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n15_QM : List Nat := [1,2,0x100,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 9 9 63 10 6 64 0x41041041041041 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d5_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3312313131031331,0x822760205040]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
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

def n17_T : Nat := 0x88f088f088f088f0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n17_B n13_B n13_L (by decide +kernel)
def n17_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n17_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n20_T : Nat := 0x8f808f808f808f8
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n11_B n11_L (by decide +kernel)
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
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w125,w151,w185,w214]]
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

def n22_T : Nat := 0xeac8eac8eac8eac8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n22_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d3_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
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

def n25_T : Nat := 0xeaaac080eaaac080
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n25_B n22_B n22_L (by decide +kernel)
def n25_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[7,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,3,4,5,6,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n25_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d4_0 : List (List Nat) := [[w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)

def n32_T : Nat := 0x2c2c2c2c2c2c2c2c
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32]
def n32_QM : List Nat := [1,2,16,64,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 31 3 5 32 0x421 0x7fff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d1_0 : List (List Nat) := [[w151,w171],[w164,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1_0 : LevelN true n32_T 1 n32_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_d1 : List (List Nat) := n32_d1_0
theorem n32_l1 : LevelN true n32_T 1 n32_d1 := n32_l1_0
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 2 = n32_d1.length := by decide +kernel
def n32_d2_0 : List (List Nat) := [[w151,w180,w185],[w44,w151,w185],[w107,w151,w185],[w79,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 2) (nx := n32_x1) (hintWords 2 64 [2]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 4 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 4) (nx := n32_x2) (hintWords 4 32 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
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

def n34_T : Nat := 0x3e3e3e3e3e3e3e3e
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16,32]
def n34_QM : List Nat := [1,64,0x80]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 7 5 3 8 0x1249 0x7fff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d1_0 : List (List Nat) := [[w151,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l1_0 : LevelN true n34_T 1 n34_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 0) rfl rfl (by decide +kernel)
def n34_d1 : List (List Nat) := n34_d1_0
theorem n34_l1 : LevelN true n34_T 1 n34_d1 := n34_l1_0
def n34_x1 := toC16 n34_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len1 : 1 = n34_d1.length := by decide +kernel
def n34_d2_0 : List (List Nat) := [[w151,w180,w185],[w18,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2_0 : LevelN true n34_T 2 n34_d2_0 :=
  levelStep_fast (nl := 1) (nx := n34_x1) (hintWords 2 64 [1]) n34_cfg n34_l1 n34_len1 rfl (by decide +kernel)
def n34_d2 : List (List Nat) := n34_d2_0
theorem n34_l2 : LevelN true n34_T 2 n34_d2 := n34_l2_0
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 2 = n34_d2.length := by decide +kernel
def n34_d3_0 : List (List Nat) := [[w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 2) (nx := n34_x2) (hintWords 4 32 [0x6c]) n34_cfg n34_l2 n34_len2 rfl (by decide +kernel)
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

def n35_T : Nat := 0x2efa2efa2efa2efa
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n35_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n35_B n11_B n11_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n35_QM : List Nat := [1,4,0x100,0x1000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w142,w177,w185,w214],[w125,w142,w181,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 2 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w125,w142,w185,w214],[w125,w151,w181,w185,w214],[w29,w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 2) (nx := n35_x3) (hintWords 8 21 [0x514161c]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 3 = n35_d4.length := by decide +kernel
def n35_d5_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 3) (nx := n35_x4) (hintWords 8 21 [0x1021249402492249,0x6029]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)

def n37_T : Nat := 0xff80ff80ff80ff8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n34_B n34_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n37_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d4_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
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

def n38_T : Nat := 0x8f8ff8808f8ff88
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n38_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n38_B n20_B n20_L (by decide +kernel)
def n38_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[]),(1,[(0,1,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,7,8,9,10,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,4,5,6,16,17,18,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def n38_QM : List Nat := [1,2,4,16,32,64,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 7 7 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d6_0 : List (List Nat) := [[w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x100924b6d9249449,0x30236db2012496db,0x602b]) n38_cfg (LevelN_nil true n38_T 5) rfl rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 1 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 7 :=
  lowSearch n38_B n38_l6 (by decide +kernel)

def n39_T : Nat := 0xacecacecacecacec
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n39_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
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

def n40_T : Nat := 0x88f0f8f088f0f8f0
def n40_R : List Nat := [0,1,2,3,4]
def n40_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n40_B n39_B n39_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[4,5,6,7,11,12,13,14,15,20,21,22,23,27,31],[0,1,2,3,8,9,10,16,17,18,19,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def n40_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 1 1 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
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

def n41_T : Nat := 0x6e6e6e6e6e6e6e6e
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,32,64]
def n41_QM : List Nat := [1,16,0x80]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 7 5 3 8 0x1249 0x7fff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w112,w151]]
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
def n41_d2_0 : List (List Nat) := [[w107,w125,w151],[w18,w125,w151]]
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
def n41_d3_0 : List (List Nat) := [[w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 4 32 [0xe4]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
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

def n42_T : Nat := 0x3efe3efe3efe3efe
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n42_QM : List Nat := [1,0x100,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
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

def n43_T : Nat := 0xff8fff80ff8fff8
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n43_B n42_B n42_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,24,25,26,27],[0,1,2,16,17,18,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n43_QM : List Nat := [1,2,4,0x10000,0x20000,0x40000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 9 9 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d5_0 : List (List Nat) := [[w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x7654321000000000,8]) n43_cfg (LevelN_nil true n43_T 4) rfl rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)

def n44_T : Nat := 0x2cec2cec2cec2cec
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n44_B n11_B n11_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n44_s0
  · exact n44_s1
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n44_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)

def n45_T : Nat := 0x7efe7efe7efe7efe
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n12_B n12_L (by decide +kernel)
def n45_Z : List SliceD := [(0xff00,5,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n45_QM : List Nat := [1,0x100,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 13 13 7 13 3 8 0x1249249249 0x7fffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d5_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa900000087654321,0xcb]) n45_cfg (LevelN_nil true n45_T 4) rfl rfl (by decide +kernel)
def n45_d5 : List (List Nat) := n45_d5_0
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := n45_l5_0
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)

def n49_T : Nat := 0xe8e8e8e8e8e8e8e8
def n49_R : List Nat := [0,1,2]
def n49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [8,32,64,0x80]
def n49_QM : List Nat := [1,2,4,16]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 0 15 4 4 16 0x1111 0xffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w125,w151,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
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

def n50_T : Nat := 0x2ef82ef82ef82ef8
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n50_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n50_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n50_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n50_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s4 : SliceProp true n50_R n50_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n50_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s5 : SliceProp true n50_R n50_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n50_B n11_B n11_L (by decide +kernel)
def n50_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
  · exact n50_s4
  · exact n50_s5
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(1,[]),(5,[]),(1,[(2,0,1)]),(1,[(0,0,2)]),(0,[]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(3,[(1,0,1)]),(1,[(1,0,1)]),(3,[(1,0,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(3,0,1)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(1,[(2,0,1),(2,2,3)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(3,0,2),(1,1,3)]),(0,[(3,0,2)]),(1,[(3,1,2),(2,0,3)]),(1,[(0,0,1)]),(1,[(2,1,2)]),(3,[(2,0,1),(1,2,3)]),(1,[(0,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(2,0,2),(1,1,3)]),(1,[(2,0,1),(1,2,3)]),(1,[(3,0,1),(1,2,3)]),(1,[(3,0,1),(2,2,3)]),(1,[(0,0,2),(1,0,2)]),(1,[(2,0,2),(1,1,3)]),(1,[(3,0,2),(2,1,3)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,1,2),(1,0,3)]),(1,[(2,1,2),(2,0,3)]),(1,[(3,1,2),(1,0,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[]],[3,4,5,6,7,9,10,11,13],[0,1,2,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n50_QM : List Nat := [1,2,4,0x100,0x1000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 43 43 127 9 7 128 0x102040810204081 0x7fffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d3_0 : List (List Nat) := [[w125,w151,w193,w226],[w9,w22,w88,w125],[w97,w125,w193,w226],[w22,w102,w125,w214],[w22,w125,w165,w226],[w44,w125,w193,w226],[w125,w151,w194,w215],[w125,w151,w194,w196],[w77,w125,w138,w214],[w61,w177,w185,w214],[w26,w125,w151,w214],[w26,w125,w151,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_0 : LevelN true n50_T 3 n50_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [28]) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_d3_1 : List (List Nat) := [[w26,w125,w151,w226],[w22,w50,w214,w226],[w9,w22,w50,w214],[w22,w67,w125,w214],[w22,w125,w153,w214],[w22,w46,w214,w226],[w66,w177,w185,w214],[w142,w176,w185,w214],[w50,w66,w185,w214],[w122,w142,w181,w185],[w47,w66,w185,w214],[w36,w66,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_1 : LevelN true n50_T 3 n50_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_d3_2 : List (List Nat) := [[w118,w151,w194,w214],[w125,w146,w194,w214],[w125,w134,w194,w214],[w125,w151,w194,w198],[w113,w151,w194,w214],[w125,w139,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_2 : LevelN true n50_T 3 n50_d3_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_d3 : List (List Nat) := (n50_d3_0 ++ (n50_d3_1 ++ n50_d3_2))
theorem n50_l3 : LevelN true n50_T 3 n50_d3 := (LevelN_append n50_l3_0 (LevelN_append n50_l3_1 n50_l3_2))
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 30 = n50_d3.length := by decide +kernel
def n50_d4_0 : List (List Nat) := [[w125,w151,w185,w193,w214],[w22,w125,w151,w214,w226],[w125,w151,w185,w207,w214],[w125,w151,w185,w187,w214],[w125,w142,w185,w203,w214],[w62,w125,w185,w203,w214],[w125,w151,w181,w203,w214],[w29,w125,w151,w203,w214],[w125,w151,w185,w200,w214],[w15,w125,w151,w185,w214],[w125,w142,w185,w221],[w125,w151,w181,w185,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x410000006bac1,4]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_1 : List (List Nat) := [[w31,w125,w151,w185,w214],[w125,w151,w185,w199,w214],[w88,w125,w185,w210,w214],[w22,w88,w125,w185,w214],[w88,w125,w151,w181,w185],[w9,w88,w125,w151,w185],[w97,w125,w185,w205,w214],[w97,w125,w185,w193,w214],[w22,w97,w125,w214,w226],[w9,w22,w97,w125,w214],[w97,w125,w185,w207,w214],[w97,w125,w185,w194,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_1 : LevelN true n50_T 4 n50_d4_1 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0xd2b001c0b02000,0xecb81b6d053]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_2 : List (List Nat) := [[w97,w125,w194,w214],[w125,w151,w185,w201,w214],[w89,w125,w151,w185,w214],[w102,w125,w151,w185,w214],[w106,w125,w151,w185,w214],[w125,w142,w185,w191,w214],[w125,w151,w191,w214,w226],[w9,w125,w151,w191,w214],[w125,w151,w185,w188,w214],[w28,w125,w151,w185,w214],[w29,w125,w151,w185,w218],[w30,w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_2 : LevelN true n50_T 4 n50_d4_2 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x2e1045d65d6041,0x1047044]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_3 : List (List Nat) := [[w22,w125,w165,w185,w214],[w125,w151,w185,w211,w214],[w125,w151,w165,w185,w226],[w29,w125,w151,w165,w185],[w22,w55,w125,w185,w214],[w21,w44,w125,w185,w214],[w44,w125,w185,w193,w214],[w22,w44,w125,w214,w226],[w9,w22,w44,w125,w214],[w125,w142,w175,w185,w214],[w44,w125,w185,w207,w214],[w125,w151,w185,w189,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_3 : LevelN true n50_T 4 n50_d4_3 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x4c36400400afbc0,0x356f070c01]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_4 : List (List Nat) := [[w25,w44,w125,w185,w214],[w125,w151,w166,w185,w214],[w44,w125,w148,w185,w214],[w51,w125,w151,w185,w214],[w44,w125,w146,w185,w214],[w56,w125,w151,w185,w214],[w125,w128,w151,w185,w214],[w62,w78,w125,w185,w214],[w125,w142,w151,w185,w222],[w84,w125,w142,w151,w185],[w7,w84,w125,w151,w185],[w125,w151,w173,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_4 : LevelN true n50_T 4 n50_d4_4 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 8 21 [0x2e89118]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_5 : List (List Nat) := [[w85,w125,w151,w185,w214],[w109,w125,w151,w185,w214],[w125,w129,w151,w185,w214],[w107,w125,w151,w194,w214],[w71,w125,w151,w185,w214],[w125,w140,w185,w210,w214],[w125,w140,w185,w214,w225],[w62,w125,w151,w185,w215],[w125,w145,w185,w214],[w29,w125,w151,w185,w215],[w125,w151,w185,w196,w225],[w62,w125,w151,w185,w196]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_5 : LevelN true n50_T 4 n50_d4_5 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x7317181c2080044,0x321c0004100000]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_6 : List (List Nat) := [[w125,w151,w185,w196,w226],[w29,w125,w151,w185,w196],[w125,w151,w157,w185,w214],[w125,w151,w185,w197,w214],[w20,w125,w151,w185,w214],[w72,w125,w151,w185,w214],[w18,w125,w151,w194,w214],[w125,w151,w185,w195,w214],[w58,w77,w125,w185,w214],[w62,w77,w125,w185,w214],[w125,w133,w151,w204,w214],[w22,w125,w151,w204,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_6 : LevelN true n50_T 4 n50_d4_6 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0xc41084084000540,0x11f34407b2]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_7 : List (List Nat) := [[w125,w151,w181,w204,w214],[w29,w125,w151,w204,w214],[w125,w151,w172,w185,w214],[w81,w125,w151,w185,w214],[w115,w125,w151,w185,w205],[w10,w115,w125,w151,w185],[w125,w126,w151,w185,w214],[w125,w130,w151,w185,w214],[w115,w125,w151,w194,w214],[w115,w125,w138,w151,w214],[w115,w125,w154,w185,w214],[w115,w125,w146,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_7 : LevelN true n50_T 4 n50_d4_7 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x56014112042000,51]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_8 : List (List Nat) := [[w9,w29,w115,w125,w151],[w125,w151,w185,w208,w214],[w125,w147,w185,w210,w214],[w125,w151,w186,w210,w214],[w58,w125,w151,w186,w214],[w125,w135,w151,w185,w214],[w125,w151,w185,w206,w214],[w5,w125,w151,w185,w205],[w24,w125,w151,w185,w214],[w59,w125,w151,w185,w214],[w5,w125,w151,w194,w214],[w5,w125,w138,w151,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_8 : LevelN true n50_T 4 n50_d4_8 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x7df00081f]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_9 : List (List Nat) := [[w73,w125,w151,w214,w226],[w75,w125,w151,w214,w226],[w142,w177,w185,w210,w214],[w50,w142,w185,w210,w214],[w50,w185,w210,w214],[w61,w125,w142,w185,w214],[w125,w148,w185,w210,w214],[w125,w151,w185,w205,w226],[w125,w134,w185,w210,w214],[w29,w125,w151,w185,w205],[w10,w29,w125,w151,w185],[w21,w125,w151,w214,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_9 : LevelN true n50_T 4 n50_d4_9 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x51d000114747c2,0x1ac0]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_10 : List (List Nat) := [[w9,w21,w125,w151,w214],[w22,w117,w151,w185,w214],[w22,w125,w151,w216,w226],[w125,w142,w185,w216],[w29,w125,w151,w185,w216],[w22,w125,w151,w193,w226],[w125,w151,w193,w194,w214],[w9,w125,w151,w193,w214],[w125,w151,w185,w193,w226],[w125,w151,w193,w214,w226],[w125,w151,w193,w226],[w29,w125,w151,w185,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_10 : LevelN true n50_T 4 n50_d4_10 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x6b100104000af5,0x2bdf6c2dd6b]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_11 : List (List Nat) := [[w22,w50,w185,w214],[w22,w125,w142,w214,w226],[w9,w22,w125,w142,w214],[w22,w74,w125,w185,w214],[w22,w62,w125,w214,w226],[w9,w22,w62,w125,w214],[w125,w151,w194,w214,w226],[w22,w125,w148,w214,w226],[w22,w63,w125,w214,w226],[w22,w27,w125,w151,w214],[w151,w177,w185,w207,w214],[w60,w151,w177,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_11 : LevelN true n50_T 4 n50_d4_11 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 64 10 [0x94e7beb8e787c0,0x2f2bebb]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_12 : List (List Nat) := [[w142,w177,w185,w214,w225],[w50,w151,w185,w207,w214],[w50,w60,w151,w185,w214],[w50,w142,w185,w214,w225],[w50,w151,w181,w185,w214],[w50,w151,w185,w214,w226],[w9,w50,w151,w185,w214],[w29,w50,w151,w185,w214],[w125,w142,w185,w187,w214],[w125,w151,w181,w207,w214],[w29,w125,w151,w207,w214],[w122,w142,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_12 : LevelN true n50_T 4 n50_d4_12 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 128 9 [0x3f2a0001f3e01f3d,0x357200f870ce001f,0x480100a40855f00]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_13 : List (List Nat) := [[w66,w125,w142,w185,w214],[w66,w125,w185,w214],[w125,w142,w181,w185,w225],[w32,w125,w142,w185,w214],[w67,w125,w151,w185,w214],[w118,w142,w151,w185,w214],[w125,w151,w153,w185,w214],[w122,w151,w181,w185,w214],[w29,w122,w151,w185,w214],[w33,w125,w151,w185,w214],[w125,w151,w183,w185,w214],[w62,w125,w185,w187,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_13 : LevelN true n50_T 4 n50_d4_13 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 128 9 [0x1000204282fde95,0x4004ec207061cdba]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_14 : List (List Nat) := [[w125,w151,w181,w194,w214],[w9,w125,w151,w194,w214],[w29,w125,w151,w194,w214],[w110,w125,w151,w194,w214],[w16,w125,w151,w194,w214],[w21,w125,w151,w194,w214],[w25,w62,w125,w185,w214],[w62,w125,w151,w181,w226],[w62,w118,w151,w185,w214],[w62,w125,w146,w185,w214],[w62,w125,w134,w185,w214],[w25,w125,w151,w214,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_14 : LevelN true n50_T 4 n50_d4_14 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 128 9 [0x4662580458806197,0x44050d5828b1cb9e,0xae282]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4_15 : List (List Nat) := [[w34,w125,w151,w214],[w46,w151,w185,w214,w226],[w125,w134,w151,w214,w226],[w48,w125,w146,w185,w214],[w29,w34,w125,w151,w214],[w9,w125,w134,w151,w214],[w29,w125,w158,w185,w214],[w29,w125,w141,w185,w214],[w29,w113,w151,w185,w214],[w21,w125,w160,w185,w214],[w14,w125,w134,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_15 : LevelN true n50_T 4 n50_d4_15 :=
  levelStep_fast (nl := 30) (nx := n50_x3) (hintWords 128 9 [0x116448541d53c]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_d4 : List (List Nat) := ((((n50_d4_0 ++ n50_d4_1) ++ (n50_d4_2 ++ n50_d4_3)) ++ ((n50_d4_4 ++ n50_d4_5) ++ (n50_d4_6 ++ n50_d4_7))) ++ (((n50_d4_8 ++ n50_d4_9) ++ (n50_d4_10 ++ n50_d4_11)) ++ ((n50_d4_12 ++ n50_d4_13) ++ (n50_d4_14 ++ n50_d4_15))))
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n50_l4_0 n50_l4_1) (LevelN_append n50_l4_2 n50_l4_3)) (LevelN_append (LevelN_append n50_l4_4 n50_l4_5) (LevelN_append n50_l4_6 n50_l4_7))) (LevelN_append (LevelN_append (LevelN_append n50_l4_8 n50_l4_9) (LevelN_append n50_l4_10 n50_l4_11)) (LevelN_append (LevelN_append n50_l4_12 n50_l4_13) (LevelN_append n50_l4_14 n50_l4_15))))
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 191 = n50_d4.length := by decide +kernel
def n50_d5_0 : List (List Nat) := [[w22,w125,w151,w185,w214],[w125,w142,w151,w185,w214],[w7,w125,w151,w185,w214],[w125,w151,w185,w214,w226],[w29,w125,w151,w185,w214],[w125,w151,w185,w203,w214],[w125,w151,w185,w214,w221],[w88,w125,w151,w185,w214],[w97,w125,w185,w210,w214],[w22,w97,w125,w185,w214],[w97,w125,w142,w185,w214],[w62,w97,w125,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 128 9 [0x4000000a00180,0x2000000100ac004,0x6060018004b0080,0x2d00000010000380,0x8000010200100,0x2e0000008000c000,0x908000000800100,0x1001002c040c204,0xa08102020810202,0x408000810028183,0xc162c2020808102,0x30382020808c,0x31000182f0400100,0x41c346b408119b2,0x406102010804204,0x4061000400d4200,0x3708101046c10080,0x108000830804000,0xf1e0000268e0100,0x20205e3b0001d39,0xc220c0b92204802,0x800002f4000,0x3e0004000000c180,0x1474001000000080,0x6000010101f85,0x30001a840001780,0x100020862a00000,0x4384040810604701,0x430c00810000081,0x3cc04]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_1 : List (List Nat) := [[w97,w125,w151,w181,w185,w214],[w97,w125,w151,w185,w214,w226],[w9,w97,w125,w151,w185,w214],[w29,w97,w125,w151,w185,w214],[w125,w151,w185,w191,w214],[w125,w151,w185,w214,w218],[w125,w151,w165,w185,w214],[w22,w44,w125,w185,w214],[w44,w125,w142,w185,w214],[w44,w125,w151,w181,w185,w214],[w44,w125,w151,w185,w214,w226],[w9,w44,w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_1 : LevelN true n50_T 5 n50_d5_1 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 128 9 [0x176d81310402200,0x7e0c3c50010000,0x21c1800918001,0x10001a470101e04,0x104001050a14132,0x102064010004001,0x80822604092e549,0x40010084080c004,0x405342010804004,0x608000810812704,0x60c18386061c386,0x1033c0810004007,0x53a5440810532802,0x55a804083000c001,0x528167810408000,0x19160080015eb14,0x150c0ca830c0c204,0x1b408081a964a86,0x51080a4db021c182,0x1bb58383b810201,0x4abe043830212f04,0x2b82]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_2 : List (List Nat) := [[w29,w44,w125,w151,w185,w214],[w78,w125,w151,w185,w214],[w125,w151,w185,w214,w222],[w84,w125,w151,w185,w214],[w107,w125,w142,w151,w185,w214],[w107,w125,w151,w185,w214,w225],[w7,w107,w125,w151,w185,w214],[w62,w107,w125,w151,w185,w214],[w125,w140,w151,w185,w214],[w125,w151,w185,w214,w215],[w125,w151,w185,w196,w214],[w18,w125,w151,w185,w210,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_2 : LevelN true n50_T 5 n50_d5_2 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 128 9 [0x4d03503830333001,0x200000050004052,0xa030800800100,0x308104841388002,0x208080800800263,0xa06105040808204,0x204082020004080,0x2059720a1408102,0x3c98c001000b300,0x68000c3e70810107,0x6a0407482ca10100,0x200080010188082,0x683803400000,0x6cd6002000400180,0x40e10d873603680,0x4080c2040410104,0x10804004de1006e,0x20810184080b804,0x1000401d3a0c104,0x7e9cc184060b971,0x73c0c08101b008a,3]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_3 : List (List Nat) := [[w18,w22,w125,w151,w185,w214],[w18,w125,w142,w151,w185,w214],[w18,w125,w151,w185,w214,w225],[w7,w18,w125,w151,w185,w214],[w18,w62,w125,w151,w185,w214],[w18,w125,w151,w185,w214,w226],[w18,w29,w125,w151,w185,w214],[w77,w125,w151,w185,w214],[w125,w151,w185,w204,w214],[w115,w125,w133,w151,w185,w214],[w115,w125,w151,w185,w210,w214],[w22,w115,w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_3 : LevelN true n50_T 5 n50_d5_3 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x703000100010100,0x301000007750014,0x40771046d011507,0x700770003077604,0x107780100010703,0x2791e1e726e0118,0x70304040a73041e,0x374700304030a03,0x80001000207,0x300040002007a00,0x9097c007b000800,0x1007e7d02040209,0x403807f070a0100,0x1000781000304,0x10701110703027d,0x84830307118201,0x7e01000307070085,0x1402]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_4 : List (List Nat) := [[w58,w115,w125,w151,w185,w214],[w115,w125,w142,w151,w185,w214],[w115,w125,w151,w185,w214,w225],[w7,w115,w125,w151,w185,w214],[w62,w115,w125,w151,w185,w214],[w115,w125,w151,w181,w185,w214],[w115,w125,w151,w185,w214,w226],[w9,w115,w125,w151,w185,w214],[w29,w115,w125,w151,w185,w214],[w125,w147,w151,w185,w214],[w125,w151,w185,w186,w214],[w5,w125,w133,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_4 : LevelN true n50_T 5 n50_d5_4 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x7b01070307028602,0x703000100010100,0x104040e03070815,0x188870703000103,0x27f020a0302187c,0x30904041b1d0703,0x3020a8b048a8907,0x1008b0280070302,0x600000007000600,0x8c000000060700,0x4008d0100040002,0xa020a0a0a070a00,0x1008f8e0a0702,0x404020404040401,0x7030004900002]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_5 : List (List Nat) := [[w5,w125,w151,w185,w210,w214],[w5,w22,w125,w151,w185,w214],[w5,w58,w125,w151,w185,w214],[w5,w125,w142,w151,w185,w214],[w5,w62,w125,w151,w185,w214],[w5,w125,w151,w181,w185,w214],[w5,w29,w125,w151,w185,w214],[w54,w151,w185,w214],[w125,w151,w185,w214,w223],[w73,w125,w151,w185,w214],[w125,w133,w151,w214,w226],[w125,w142,w185,w210,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_5 : LevelN true n50_T 5 n50_d5_5 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x91040104028e8d01,0x10004930004921f,0x204940414070300,0x15070304000f028f,0x1f96951f1f040406,0x2001e1e00041d0a,0x7070707020202,0x1e000202000202,0x40407020202021e,0x201000400000003,0x700000204040204,0x200010400070303,0x20202020497,0x202970200000202,0x980297022c020202,0x9a11991102020101,0x1019c020201159b,0x404000001]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_6 : List (List Nat) := [[w125,w151,w185,w210,w214,w226],[w29,w125,w151,w185,w210,w214],[w125,w151,w185,w205,w214],[w10,w125,w151,w185,w214],[w22,w112,w125,w151,w185,w214],[w21,w125,w151,w185,w214],[w22,w125,w151,w185,w214,w216],[w125,w151,w185,w214,w216],[w2,w125,w151,w185,w214],[w22,w125,w151,w185,w193,w214],[w125,w151,w185,w193,w214],[w22,w125,w142,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_6 : LevelN true n50_T 5 n50_d5_6 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x42d049e022c019d,0x2e0104009f010100,0x3070307013da1a0,0x101020002009283,0x101a09e00042d02,0x202040007040304,0x402002e04000404,0x104040101048404,0x100000003a10404,0x700000303000000,0x2b002d00000007,0x5a42b0000a3a254,0x21040201a5010000,0x304030404070407,0x204000400a60400,0x402a70404010004,0x700030000000104,0x40004002e000000,0x201000100000004,0x1303070307553ea8,0x200000100040013,0xacab01aa0401a901,0x15000000aeaaad,0x400010000000200,0xaf001400000000a6,0xb1b0010002000000]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_7 : List (List Nat) := [[w22,w62,w125,w185,w214],[w22,w125,w151,w185,w214,w226],[w22,w125,w151,w214,w226],[w9,w22,w125,w151,w214],[w22,w29,w125,w151,w185,w214],[w125,w151,w185,w214,w219],[w125,w151,w159,w185,w214],[w142,w151,w177,w185,w214],[w50,w125,w142,w151,w185,w214],[w50,w142,w151,w185,w214],[w50,w151,w185,w214],[w7,w125,w142,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_7 : LevelN true n50_T 5 n50_d5_7 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x4040101181801b2,0x2020101021401,0x400ab04b4b300,0xa202020201000201,0xb50101a2adaca8a5,0x101b6b3b0563f01,0x20202b8020202b7,0x2022c0202020101,0x100b4b15740aaa3,0x42c0001aea70100,0x401020304040722,0x204020100040001,0x703070404020004,0x201000100232303,0x202020400010102,0x706000000020202,0x6000d00ba00b900,0x30000bb000099,0x6150000060001,0xbc000000150003,0xbe00009a1f00bd,0x70707001f1f0000,0x9b1f000707061f07,0xbf1f001f001faf00,0x200001500c2c1c0,0x4000000040000c3]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_8 : List (List Nat) := [[w125,w142,w151,w185,w207,w214],[w125,w151,w185,w207,w214],[w60,w125,w142,w151,w185,w214],[w125,w142,w185,w214,w225],[w125,w142,w151,w181,w185,w214],[w125,w142,w151,w185,w214,w226],[w9,w125,w142,w151,w185,w214],[w29,w125,w142,w151,w185,w214],[w122,w151,w185,w214],[w125,w151,w181,w185,w214,w225],[w29,w125,w151,w185,w214,w225],[w32,w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_8 : LevelN true n50_T 5 n50_d5_8 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x100020000bcb9,0x30703075941,0xc5c4000002000200,0xba00012d01040401,0x2404bebb000000bd,0xc704010404c60415,0xca0404c9c804,0x2c402000100bf1d,0xcba202c009c90001,0x1cdcc060004b0,0x20004b1a302c11b,0x2c5c20a00010001,0x707070701010101,0x10101010e040407,0x4ce01010404c601,0xd104d0c91dcecf04,0x100070303070acf,0x200040204040001,0x40401ca0101]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_9 : List (List Nat) := [[w7,w120,w125,w151,w185,w214],[w7,w125,w151,w185,w187,w214],[w125,w151,w185,w187,w214],[w7,w125,w151,w182,w185,w214],[w7,w62,w125,w185,w214],[w7,w125,w151,w181,w185,w214],[w7,w29,w125,w151,w185,w214],[w125,w151,w185,w194,w214],[w125,w151,w194,w214],[w125,w138,w151,w214],[w62,w125,w151,w181,w185,w214],[w62,w125,w151,w185,w214,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_9 : LevelN true n50_T 5 n50_d5_9 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x20000c315000003,0x30703072525,0xd2c302000200,0x2e020404020404,0x4d21804c8010400,0xd0d1000001010404,0x3071779176a0142,0x400010101010307,0xd5d4b5d301010100,0x10143010004042b,0x178717d717d60101,0x101010101011795,0x202d8d4b5a90101,0x101010102020202,0x202020226962688,0x101020202020202,0x2d300012b020101,0x4b3cd02b5dad901,0xda04]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_10 : List (List Nat) := [[w9,w62,w125,w151,w185,w214],[w29,w62,w125,w151,w185,w214],[w25,w125,w151,w185,w214],[w125,w151,w181,w214,w226],[w123,w125,w151,w185,w214,w226],[w125,w148,w151,w185,w214,w226],[w125,w148,w151,w185,w214],[w63,w125,w151,w185,w214,w226],[w29,w125,w151,w185,w214,w226],[w29,w125,w151,w214,w226],[w118,w151,w185,w214],[w125,w154,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_10 : LevelN true n50_T 5 n50_d5_10 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0xb402d4dc01db0fcb,0x2d5dd0102000201,0x200000007000300,0x5b002b0004000200,0x270402ded9000200,0x4020402da04de02,0xe0090404030404df,0x3000004b601a202,0x5d00000700070300,0x40002002d000000,0x2b50004009d0100,0x20402020404b700,0x40204020402e1a2,0x202020707070704,0x202021b04040702,0x40402db0404cc02,0x202020101010102,0x202022804048902,0x201040401020102,0x20404]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_11 : List (List Nat) := [[w125,w146,w151,w185,w214],[w125,w146,w185,w214],[w9,w29,w125,w151,w214],[w17,w29,w125,w151,w185,w214],[w29,w108,w125,w151,w185,w214],[w21,w29,w125,w151,w185,w214],[w29,w125,w151,w160,w185,w214],[w14,w29,w125,w151,w185,w214],[w29,w125,w134,w151,w185,w214],[w125,w134,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_11 : LevelN true n50_T 5 n50_d5_11 :=
  levelStep_fast (nl := 191) (nx := n50_x4) (hintWords 256 8 [0x5f290000070300,0x400020002000000,0x400020002000100,0x20200e22900dc00,0x2002904048a0202,0x402dc0004000200,0x40404dfe3040204,0x8b0402e4a3040404,0x70a7480e6e50304,0xaec5e70a010a0703,0xd5000001e8a200e8,0xe1e90001e901a0,0x19000703,0x9f0200040002002e,0xe4e1dd0000]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5 : List (List Nat) := (((n50_d5_0 ++ (n50_d5_1 ++ n50_d5_2)) ++ (n50_d5_3 ++ (n50_d5_4 ++ n50_d5_5))) ++ ((n50_d5_6 ++ (n50_d5_7 ++ n50_d5_8)) ++ (n50_d5_9 ++ (n50_d5_10 ++ n50_d5_11))))
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := (LevelN_append (LevelN_append (LevelN_append n50_l5_0 (LevelN_append n50_l5_1 n50_l5_2)) (LevelN_append n50_l5_3 (LevelN_append n50_l5_4 n50_l5_5))) (LevelN_append (LevelN_append n50_l5_6 (LevelN_append n50_l5_7 n50_l5_8)) (LevelN_append n50_l5_9 (LevelN_append n50_l5_10 n50_l5_11))))
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 142 = n50_d5.length := by decide +kernel
def n50_d6_0 : List (List Nat) := [[w97,w125,w151,w185,w214],[w44,w125,w151,w185,w214],[w107,w125,w151,w185,w214],[w18,w125,w151,w185,w214],[w115,w125,w151,w185,w214],[w5,w125,w151,w185,w214],[w125,w133,w151,w185,w214],[w125,w151,w185,w210,w214],[w22,w125,w151,w185,w214],[w58,w125,w151,w185,w214],[w125,w142,w151,w185,w214],[w125,w151,w185,w214,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_0 : LevelN true n50_T 6 n50_d6_0 :=
  levelStep_fast (nl := 142) (nx := n50_x5) (hintWords 256 8 [0x200030300010101,0x700020707003007,0x301320707003107,0x303030300010101,0x3030303070303,0x135000134003301,0x13a393837360100,0x102010101010301,0x10101020101013b,0x101013d0101013c,0x303030301030101,0x307030303030307,0x3f01013e01010101,0x4342414001010101,0x201020202030202,0x202020202440202,0x303460202024502,0x202020203020303,0x202020303030302,0x202024a49484702,0x107070702020202,0x70303034b070107,0x34d0707074c0707,0x302020307030303,0x303070302030203,0x5150024f4e020303,0x703550254025352,0x701070107070703,0x707075707020756,0x303070303030302,0x307030303030303,0x5803030703030303,0x605f5e5d5c5b5a59,0x704030703636261,0x204640701040107,0x304020707046507,0x303070303030303,0x303040703030303,0x46a696867660303,0x2006d04046c6b04,0x6e02070203020302,0x202000101000200,0x2001a661a580202,0x6f0202000202022b,0x2010270020200,0x201000100020202,0x133010202027102,0x1024e0c02010101,0x5903010101010107,0x1010201020c670c,0x172010202020202,0x7302012b01010101,0x7601010175017402,0x300030507000101,0x101010202000777,0x7d7c7b007a797800,0x502003e01013400,0x2000568055a024f,0x17e000201020101,0x82028180027f0100,0x202020302020283,0x202020201020207,0x185020202840202,0x5b02020202010101,0x202020202106910,0x202010101010201,0x386030607000202,0x3500030089880787,0x6500647003f0101,0x2d8a00066a065c,0x1028d78008c8b02,0x17e007201000101,0x8f01018a008e0101,0x4801010101929190,0x10e04045d0e510e,0x101040104930107,0x101010101030103,0x101010101048e01,0x402019504049401,0x12d049601020401]) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_1 : List (List Nat) := [[w7,w125,w151,w185,w214],[w62,w125,w151,w185,w214],[w125,w151,w181,w185,w214],[w125,w151,w185,w214,w226],[w9,w125,w151,w185,w214],[w29,w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_1 : LevelN true n50_T 6 n50_d6_1 :=
  levelStep_fast (nl := 142) (nx := n50_x5) (hintWords 256 8 [0x797030003080700,0x999802002c8a00,0x100010104029a7b,0x45e085208490001,0x8a00010001000804,0x4049c9b01010104,0x10101030101019d,0x101020101010107,0xa002010101019f9e,0x1010136012c0101,0x6b0f5f0f530f4a01,0x1017f010101010f,0xa2a19b0101010101,0x2021d401d37a4a3,0x202020207020302,0x2021d6c1d600202,0x2020202a5020102,0x202a19c948f0202,0x2a602022f020202,0x209410938020202,0xa709040461025409,0x203090704030407,0x404900281807371,0xaa7b040104a9a8a2,0xacab0204a6020201,0x204020204ac2fab,0x202020403030202,0xae0102020204ad07,0x202b0af02020204,0x1b421b392e020402,0x1b04046202020202,0x491028202020202,0x20202040202a304,0xb3030a030a07b2b1,0xb701b601b578b407,0x3a0202022eacabb8,0x6302550a020a430a,0x92028374020a6d0a,0x2acab0202a49d95,0xb102]) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6 : List (List Nat) := (n50_d6_0 ++ n50_d6_1)
theorem n50_l6 : LevelN true n50_T 6 n50_d6 := (LevelN_append n50_l6_0 n50_l6_1)
def n50_x6 := toC16 n50_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len6 : 18 = n50_d6.length := by decide +kernel
def n50_d7_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_0 : LevelN true n50_T 7 n50_d7_0 :=
  levelStep_fast (nl := 18) (nx := n50_x6) (hintWords 64 10 [0xef0ee0ed0ec0eb,0xe37db5d33cb10f0,0xf3beb9]) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7 : List (List Nat) := n50_d7_0
theorem n50_l7 : LevelN true n50_T 7 n50_d7 := n50_l7_0
def n50_x7 := toC16 n50_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len7 : 1 = n50_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 8 :=
  lowSearch n50_B n50_l7 (by decide +kernel)

def n52_T : Nat := 0x8f8ff8008f8ff80
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaaaaaa,8,[1,2,3,4],false) :=
  mkSlice (w := 1) n52_B n50_B n50_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaaaaaa,8,[1,2,3,4],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[7,8,9,10,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,3,4,5,6,16,17,18,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def n52_QM : List Nat := [1,2,4,8,16,32,64,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 25 25 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d8_0 : List (List Nat) := [[w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l8_0 : LevelN true n52_T 8 n52_d8_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0,0x62d400000000000,0x2ce4488e0f709a1,0x9c22f63d4d4]) n52_cfg (LevelN_nil true n52_T 7) rfl rfl (by decide +kernel)
def n52_d8 : List (List Nat) := n52_d8_0
theorem n52_l8 : LevelN true n52_T 8 n52_d8 := n52_l8_0
def n52_x8 := toC16 n52_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len8 : 1 = n52_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 9 :=
  lowSearch n52_B n52_l8 (by decide +kernel)

def n53_T : Nat := 0x3efc3efc3efc3efc
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n53_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n53_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n53_B n34_B n34_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n53_QM : List Nat := [1,2,0x100,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d5_0 : List (List Nat) := [[w125,w151,w185,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x58d0000001000040,0x2492496]) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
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

def n54_T : Nat := 0xff8fff00ff8fff0
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n54_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n54_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n37_B n37_L (by decide +kernel)
def n54_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,24,25,26,27],[0,1,2,3,16,17,18,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n54_QM : List Nat := [1,2,4,8,0x10000,0x20000,0x40000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 9 9 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d6_0 : List (List Nat) := [[w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x100000001000,0x30020000000010,0x7652000000004000,0x222222228]) n54_cfg (LevelN_nil true n54_T 5) rfl rfl (by decide +kernel)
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

def n63_T : Nat := 0x8f0f8f008f0f8f0
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n63_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n63_B n20_B n20_L (by decide +kernel)
def n63_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n63_s0
  · exact n63_s1
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,1,3)]),(0,[(2,1,3)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[4,5,6,7,11,12,13,14,15,20,21,22,23,27],[0,1,2,3,8,9,10,16,17,18,19,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def n63_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d5_0 : List (List Nat) := [[w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x13612d1200000]) n63_cfg (LevelN_nil true n63_T 4) rfl rfl (by decide +kernel)
def n63_d5 : List (List Nat) := n63_d5_0
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := n63_l5_0
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 1 = n63_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 6 :=
  lowSearch n63_B n63_l5 (by decide +kernel)

def n76_T : Nat := 0x7ffc6e4c6e4c6e4c
def n76_R : List Nat := [0,1,2,3,4,5]
def n76_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,1,9),(4,36,52),(5,20,52)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0x3333333333333333,5,[3,4,5,2,0],false) :=
  mkSlice (w := 0) n76_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xf0f0f0f0f0f0f0f0,7,[4,5,3,1,0],false) :=
  mkSlice (w := 4) n76_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s2 : SliceProp true n76_R n76_T (0xff00ff00ff00ff,5,[4,5,1,2,0],false) :=
  mkSlice (w := 0) n76_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s3 : SliceProp true n76_R n76_T (0xff00ff00ff00ff00,6,[4,5,0,1,2],false) :=
  mkSlice (w := 8) n76_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s4 : SliceProp true n76_R n76_T (0xffff,5,[3,1,0,2],false) :=
  mkSlice (w := 0) n76_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s5 : SliceProp true n76_R n76_T (0xa5a5a5a5a5a5a5a5,9,[4,5,3,1,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n76_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s6 : SliceProp true n76_R n76_T (0xa0a0a0a0a0a0a0a0,4,[4,5,3,1],false) :=
  mkSlice (w := 5) n76_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s7 : SliceProp true n76_R n76_T (0xaa55aa55aa55aa55,7,[4,5,0,1,2],false) :=
  mkEqSlice (src := 0) (dst := 3) n76_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s8 : SliceProp true n76_R n76_T (0xaa00aa00aa00aa,4,[4,5,1,2],false) :=
  mkSlice (w := 1) n76_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s9 : SliceProp true n76_R n76_T (0xaaaa,3,[3,1,2],false) :=
  mkSlice (w := 1) n76_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s10 : SliceProp true n76_R n76_T (0xaaaa0000aaaa0000,6,[5,3,1,2],false) :=
  mkSlice (w := 17) n76_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s11 : SliceProp true n76_R n76_T (0xaaaaaaaa00000000,6,[4,3,1,2],false) :=
  mkSlice (w := 33) n76_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s12 : SliceProp true n76_R n76_T (0xcc33cc33cc33cc33,6,[4,5,1,2,0],false) :=
  mkEqSlice (src := 1) (dst := 3) n76_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s13 : SliceProp true n76_R n76_T (0x3333000033330000,4,[3,5,2,0],false) :=
  mkSlice (w := 16) n76_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s14 : SliceProp true n76_R n76_T (0x3333333300000000,4,[3,4,2,0],false) :=
  mkSlice (w := 32) n76_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s15 : SliceProp true n76_R n76_T (0xf000f000f000f000,5,[4,5,0,1],false) :=
  mkSlice (w := 12) n76_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s16 : SliceProp true n76_R n76_T (0xf0f0,4,[3,1,0],false) :=
  mkSlice (w := 4) n76_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s17 : SliceProp true n76_R n76_T (0xf0f00000f0f00000,6,[5,3,1,0],false) :=
  mkSlice (w := 20) n76_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s18 : SliceProp true n76_R n76_T (0xf0f0f0f000000000,6,[4,3,1,0],false) :=
  mkSlice (w := 36) n76_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s19 : SliceProp true n76_R n76_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n76_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s20 : SliceProp true n76_R n76_T (0xff000000ff0000,4,[5,1,2,0],false) :=
  mkSlice (w := 16) n76_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s21 : SliceProp true n76_R n76_T (0xff000000ff000000,5,[5,0,1,2],false) :=
  mkSlice (w := 24) n76_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s22 : SliceProp true n76_R n76_T (0xff00ff00000000,4,[4,1,2,0],false) :=
  mkSlice (w := 32) n76_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s23 : SliceProp true n76_R n76_T (0xff00ff0000000000,5,[4,0,1,2],false) :=
  mkSlice (w := 40) n76_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s24 : SliceProp true n76_R n76_T (0xffff0000,5,[3,1,0,2],false) :=
  mkSlice (w := 16) n76_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s25 : SliceProp true n76_R n76_T (0xffff00000000,5,[3,1,0,2],false) :=
  mkSlice (w := 32) n76_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s26 : SliceProp true n76_R n76_T (0xffff000000000000,6,[1,2,3,0],false) :=
  mkSlice (w := 48) n76_B n45_B n45_L (by decide +kernel)
def n76_Z : List SliceD := [(0x3333333333333333,5,[3,4,5,2,0],false),(0xf0f0f0f0f0f0f0f0,7,[4,5,3,1,0],false),(0xff00ff00ff00ff,5,[4,5,1,2,0],false),(0xff00ff00ff00ff00,6,[4,5,0,1,2],false),(0xffff,5,[3,1,0,2],false),(0xa5a5a5a5a5a5a5a5,9,[4,5,3,1,0],false),(0xa0a0a0a0a0a0a0a0,4,[4,5,3,1],false),(0xaa55aa55aa55aa55,7,[4,5,0,1,2],false),(0xaa00aa00aa00aa,4,[4,5,1,2],false),(0xaaaa,3,[3,1,2],false),(0xaaaa0000aaaa0000,6,[5,3,1,2],false),(0xaaaaaaaa00000000,6,[4,3,1,2],false),(0xcc33cc33cc33cc33,6,[4,5,1,2,0],false),(0x3333000033330000,4,[3,5,2,0],false),(0x3333333300000000,4,[3,4,2,0],false),(0xf000f000f000f000,5,[4,5,0,1],false),(0xf0f0,4,[3,1,0],false),(0xf0f00000f0f00000,6,[5,3,1,0],false),(0xf0f0f0f000000000,6,[4,3,1,0],false),(0xff00,4,[0,1,2],false),(0xff000000ff0000,4,[5,1,2,0],false),(0xff000000ff000000,5,[5,0,1,2],false),(0xff00ff00000000,4,[4,1,2,0],false),(0xff00ff0000000000,5,[4,0,1,2],false),(0xffff0000,5,[3,1,0,2],false),(0xffff00000000,5,[3,1,0,2],false),(0xffff000000000000,6,[1,2,3,0],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n76_s0
  · exact n76_s1
  · exact n76_s2
  · exact n76_s3
  · exact n76_s4
  · exact n76_s5
  · exact n76_s6
  · exact n76_s7
  · exact n76_s8
  · exact n76_s9
  · exact n76_s10
  · exact n76_s11
  · exact n76_s12
  · exact n76_s13
  · exact n76_s14
  · exact n76_s15
  · exact n76_s16
  · exact n76_s17
  · exact n76_s18
  · exact n76_s19
  · exact n76_s20
  · exact n76_s21
  · exact n76_s22
  · exact n76_s23
  · exact n76_s24
  · exact n76_s25
  · exact n76_s26
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(13,[]),(14,[]),(3,[(0,0,1)]),(0,[]),(6,[]),(26,[(3,0,3)]),(2,[]),(8,[]),(9,[]),(15,[]),(3,[]),(20,[]),(22,[]),(4,[]),(26,[]),(10,[]),(21,[]),(23,[]),(5,[(0,3,4)]),(5,[(3,3,4)]),(5,[(0,2,3)]),(5,[(2,2,3)]),(5,[(0,0,1)]),(10,[(1,1,2)]),(26,[(0,0,3)]),(5,[(3,3,4),(0,0,1)]),(6,[(0,0,1)]),(5,[(0,2,3),(2,4,5)]),(8,[(0,0,1)]),(2,[(0,0,1)]),(26,[(0,0,2),(0,3,4)]),(5,[(0,3,4),(1,2,4)]),(1,[(0,3,4),(0,2,4)]),(17,[(0,2,3),(0,1,3)]),(1,[(0,3,4),(0,0,1)]),(5,[(2,2,3),(2,4,5)]),(15,[(0,0,1)]),(26,[(0,0,3),(2,2,4)]),(7,[(2,2,3),(0,0,1)]),(5,[(0,2,4),(0,3,4)]),(5,[(0,2,4),(3,3,4)]),(11,[(1,1,2)]),(3,[(0,0,1),(3,2,5)]),(3,[(2,0,2)]),(11,[]),(26,[(0,0,1),(0,3,4)]),(26,[(0,0,3),(2,1,4)]),(26,[(0,2,3)]),(3,[(0,0,1),(1,2,5)]),(1,[(0,3,4)]),(5,[(0,3,4),(0,2,4)]),(5,[(3,2,4),(0,3,4)]),(5,[(0,0,1),(0,3,4)]),(5,[(0,0,1),(3,3,4)]),(26,[(2,0,3)]),(7,[(0,0,1),(2,2,3)]),(5,[(0,3,4),(3,3,4)]),(5,[(3,3,4),(0,3,4)]),(5,[(0,3,4),(0,0,1)]),(7,[(0,2,3)]),(7,[(0,0,1),(0,2,3)]),(5,[(2,2,3),(0,4,5)]),(26,[(0,1,3)]),(7,[(0,2,3),(0,0,1)]),(5,[(3,3,4),(2,2,5)]),(1,[(3,3,4)]),(10,[(3,1,2)]),(1,[(3,3,4),(0,0,1)]),(5,[(3,2,4),(3,3,4)]),(21,[(2,2,3),(2,1,4)]),(10,[(1,0,2)]),(26,[(1,0,3)]),(4,[(2,1,3),(2,2,4)]),(5,[]),(5,[(0,2,4),(1,3,5)]),(5,[(1,2,3),(0,4,5)]),(5,[(1,2,3),(2,4,5)]),(5,[(3,2,3),(2,4,5)]),(26,[(0,2,3),(2,0,4)]),(5,[(0,2,4)]),(10,[(3,1,3)]),(11,[(3,1,3)]),(5,[(3,2,4),(0,2,4)]),(5,[(3,2,4)]),(19,[]),(15,[(0,0,1),(3,2,4)]),(15,[(0,0,1),(1,2,4)]),(19,[(0,0,2)]),(15,[(2,0,2)]),(25,[]),(5,[(0,2,4),(2,0,5)]),(10,[(2,0,1)]),(16,[]),(4,[(2,0,1)]),(5,[(0,3,4),(3,2,4)]),(1,[(0,2,4)]),(26,[(0,0,1)]),(1,[(0,2,4),(0,0,1)]),(26,[(3,0,1)]),(5,[(3,3,4),(0,2,4)]),(26,[(3,0,1),(2,3,4)]),(3,[(0,2,4),(0,0,1)]),(26,[(3,0,1),(0,1,3)]),(4,[(1,0,1)]),(5,[(2,2,3),(3,2,4)]),(5,[(2,2,3),(0,2,4)]),(26,[(3,0,2),(0,2,3)]),(5,[(0,0,1),(0,2,4)]),(5,[(0,0,1),(3,2,4)]),(17,[(0,1,3),(1,0,4)]),(5,[(0,2,4),(0,0,1)]),(16,[(0,0,2)]),(10,[(1,0,1)]),(10,[(0,2,3)]),(11,[(0,2,3)]),(1,[]),(3,[(0,3,4)]),(3,[(0,3,4),(0,0,1)]),(4,[(0,1,3)]),(3,[(2,3,4)]),(3,[(0,0,1),(2,3,4)]),(21,[(0,2,3)]),(23,[(0,2,3)]),(3,[(0,0,1),(0,3,4)]),(17,[]),(18,[]),(1,[(0,0,1)]),(4,[(2,1,3)]),(19,[(0,1,2)]),(10,[(3,2,3)]),(11,[(3,2,3)]),(10,[(0,1,2)]),(11,[(0,1,2)]),(17,[(0,1,2)]),(18,[(0,1,2)]),(5,[(0,2,3),(0,4,5)]),(15,[(1,1,3)]),(15,[(1,1,3),(0,0,4)]),(15,[(0,0,1),(3,3,4)]),(15,[(2,0,3)]),(3,[(0,0,1),(3,3,5)]),(5,[(0,2,3),(2,0,5)]),(3,[(2,0,3)]),(12,[]),(12,[(0,0,1)]),(5,[(0,2,3),(0,0,1)]),(26,[(0,0,2)]),(5,[(0,0,1),(2,2,3)]),(15,[(0,0,1),(1,3,4)]),(24,[]),(15,[(2,0,1)]),(26,[(1,0,2),(0,3,4)]),(5,[(0,0,1),(0,2,3)]),(10,[(2,1,2)]),(11,[(2,1,2)]),(26,[(3,0,2),(2,3,4)]),(3,[(2,3,4),(0,0,1)]),(26,[(3,0,2),(1,1,4)]),(19,[(2,1,2)]),(26,[(3,0,2),(2,1,4)]),(17,[(2,1,2)]),(18,[(2,1,2)]),(5,[(3,2,4),(2,2,3)]),(26,[(3,0,2)]),(5,[(2,2,3),(0,0,1)]),(16,[(2,0,1)]),(3,[(2,0,1)]),(26,[(0,1,2)]),(10,[(3,1,3),(1,2,4)]),(5,[(3,2,4),(1,3,5)]),(10,[(3,1,3),(2,2,4)]),(5,[(3,2,4),(0,0,1)]),(10,[(3,0,2)]),(5,[(0,0,1),(2,4,5)]),(5,[(0,0,1),(0,3,5)]),(5,[(0,0,1),(3,3,5)]),(5,[(0,0,1),(0,4,5)]),(26,[(1,0,1)]),(5,[(0,0,1),(0,2,5)]),(26,[(1,0,2)]),(3,[(0,0,1),(1,3,5)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[[],[4]],[2,3,6,9,10,11,13,14,18,19,22,25,26,27,29,30,34,35,38,41,42,43,45,46,50,51,52,53,54,55,56,57,58,59,60,61,62],[0,1,4,5,7,8,12,15,16,17,20,21,23,24,28,31,32,33,36,37,39,40,44,47,48,49,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [4,8,64,0x200,0x400,0x800,0x2000,0x4000,0x40000,0x80000,0x400000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x400000000,0x800000000,0x4000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def n76_QM : List Nat := [1,2,16,32,0x80,0x100,0x1000,0x8000,0x10000,0x20000,0x100000,0x200000,0x800000,0x1000000,0x10000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x100000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 182 182 134217727 37 27 134217728 0x1000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001000000200000040000008000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d4_0 : List (List Nat) := [[w1,w94,w151,w214,w227],[w82,w97,w178,w185,w214],[w97,w178,w185,w214,w230],[w91,w178,w185,w214,w227],[w86,w178,w185,w214,w227],[w97,w178,w185,w212,w227],[w11,w97,w178,w185,w227],[w77,w97,w185,w214,w230],[w115,w151,w185,w220,w227],[w97,w115,w185,w224,w227],[w103,w115,w151,w185,w227],[w91,w125,w209,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_0 : LevelN true n76_T 4 n76_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n76_cfg (LevelN_nil true n76_T 3) rfl rfl (by decide +kernel)
def n76_d4_1 : List (List Nat) := [[w93,w125,w151,w214,w227],[w125,w161,w209,w214,w227],[w44,w107,w209,w214,w227],[w125,w151,w162,w214,w227],[w105,w178,w185,w214,w227],[w58,w107,w178,w214,w227],[w80,w107,w151,w214,w230],[w62,w78,w115,w185,w227],[w54,w125,w209,w214,w227],[w122,w151,w163,w214,w227],[w67,w125,w138,w151,w227],[w62,w116,w138,w151,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_1 : LevelN true n76_T 4 n76_d4_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n76_cfg (LevelN_nil true n76_T 3) rfl rfl (by decide +kernel)
def n76_d4_2 : List (List Nat) := [[w125,w138,w174,w214,w227],[w78,w125,w138,w214,w227],[w9,w62,w78,w125,w227],[w78,w125,w154,w214,w227],[w116,w151,w162,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_2 : LevelN true n76_T 4 n76_d4_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n76_cfg (LevelN_nil true n76_T 3) rfl rfl (by decide +kernel)
def n76_d4 : List (List Nat) := (n76_d4_0 ++ (n76_d4_1 ++ n76_d4_2))
theorem n76_l4 : LevelN true n76_T 4 n76_d4 := (LevelN_append n76_l4_0 (LevelN_append n76_l4_1 n76_l4_2))
def n76_x4 := toC16 n76_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len4 : 29 = n76_d4.length := by decide +kernel
def n76_d5_0 : List (List Nat) := [[w40,w97,w151,w185,w214,w227],[w97,w151,w165,w185,w214,w227],[w87,w125,w151,w185,w214,w227],[w97,w115,w151,w185,w221,w227],[w97,w122,w151,w185,w214,w227],[w94,w97,w125,w151,w214,w227],[w88,w97,w115,w151,w185,w227],[w9,w88,w125,w151,w185,w227],[w94,w125,w151,w185,w214,w227],[w94,w125,w151,w214,w227],[w11,w88,w125,w151,w185,w227],[w83,w97,w178,w185,w214,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_0 : LevelN true n76_T 5 n76_d5_0 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0xb61d1b2218191803,0xb71d27]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_1 : List (List Nat) := [[w97,w115,w178,w185,w214,w227],[w97,w151,w178,w185,w214,w227],[w91,w178,w185,w214,w229,w232],[w86,w178,w185,w214,w229,w232],[w97,w178,w185,w214,w227],[w77,w97,w115,w185,w214,w227],[w82,w97,w115,w151,w185,w214],[w97,w115,w151,w185,w225,w227],[w62,w97,w115,w151,w185,w227],[w91,w115,w151,w185,w214,w227],[w86,w115,w151,w185,w214,w227],[w97,w115,w151,w185,w214,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_1 : LevelN true n76_T 5 n76_d5_1 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0xb91d1dbab91db7b8,0xb72b19bd18bcbbba,0x3222eb90322181d,0xbdb8312fba]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_2 : List (List Nat) := [[w97,w115,w151,w185,w212,w227],[w11,w97,w115,w151,w185,w227],[w97,w125,w138,w151,w214,w227],[w102,w125,w151,w185,w214,w227],[w97,w118,w151,w185,w214,w227],[w9,w91,w125,w151,w214,w227],[w125,w151,w185,w202,w214,w227],[w91,w125,w151,w184,w214,w227],[w19,w97,w151,w185,w214,w227],[w97,w125,w185,w209,w214,w227],[w125,w151,w185,w214,w220,w227],[w6,w97,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_2 : LevelN true n76_T 5 n76_d5_2 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0xbc03c0bf19bbbe03,0x2e0f0f1e19031e19,0x1ebec109c1]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_3 : List (List Nat) := [[w97,w125,w185,w214,w224,w227],[w103,w125,w151,w185,w214,w227],[w97,w116,w151,w185,w214,w227],[w37,w125,w151,w161,w214,w227],[w44,w107,w151,w161,w214,w227],[w44,w101,w151,w185,w214,w227],[w44,w125,w151,w163,w214,w227],[w44,w125,w151,w168,w185,w214],[w40,w125,w151,w185,w218,w227],[w125,w151,w163,w185,w214,w227],[w125,w151,w163,w214,w227],[w40,w107,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_3 : LevelN true n76_T 5 n76_d5_3 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0x380309c01bc21bbf,0x3f1b3d00000930]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_4 : List (List Nat) := [[w11,w40,w125,w151,w185,w227],[w44,w122,w151,w185,w214,w227],[w125,w151,w165,w185,w225,w227],[w107,w151,w165,w185,w214,w227],[w39,w125,w151,w185,w214,w227],[w44,w68,w125,w151,w185,w214],[w44,w125,w138,w151,w214,w227],[w51,w125,w151,w185,w214,w227],[w42,w125,w151,w185,w214,w227],[w9,w125,w151,w161,w214,w227],[w9,w44,w107,w151,w214,w227],[w44,w98,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_4 : LevelN true n76_T 5 n76_d5_4 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 128 9 [0x1e123cf1b80f400f,0x64046]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_5 : List (List Nat) := [[w125,w151,w185,w190,w214,w227],[w13,w125,w151,w185,w214,w227],[w125,w151,w161,w184,w214,w227],[w44,w107,w151,w184,w214,w227],[w44,w125,w185,w209,w214,w227],[w23,w44,w125,w185,w214,w227],[w125,w151,w185,w214,w217,w227],[w4,w125,w151,w185,w214,w227],[w44,w125,w185,w214,w224,w227],[w8,w44,w125,w185,w214,w227],[w52,w125,w151,w185,w214,w227],[w41,w125,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_5 : LevelN true n76_T 5 n76_d5_5 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0xc3c43f490fc31b0f,0xc51b031b1e1ec41b,30]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_6 : List (List Nat) := [[w44,w116,w151,w185,w214,w227],[w82,w125,w151,w178,w185,w214],[w125,w151,w178,w185,w214,w230],[w122,w151,w178,w185,w214,w227],[w125,w133,w178,w185,w214,w227],[w105,w178,w185,w214,w229,w232],[w58,w107,w178,w214,w229,w232],[w58,w125,w178,w185,w214,w227],[w107,w151,w178,w185,w214,w227],[w125,w151,w170,w185,w214,w227],[w35,w125,w151,w185,w214,w227],[w125,w151,w178,w185,w212,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_6 : LevelN true n76_T 5 n76_d5_6 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0x31b82b1e2bb73000,0xc71ec6c7c6b9181d,0x3bb1e03c7b9]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_7 : List (List Nat) := [[w11,w125,w151,w178,w185,w227],[w77,w82,w125,w151,w185,w214],[w77,w125,w151,w185,w214,w230],[w58,w77,w125,w185,w214,w227],[w125,w127,w151,w185,w214,w227],[w80,w82,w125,w151,w185,w214],[w80,w125,w151,w185,w214,w230],[w80,w107,w115,w151,w214,w227],[w82,w107,w115,w151,w185,w214],[w62,w82,w125,w151,w185],[w125,w151,w172,w185,w214,w227],[w80,w125,w133,w151,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_7 : LevelN true n76_T 5 n76_d5_7 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0xbd1e1d1e2b0f03bc,0x2b57c81bc81e1d1e,0x35e1d1e1e2b1e58,30]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_8 : List (List Nat) := [[w125,w130,w151,w185,w214,w227],[w105,w115,w151,w185,w214,w227],[w58,w107,w115,w151,w214,w227],[w115,w125,w151,w185,w225,w230],[w62,w80,w125,w151,w185,w227],[w62,w107,w115,w151,w185,w227],[w107,w115,w151,w185,w214,w230],[w115,w125,w151,w185,w224,w227],[w115,w125,w151,w155,w185,w227],[w125,w133,w138,w151,w214,w227],[w9,w73,w125,w133,w151,w227],[w125,w138,w151,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_8 : LevelN true n76_T 5 n76_d5_8 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0x2b67c7661d65c603,0xc85731c91b1b1b1d,0x1b1bbf6e]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_9 : List (List Nat) := [[w9,w62,w125,w133,w151,w227],[w125,w133,w151,w154,w214,w227],[w9,w54,w125,w151,w214,w227],[w54,w125,w151,w184,w214,w227],[w125,w133,w151,w209,w214,w227],[w125,w133,w209,w214,w227],[w37,w105,w151,w185,w214,w227],[w58,w105,w107,w151,w214,w227],[w58,w125,w138,w151,w214,w227],[w50,w125,w151,w185,w225,w227],[w38,w125,w151,w185,w214,w227],[w50,w107,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_9 : LevelN true n76_T 5 n76_d5_9 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0x5dcac180ca0f7979,0x76000080]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_10 : List (List Nat) := [[w60,w62,w125,w151,w185,w227],[w60,w68,w125,w151,w185,w214],[w60,w125,w151,w185,w214,w231],[w104,w125,w151,w185,w214,w227],[w60,w107,w125,w151,w214,w227],[w62,w68,w125,w151,w185],[w122,w151,w163,w214,w229,w232],[w40,w122,w151,w185,w214,w227],[w92,w125,w151,w185,w214,w227],[w11,w101,w125,w151,w185,w227],[w67,w125,w138,w151,w229,w232],[w9,w62,w125,w138,w151,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_10 : LevelN true n76_T 5 n76_d5_10 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0x1d1e1e001e00090f,0x355983dcb25cb5e,0x1bcccc1d]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_11 : List (List Nat) := [[w11,w62,w125,w138,w151,w227],[w53,w125,w151,w185,w214,w227],[w107,w125,w138,w151,w214,w227],[w53,w125,w138,w151,w214,w227],[w125,w138,w151,w154,w214,w227],[w92,w125,w138,w151,w214,w227],[w62,w67,w125,w151,w185,w227],[w62,w118,w125,w151,w185,w227],[w9,w62,w107,w125,w151,w227],[w62,w70,w125,w151,w185,w227],[w62,w116,w125,w151,w185,w227],[w62,w116,w151,w185,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_11 : LevelN true n76_T 5 n76_d5_11 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0xa0cfce1e090f1ecd,0x1b5e1b5ecccf7681,0x3031d1e002503d0,0x5e6b5e1dcd25]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_12 : List (List Nat) := [[w99,w125,w151,w185,w214,w227],[w107,w125,w151,w154,w214,w227],[w48,w125,w151,w185,w214,w227],[w125,w137,w151,w214,w227],[w125,w131,w151,w185,w227],[w107,w125,w151,w209,w214,w227],[w114,w125,w151,w185,w214,w227],[w111,w125,w151,w185,w214,w227],[w125,w151,w185,w192,w227],[w121,w125,w151,w185,w214,w227],[w119,w125,w151,w185,w214,w227],[w96,w116,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_12 : LevelN true n76_T 5 n76_d5_12 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0xc4c15e1d00a9d103,0x93038031e1e]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5_13 : List (List Nat) := [[w41,w116,w151,w185,w214,w227],[w100,w125,w151,w185,w214,w227],[w125,w136,w151,w155,w214,w227],[w125,w136,w151,w214,w227],[w49,w125,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_13 : LevelN true n76_T 5 n76_d5_13 :=
  levelStep_fast (nl := 29) (nx := n76_x4) (hintWords 256 8 [0x257c1b0930d225]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5 : List (List Nat) := (((n76_d5_0 ++ (n76_d5_1 ++ n76_d5_2)) ++ ((n76_d5_3 ++ n76_d5_4) ++ (n76_d5_5 ++ n76_d5_6))) ++ ((n76_d5_7 ++ (n76_d5_8 ++ n76_d5_9)) ++ ((n76_d5_10 ++ n76_d5_11) ++ (n76_d5_12 ++ n76_d5_13))))
theorem n76_l5 : LevelN true n76_T 5 n76_d5 := (LevelN_append (LevelN_append (LevelN_append n76_l5_0 (LevelN_append n76_l5_1 n76_l5_2)) (LevelN_append (LevelN_append n76_l5_3 n76_l5_4) (LevelN_append n76_l5_5 n76_l5_6))) (LevelN_append (LevelN_append n76_l5_7 (LevelN_append n76_l5_8 n76_l5_9)) (LevelN_append (LevelN_append n76_l5_10 n76_l5_11) (LevelN_append n76_l5_12 n76_l5_13))))
def n76_x5 := toC16 n76_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len5 : 161 = n76_d5.length := by decide +kernel
def n76_d6_0 : List (List Nat) := [[w40,w97,w151,w185,w214,w229,w232],[w97,w151,w165,w185,w214,w229,w232],[w44,w97,w151,w185,w214,w227],[w86,w97,w125,w151,w185,w214,w227],[w95,w125,w151,w185,w214,w227],[w97,w115,w151,w185,w221,w229,w232],[w97,w122,w151,w185,w214,w229,w232],[w97,w125,w151,w185,w214,w221,w227],[w94,w97,w125,w151,w214,w229,w232],[w88,w97,w115,w151,w185,w229,w232],[w88,w97,w125,w151,w185,w214,w227],[w9,w88,w125,w151,w185,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_0 : LevelN true n76_T 6 n76_d6_0 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 256 8 [0x10030006b7b6180b,0x1919b7b600,0x1d0000001a1b1a,0x1e00b8001b0000,0x1d0e0900000f0f00,0xba18b900001f,0x3bc21bb10bab91e,0x5bc0000bb2310b6,0xbd]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_1 : List (List Nat) := [[w88,w125,w151,w185,w214,w227],[w97,w115,w178,w185,w214,w229,w232],[w97,w151,w178,w185,w214,w229,w232],[w97,w178,w185,w214,w229,w232],[w77,w97,w115,w185,w214,w229,w232],[w83,w97,w115,w151,w185,w214,w232],[w97,w115,w151,w185,w225,w229,w232],[w62,w97,w115,w151,w185,w229,w232],[w97,w115,w151,w185,w214,w227],[w58,w97,w125,w151,w185,w214,w227],[w97,w125,w151,w185,w214,w225,w227],[w97,w125,w138,w151,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_1 : LevelN true n76_T 6 n76_d6_1 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x7806000e878361e,0x783c250d8783c00,0x781e1e000017ebe,0x260e8743c09,0xa98218600797a1e,0x3101008618218562,0xa8302a1506030c5,0xb190c70c06030c6,0x2e994210c32410c1,0x32c3a1d5b00c0603,0xc060bc0180d72cc,0x4020c75b31986c2,0x32992c80c86432cd,0x1b67b384422,0x4174c90c0740000,0xd0]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_2 : List (List Nat) := [[w62,w97,w125,w151,w185,w214,w227],[w97,w125,w151,w181,w185,w214,w227],[w9,w97,w125,w151,w185,w214,w227],[w90,w97,w125,w151,w185,w214,w227],[w64,w97,w125,w151,w185,w214,w227],[w97,w125,w151,w184,w185,w214,w227],[w97,w125,w151,w185,w212,w214,w227],[w11,w97,w125,w151,w185,w214,w227],[w44,w125,w151,w161,w185,w214,w227],[w44,w101,w151,w185,w214,w229,w232],[w44,w125,w151,w163,w214,w229,w232],[w44,w125,w151,w169,w185,w214,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_2 : LevelN true n76_T 6 n76_d6_2 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 256 8 [0xca0000d02310b618,0xd1001e031e002500,0xbd0325d3d2100003,0x103719000019190f,0x900d40019000019,0xd719d610090f25d5,0x101e031e00d80000,0x9db0000daced9,0x19cf090fc003dc10,0xdf04de10003bdd1b,0xe1e0]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_3 : List (List Nat) := [[w40,w125,w151,w185,w218,w229,w232],[w40,w44,w125,w151,w185,w214,w227],[w40,w125,w151,w185,w214,w227],[w44,w125,w151,w185,w214,w218,w227],[w44,w122,w151,w185,w214,w229,w232],[w3,w44,w125,w151,w185,w214,w227],[w44,w125,w151,w165,w185,w214,w227],[w125,w151,w165,w185,w225,w229,w232],[w125,w151,w165,w185,w214,w227],[w44,w125,w133,w151,w185,w214,w227],[w44,w69,w125,w151,w185,w214,w232],[w44,w125,w142,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_3 : LevelN true n76_T 6 n76_d6_3 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 256 8 [0x6e01a18df03e23c,0x181e1d1e1ee2b6e1,0xe4e31e1e251b1e1e,0x1e1e0f0f1e1e1e1e,0xe61e1de51db60e09,0xe71ee73c041e03e2,0x3c401e03b73d031d,0xe91e1d1b001db7e8,0xe81e0010001d1e1d,0x1e1e1eea1e1b1e1e,0x43eb00001b091e0f,0xeb06]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_4 : List (List Nat) := [[w44,w125,w151,w185,w214,w225,w227],[w7,w44,w125,w151,w185,w214,w227],[w44,w125,w138,w151,w214,w229,w232],[w44,w62,w125,w151,w185,w214,w227],[w44,w125,w151,w181,w185,w214,w227],[w9,w44,w125,w151,w185,w214,w227],[w43,w44,w125,w151,w185,w214,w227],[w44,w125,w151,w167,w185,w214,w227],[w44,w125,w149,w151,w185,w214,w227],[w44,w64,w125,w151,w185,w214,w227],[w44,w125,w151,w184,w185,w214,w227],[w44,w125,w151,w185,w212,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_4 : LevelN true n76_T 6 n76_d6_4 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 256 8 [0x10e710031b1ee803,0x1e031e03031eec1d,0x1e25251eec44df10,0xff0ef25ee03ed03,0x4806090f090647f1,0xf110090f1b0f0f09,0x90ff42509f3f209,0x1e1ef9f81ef7f6f5,0xfbfa03]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_5 : List (List Nat) := [[w11,w44,w125,w151,w185,w214,w227],[w83,w125,w151,w178,w185,w214,w232],[w115,w125,w151,w178,w185,w214,w227],[w122,w151,w178,w185,w214,w229,w232],[w125,w133,w178,w185,w214,w229,w232],[w58,w125,w178,w185,w214,w229,w232],[w125,w151,w178,w185,w214,w227],[w77,w83,w125,w151,w185,w214,w232],[w77,w115,w125,w151,w185,w214,w227],[w58,w77,w125,w185,w214,w229,w232],[w77,w125,w151,w185,w214,w227],[w80,w83,w125,w151,w185,w214,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_5 : LevelN true n76_T 6 n76_d6_5 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x399fc107e825f809,0x1c58c17f8241e03,0x309ff00000783c2c,0x404301e018783a03,0x620b0403c0e04c4,0xe02030c0618cc3,0x7831060c000061b,0x6e0e1e0f416041e,0x243c000187a101b,0x1c590a848241e0f,0x3c030e80c310b,0x21a1e63c2e181e,0x6c00000000c001b,0x3000021c00,0x120007800201e,0x10d0013c9e43,0x8781c3c00]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_6 : List (List Nat) := [[w80,w115,w125,w151,w185,w214,w227],[w82,w115,w125,w151,w185,w214],[w82,w125,w151,w185,w214],[w62,w83,w125,w151,w185,w232],[w115,w125,w133,w151,w185,w214,w227],[w58,w115,w125,w151,w185,w214,w227],[w115,w125,w151,w185,w225,w227],[w62,w115,w125,w151,w185,w227],[w115,w125,w151,w185,w214,w230],[w115,w125,w151,w185,w212,w227],[w11,w115,w125,w151,w185,w227],[w125,w151,w152,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_6 : LevelN true n76_T 6 n76_d6_6 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x783c1e0d874061b,0x3c3c550f4461f10,0x783a1e04878aa1d,0x43c3c560f42c3cff,0x743b120eb203c1e,0x78aa1e2a8783c1e,0x241c090e8383a09,0x38120e04838120e,0x1703a5c0f024561e,0x743c1d2b074b81d,0x78ba562b1743c1d,0xac3d130f0acaa2b,0x300e071601c3c2b,0x7a280006032260d,0x174c315128020400,0x4583c620f00c3acb,0x4143c038b8743d08,0x6038c174c70d,0x464d003218944a00,0x944a1864954d055,0x154aa100186c3603,0x7812090d86c3c1e,0x78361e00078201e,0x78c41b0f00c3c1e,0x78001d0f0243c1e,0x783c1e8d078001e,0x743b1b0eb2a265e,0x4303d000f0743c6b,0x783c1e88078ae1e,0x743b1c0eb341c55,0x7a32310e8783c1e,0x4243a1e180783c6e,0x783c1e078783c1e,0x74e01d670783c09,0x474121d0f0783c1b,0x243c3004878361e,0x2436100d824e209,0xc3c1e0d86c131e,0x241e091839a1409,0x243a09128259e09,0x743a1d048c03a09,0x944a1d018003c1b,0x3a1b0d8943a1d,0x74aa1d048783a1b,0x61d]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_7 : List (List Nat) := [[w125,w147,w151,w185,w214,w227],[w5,w62,w125,w151,w185,w227],[w54,w125,w133,w151,w185,w214,w227],[w58,w125,w133,w151,w214,w227],[w125,w132,w151,w185,w214,w227],[w125,w133,w138,w151,w214,w229,w232],[w9,w73,w125,w133,w151,w229,w232],[w73,w125,w133,w151,w185,w214,w227],[w73,w125,w151,w185,w214,w227],[w9,w62,w125,w133,w151,w229,w232],[w62,w125,w133,w151,w185,w214,w227],[w125,w133,w151,w154,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_7 : LevelN true n76_T 6 n76_d6_7 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x743a00000743600,0x94001b00000001d,0x780000018740000,0x240000079540000,0x1d000004a0e,0xc00000f0783a1d,0xc3a1b0d874061d,0x243a1d0d894361d,0xc00250d000001b,0xee773b1d80025,0x3a1b00000001a,0x3c00128000000,0x3812000003c1e00,0xe411f0f0780000,0x6c3d20000023e76,0x78001e018003a1e,0x242250f078361e,0x743c090f03c3c00,0x783c250f0780000,0x23e2512c88f025,0x919e24400]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_8 : List (List Nat) := [[w9,w125,w133,w151,w214,w227],[w125,w133,w151,w184,w214,w227],[w58,w105,w125,w151,w185,w214,w227],[w58,w125,w138,w151,w214,w229,w232],[w57,w58,w125,w151,w185,w214,w227],[w57,w125,w151,w185,w214,w227],[w58,w125,w151,w159,w185,w214,w227],[w125,w151,w159,w185,w214,w227],[w58,w125,w142,w151,w185,w214,w227],[w58,w62,w125,w151,w185,w214,w227],[w50,w125,w151,w185,w225,w229,w232],[w50,w125,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_8 : LevelN true n76_T 6 n76_d6_8 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x48cec1e3e4863e7c,0x34cee763b1d8ec76,0x7a407c0f1e44b24,0x94ee6192b564476,0x184ee77079dcc280,0x1de4e77931dcee77,0x1dcee763b1dcc277,0x9400829406d0277,0x4a84a03951d40929,0x783a1e0d8783c25,0x783c1e908943c25,0x784a1e018243c0f,0x94001d0f0783a1b,0x7836000f0943c00,0x243c0f0f0783c25,0x174c6250f0944a1e,0x943c030f00c061e,0x18360000002572a,0x6c3c1d0d86e5800,0x3a0f0e8243c1d,0x76561e0f0765a00]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_9 : List (List Nat) := [[w60,w62,w125,w151,w185,w229,w232],[w60,w69,w125,w151,w185,w214,w232],[w60,w125,w142,w151,w185,w214,w227],[w60,w125,w151,w185,w214,w227],[w62,w69,w125,w151,w185,w232],[w62,w125,w142,w151,w185,w227],[w125,w142,w151,w185,w214,w228],[w68,w125,w142,w151,w185,w214],[w68,w125,w151,w185,w214],[w125,w142,w151,w185,w225,w227],[w125,w142,w151,w185,w214,w231],[w122,w125,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_9 : LevelN true n76_T 6 n76_d6_9 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x4c25c000006e5f2e,0x6c01310d86e592f,0xc361e000000025,0x9664090783c121e,0x1c3c1e970940000,0x666020081c0e04,0x78001e018003c01,0x4b8000000074001e,0x7401332f0000000,0x1140000000001d,0x3caa00000780087,0x3c00070240000,0x1e002a9543a00,0x22c0000000003a1d,0x7801330f0025e00,0x243a0e0e8240000,0x38120004838000e,0x3c09468781c09,0x75161d2e801d61d,0x116000f0743a1e,0x4cc3c002aa34005d,0xe56000f2351a1e,0xc0025000000003,0xaa68000000091,0x3a1d00000aa1e,0x260004a8000000,0x3c0007154001e,0x3c180000c0600,0x61e1286c3625,0x6174092a954121e,0xc4a251289430e7,0x154aa552a80c0603,0x655]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_10 : List (List Nat) := [[w40,w122,w151,w185,w214,w229,w232],[w122,w151,w185,w214,w227],[w120,w125,w151,w185,w214,w227],[w101,w125,w151,w185,w214,w227],[w62,w125,w151,w194,w214,w227],[w9,w62,w125,w138,w151,w229,w232],[w62,w125,w138,w151,w185,w214,w227],[w62,w125,w138,w151,w214,w227],[w125,w138,w151,w185,w214,w227],[w53,w125,w138,w151,w214,w229,w232],[w125,w138,w151,w154,w214,w229,w232],[w125,w138,w151,w214,w227,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_10 : LevelN true n76_T 6 n76_d6_10 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x1542455088f2680a,0x944a189ac057535,0x15406030180c4a25,0x944a2512954aa55,0x154aa550180c0603,0x154aa030180c0655,0xc06032a80caa55,0xc1b000000003,0xc061e1286c3625,0x92a954121e,0xcaa550180c4a25,0x61d000783c91,0x7436000e86c3736,0x37c3a1d07874121e,0x7a6e1d4e0743c1e,0x943c9d0f0743c1b,0x27c3c9e0f0783d21,0x943c1e0e8783a25,0x943c25128943c1e,0x784a1e0dce40b38,0x783a1e9c8780600,0x78ec1e128943c1d,0x743c810f2803c1e,0x783c910f07a721e,0x76781b9d86e6d3a,0x780003018003a25,0x3c121e0186c001e,0x7a542512c7c120f,0x205402540878ec76,0x2067d3d40835020c,0x204180c40874181d,0x78181e408301881,0x301a0c]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_11 : List (List Nat) := [[w125,w138,w151,w214,w227],[w0,w125,w138,w151,w214,w229],[w62,w125,w151,w181,w185,w227],[w62,w67,w125,w151,w185,w229,w232],[w9,w62,w125,w151,w185,w227],[w62,w125,w151,w185,w213,w227],[w12,w62,w125,w151,w185,w227],[w62,w125,w151,w185,w212,w227],[w11,w62,w125,w151,w185,w227],[w125,w151,w154,w185,w214,w227],[w125,w146,w151,w185,w214,w227],[w125,w137,w151,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_11 : LevelN true n76_T 6 n76_d6_11 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x3b03ad00ecf43b3f,0x75021e0e8743c1d,0x784a7c9f47c3aa0,0x20540a040878f87c,0x28140810f1d8ec1e,0x301a760f1d83c81,0x784a1e0f00c3d21,0x743c1e0f06c3c00,0x78061e0f0003c00,0x50007402f17a705e,0xc3c1e000028203,0x6c4a1b1280c065e,0x743c25910968539,0x443c1e0f078061e,0x3a1e0f178001e,0xc3c110f078001e,0xc00000600c0201,0xc189a06078060c,0x783a1e06178180c,0x781e1e0f0783c03,0x743c1e0f1783c00,0x1794c1e0f0003c00,0xc07430180c3ca4,0x940600005168803,0x9406039bb983c1e,0x743a5e0f1783d3a,0x3b8374654aa4bca4,0x964603018968e1b,0x4f8aa550180c4a25,0x3c001286e4225,0x24aa5504878061b,0xab005203600,0x250006c0000,0x1e000000603,0x1c09000001e55,0xaa000000c0025,0xc06524ee0c]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_12 : List (List Nat) := [[w125,w151,w156,w185,w214,w227],[w125,w143,w151,w185,w214,w227],[w125,w151,w179,w185,w214,w227],[w76,w125,w151,w185,w214,w227],[w45,w125,w151,w185,w214,w227],[w98,w125,w151,w185,w214,w227],[w98,w151,w185,w214,w227],[w125,w151,w185,w209,w214,w227],[w23,w125,w151,w185,w214,w227],[w6,w125,w151,w185,w214,w227],[w125,w151,w185,w214,w224,w227],[w8,w125,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_12 : LevelN true n76_T 6 n76_d6_12 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x24060c0d830369a,0x6e922506030180c,0x30020006094360c,0x6c001e01030121e,0x3600000000085,0x3068000025,0x24000007000001e,0x11c8e0000034000e,0x2412090003c360f,0xc3c5d0d86cba09,0x3600070243c03,0x6c00000003c001b,0x60300000ba00,0x1c00005283c00,0x381cad000381200,0x48000000,0x24361b2e8000c1b,0x2436090f00c121e,0x24aa092e8000009,0x1209048181209,0x24361b2e8001e09,0x2436000f00c121e,0x24ba09788243209,0x24125504954125d,0x2432090c8241209,0x154125504974125d,0x174ba09048241209,0x24aa552a954ba5d,0x154aa552a8241c0e,0x381c09048381c09,0x6e985da5bd9ae09,0x174bb272ec9836f3,0x3c12092a9541209,0x78ba000786c1eb2,0x6c000e048780603,0xa68003600,0xc06000003c001b,0x380000a70780000,0x1ee00070240000,0x24000000154005d,0x17400f90e8003c1e,0x783a1b0f074361b,0x1743ad90e8243609,0x74aa1d048783c1d,0x3e4374f2ac75f4da,0x783c1e0f174ba1b,0x38365d0d9741209,0x2d56a000f00c3cb4,0x3600048001c09,0x174001b000000150,0x3c3c000000c0000,0x1f600048001c00,0x24001e00000005d]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6_13 : List (List Nat) := [[w116,w125,w151,w185,w214,w227],[w116,w151,w185,w214,w227],[w125,w151,w155,w185,w214,w227],[w125,w144,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_13 : LevelN true n76_T 6 n76_d6_13 :=
  levelStep_fast (nl := 161) (nx := n76_x5) (hintWords 512 7 [0x9400fd048001209,0x7806090f024361b,0x3812090486c3a1e,0x94122504bf812dc,0x741209018240609,0x51006090e8246009,0x94135204d441230,0x240609018244a09,0x941c09048c01209,0xc0603018944a25,0x241c30070268a03,0x3812030180c060e,0x54c120301824120e,0x2412038f06dfa1b,0x55012090180c4a25,0x944a1b1286eaa25,0x1c090f00c0600,0xab06c001e,0xc0000128003600,0x3800000f0000003,0x25070240000,0x603,9]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6 : List (List Nat) := (((n76_d6_0 ++ (n76_d6_1 ++ n76_d6_2)) ++ ((n76_d6_3 ++ n76_d6_4) ++ (n76_d6_5 ++ n76_d6_6))) ++ ((n76_d6_7 ++ (n76_d6_8 ++ n76_d6_9)) ++ ((n76_d6_10 ++ n76_d6_11) ++ (n76_d6_12 ++ n76_d6_13))))
theorem n76_l6 : LevelN true n76_T 6 n76_d6 := (LevelN_append (LevelN_append (LevelN_append n76_l6_0 (LevelN_append n76_l6_1 n76_l6_2)) (LevelN_append (LevelN_append n76_l6_3 n76_l6_4) (LevelN_append n76_l6_5 n76_l6_6))) (LevelN_append (LevelN_append n76_l6_7 (LevelN_append n76_l6_8 n76_l6_9)) (LevelN_append (LevelN_append n76_l6_10 n76_l6_11) (LevelN_append n76_l6_12 n76_l6_13))))
def n76_x6 := toC16 n76_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len6 : 160 = n76_d6.length := by decide +kernel
def n76_d7_0 : List (List Nat) := [[w44,w97,w151,w185,w214,w229,w232],[w86,w97,w125,w151,w185,w214,w229,w232],[w95,w125,w151,w185,w214,w229,w232],[w97,w125,w151,w185,w214,w221,w229,w232],[w88,w97,w125,w151,w185,w214,w229,w232],[w88,w125,w151,w185,w214,w229,w232],[w97,w115,w151,w185,w214,w229,w232],[w58,w97,w125,w151,w185,w214,w229,w232],[w97,w125,w151,w185,w214,w225,w229,w232],[w62,w97,w125,w151,w185,w214,w229,w232],[w97,w125,w151,w181,w185,w214,w229,w232],[w9,w97,w125,w151,w185,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_0 : LevelN true n76_T 7 n76_d7_0 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x2dd6c040802c0806,0x2e004010a0100804,0x2e408040a0140201,0x100a04020101004,0x4402040201c081c,0x80804070040804,0x10080e010100812,0x10080100ae80401,0x2d816bd082f17607,0x3017e04022f84010,0x1c16040401c0a07,0x1c0e0a0281c0e04,0x1c0207020104824,0x200e0d038080e0c,0x1c18076081c0804,0x2f0180c61034180d,0xa010085b02c160b,0x31186bf0582d7629,0x31c2010083196cc5,0x40422164b22ce2d,0x41942d080b45a10,0x1008cb020100a10,0x6198105e3203008,0x3240804668c820b6,0x1c16070202808ce,0xcc20040589008cf,0xd06082c1434]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_1 : List (List Nat) := [[w97,w125,w151,w185,w214,w227],[w44,w125,w151,w161,w185,w214,w229,w232],[w40,w44,w125,w151,w185,w214,w229,w232],[w40,w125,w151,w185,w214,w229,w232],[w44,w125,w151,w185,w214,w218,w229,w232],[w3,w44,w125,w151,w185,w214,w229,w232],[w44,w125,w151,w165,w185,w214,w229,w232],[w125,w151,w165,w185,w214,w229,w232],[w44,w125,w133,w151,w185,w214,w229,w232],[w44,w125,w142,w151,w185,w214,w229,w232],[w44,w125,w151,w185,w214,w225,w229,w232],[w7,w44,w125,w151,w185,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_1 : LevelN true n76_T 7 n76_d7_1 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x2010000417010,0xd97225000946a35,0x300060001af57400,0x3c000f0c83800c2,0x2e02010080401cd1,0x402010080402000,0x6420100804020ca,0x4600080643219,0x6400ce0033000cb,0x34c46d011b3da400,0x35432196a08c3219,0x35874100204c7205,0x3640cd80a061ae0b,0x1db6076d2daf206,0x280a07038600e08,0x1c0e07120900e07,0x381807038440207,0x340e07090080e07,0x300e081f0216c0e,0x3018dc068301a07,0x21bc076e81c16da,0xf00e0b5bb7c780b,0x1c1005020216ee0,0x1020040401c1041,0x700e050381dc207,0x1c18070081c0e07,0x31c40d060340e02,0x1886e3020100a0c,0x1dc20b72e100ce4,0x21cc106f0401605,0xe7]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_2 : List (List Nat) := [[w44,w62,w125,w151,w185,w214,w229,w232],[w44,w125,w151,w181,w185,w214,w229,w232],[w9,w44,w125,w151,w185,w214,w229,w232],[w44,w125,w151,w185,w214,w227],[w115,w125,w151,w178,w185,w214,w229,w232],[w125,w151,w178,w185,w214,w229,w232],[w77,w115,w125,w151,w185,w214,w229,w232],[w77,w125,w151,w185,w214,w229,w232],[w80,w115,w125,w151,w185,w214,w229,w232],[w83,w115,w125,w151,w185,w214,w232],[w83,w125,w151,w185,w214,w232],[w115,w125,w133,w151,w185,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_2 : LevelN true n76_T 7 n76_d7_2 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x400e0b0382c1607,0x28140774ba084d7,0x287c0b0e02dd407,0x4020b8083ac8a34,0xd84a361b0d82010,0xdbadc6d8d5ac25,0x181cec7138006df,0x2e0200e7683c0c0f,0x682010080402010,0x402010080402010,0x111c610030182010,0x3b9d2e7733943444,0x111d644753bc0c06,0x180cf1220180cf0,0xa9e6180201c0ef2,0x1c16070402d8793,0x2c301862b1030f4,0x12c30040581416f5,0x1c0ef77b01c0e18,0x101607268140a4c,0x81209008041207,0x60542a0c0601202,0x2016180c061f02a,0x9f201038100e0b,0x100a047d01d8d99,0x138080502010080b,0x400e040202c0804,0x100404008100204,0x1008fb0210c0802,0x402fc010040e04,0x1c0e07028201605,0x3f80e53ce949fa51,0x34180c038440e0c,0x3cc0e080383018ff,0x1dfa072c81df207,0x1c0e5a0681c0e07,0x20105b0431c1c0d,0x1caa072a81c0e07,0x241808040241a07,0x30120c04830120c,0x381c09038301807,0x401c0c070341900,0x20b208080202008,0x341009038201007,0xb00e5d2c964ba08,0x341a098081c5855,0x341207160b00e09,0x101a070681c120d,0x17c14047b0100e4c,0x2c10282e808ba01,0x408c007]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_3 : List (List Nat) := [[w58,w115,w125,w151,w185,w214,w229,w232],[w115,w125,w151,w185,w225,w229,w232],[w62,w115,w125,w151,w185,w229,w232],[w115,w125,w151,w185,w214,w227],[w125,w151,w152,w185,w214,w229,w232],[w125,w147,w151,w185,w214,w229,w232],[w5,w62,w125,w151,w185,w229,w232],[w5,w125,w151,w185,w214,w227],[w54,w125,w133,w151,w185,w214,w229,w232],[w58,w125,w133,w151,w214,w229,w232],[w125,w132,w151,w185,w214,w229,w232],[w73,w125,w133,w151,w185,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_3 : LevelN true n76_T 7 n76_d7_3 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x2c5008039349c07,0x174c65d31bedee07,0x2808040582e0664,0x1a0aa113402c860a,0x320aa682a848d055,0x2c0a05058281418,0x2412050281c0e10,0x442304090441209,0x140e04038400e07,0x1800a070581c0e07,0x1c1a070601c0e07,0x1a40e040381c0808,0x1c0f010601c0e07,0x20d40864e841a07,0xc3a0c064141a0c,0x3703cf87a2e83c03,0x784a2536079f8fa,0x7820100f1b5fc25,0x3c3c0f07c18600e,0x75941080039fe55,0x943a6f080403a10,0xc3a0308074201d,0xc060300e954201e,0xc3d0312896041d,0xc06055828780704,0x1883c033100c3c55,0xe0e1e2a8c04a55,0x14100804420061e,0x20140a0402c0807,0x140808028141408,0x241001040240e08,0x2c100b040200408,0x14081108c242411,0x101008040100808,0x10080a020140804,0x100807020101608,0x101c01020102201,0x380404020480404,0x4080404010080a,0x1c1008008061402,0x201608058100807,0x20160802814100b,0x201208040141405,0x742211858482209,0xe121d0180c2003,0x943a0301c283a03,0xc061d128740603,0x7406032a8740603,0x744a1d08074200e,0x74061d018743a25,0x943a550e9540610,0xc06030e8944a25,0x74aa552a956161d,0x154aa250e80c0603,0xc3a032a874aa55,0x2a1814020100a03,0x4ea75020281604,0x100814020080401,0x14080100c340401,0x101404020100808,0x100811008100807,0x102402020101c01,0x1c0e04020380404,0x1d4160100c380401,0x11188010090f]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_4 : List (List Nat) := [[w73,w125,w151,w185,w214,w229,w232],[w62,w125,w133,w151,w185,w214,w229,w232],[w9,w125,w133,w151,w214,w229,w232],[w125,w133,w151,w185,w214,w227],[w58,w105,w125,w151,w185,w214,w229,w232],[w57,w58,w125,w151,w185,w214,w229,w232],[w57,w125,w151,w185,w214,w229,w232],[w58,w125,w151,w159,w185,w214,w229,w232],[w125,w151,w159,w185,w214,w229,w232],[w58,w125,w142,w151,w185,w214,w229,w232],[w58,w62,w125,w151,w185,w214,w229,w232],[w58,w125,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_4 : LevelN true n76_T 7 n76_d7_4 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x1c16040401c0a07,0x280e070281c0e04,0x300e01038100824,0x1010070681c0407,0x300e070501c0e04,0x301912068301a07,0x45226040243c140a,0x454ea073a8921e75,0x1d4ee753a9d4ea75,0x1d40e78051146877,0x458f67a899d40f10,0x43020721a800f47a,0x1c672000400036,0x944b02390944a3b,0x94007230984ba72,0x961c001b434fe25,0x3801128880c0003,0x941c5d078001e61,0x21a7f128004a7f,0x1740061004500025,0x1744b16129fc4a25,0x94ba7f129844b17,0x2808821c8144a61,0x1c15190502e303a,0x280e08038140f1a,0x40e07038901407,0x301a070101c1807,0x280e0b06032360d,0x200e07040140f1c,0x100e0a038101404,0x40e07038280e05,0x1c1a070101c1807,0x28180c8e834180a,0x2c0f1e2e98cba63,0x47e320a0382c0e0b,0x4602082082086c36,0xd61a7f128944a35,0x470062501896371a,0x3cc60f31838bb1d,0x69041a4132c1c5d,0x9606820d0944a1a,0x1fd0463319750425,0x4784a7f128944b0d,0x174c6632ec7c4a25,0x18c4a5d128944a25,0x2531894ba25]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_5 : List (List Nat) := [[w50,w125,w151,w185,w214,w229,w232],[w60,w125,w142,w151,w185,w214,w229,w232],[w60,w125,w151,w185,w214,w229,w232],[w62,w125,w142,w151,w185,w229,w232],[w125,w142,w151,w185,w214,w229,w233],[w69,w125,w142,w151,w185,w214,w232],[w69,w125,w151,w185,w214,w232],[w125,w142,w151,w185,w225,w229,w232],[w125,w142,w151,w185,w214,w227,w229],[w125,w142,w151,w185,w214,w227],[w0,w125,w142,w151,w185,w214,w229],[w122,w125,w151,w185,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_5 : LevelN true n76_T 7 n76_d7_5 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x700806028100804,0x1c1005038200a05,0x81009040041009,0x1c0e080e0100808,0x211092142a101120,0x21e4686910100805,0x1110050287249c3,0x140e04020101405,0x241201008240e0b,0x10080a0e0240402,0x4950e860381e440a,0x100e0b0201d0c86,0x100804040100e07,0x124c01020100922,0x49c0401e30080804,0x100808040100201,0x1c0887022240804,0x40804078040804,0x100e0407008085a,0x40201940080204,0x40329010042204,0x100804020201004,0x124c070248c088c,0x380404021680404,0x201009020100e04,0x41204008040801,0x240e0c0081c0209,0x41c0200ca81c0e,0x211c0472020080e,0x240e080401c108c,0x174088c020200408,0x124c07021551e04,0x1d1e8f038080802,0x1c0407048080409,0x10080b05c80080d,0x100890058101404,0x80804021540204,0x656020081c0855,0x74aa01420240201,0x44a01008043a01,0x3caa01008300286,0x380200070240201,0x42201000440201,0x201060041c01,0x15402012a8040001,0x20206078021e,0x4001210e8403aba,0x943a92003943a00,0x74aa1e0e8743c1d,0x4380003018003a93,0x7a4b24128004a25,0x3e5893070012927,0x4a81d292a83c000f,0xe56038f0004a00,0x12600938780600,0x94aa1e0180c3c55,0x4061e01878aa93,0x41c01012580202,0x5080900a480202,0x50c014b8040201,0x4021100804020c,0x2c0201060041c01,0x14140403860080b,0x240e040581c1405,0x240402048240201,0x28140a0c37830bc,0x44220b0582c160a,0x442412090482211,0x465a120882c240b,17]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_6 : List (List Nat) := [[w122,w151,w185,w214,w229,w232],[w125,w151,w185,w214,w225,w227],[w120,w125,w151,w185,w214,w229,w232],[w7,w125,w151,w185,w214,w227],[w101,w125,w151,w185,w214,w229,w232],[w62,w125,w151,w194,w214,w229,w232],[w62,w125,w138,w151,w185,w214,w229,w232],[w62,w125,w138,w151,w214,w229,w232],[w125,w138,w151,w185,w214,w229,w232],[w125,w138,w151,w214,w229,w232],[w62,w125,w151,w181,w185,w229,w232],[w9,w62,w125,w151,w185,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_6 : LevelN true n76_T 7 n76_d7_6 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x28140a0c4b9eabc,0x44220b0582c160a,0x282412090482211,0x2c160b05828140a,0x482412088442211,0x44220b0582c1612,0x2c2412090482211,0x48160b0582c1611,0x4822110582c160b,0x330221108844232f,0x944a2512861cc18,0xc06030180e0803,0xc060301cbc072d,0x154aa550800c2003,0x4ac0625128944a55,0x25006030180c0603,0x9406552a954aa03,0xc4a030180c0603,0x154aa250180c0603,0x15406030180caa55,0xc1c030180c0603,0x100803019540603,0x140a0a020180a04,0x412070582c0e0a,0x101202010241201,0x240160b058281404,0xc001108cc02411,0x26003018002003,0x4a03018013203,0x603018940603,0x380603001540603,0x944a250039c8600,0x154aa030180c0625,0x4a0012800aa55,0x6910180c0603,0xc0603019540055,0xc06032a954aa55,0x1016080201c0e03,0x200a04040140a24,0x201208008201207,0x200e076b8201002,0x26a629b4d26c109a,0x1e00e08038140e9a,0x300e07038901407,0x281a070681c1807,0x1c1407038200e08,0x1c1a0a060281407,0x32640d060340e0c,0x2c08070501c0a0c,0x200e0803cd26607,0x1c0e75038281407,0x1c1a070601c1807,0x1c0f33038200e0d,0x301a070601c0e90,0xf80a24060326a0d,0x2c0808050204805,0x2c0a040381c080b,0x81209008041207,0x1e320a0543c1202,0x204180c4081cea75,0x4d944a1408341a81,0x33411370409142a1,0x1c100803821d008,0x341081040301081,0x1d40e0a3ace21e08,0x205020c062040e75,0x1cea7503a041a0d,0x341a81408301881,0x340e0c038300e81,0x3275d99ca041a07,0x1c1607ed832760d,0x1c0a070201c1407,0x1c0807020200e07,0x301a070601c1607,0x2e7a0b06032780d,0x178160703810086a,0x280a0a0582cbc0b,0x4415130528e6605,0x88467c12]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_7 : List (List Nat) := [[w62,w125,w151,w185,w213,w229,w232],[w12,w62,w125,w151,w185,w229,w232],[w62,w125,w151,w185,w214,w227,w229],[w62,w125,w151,w185,w214,w227],[w0,w62,w125,w151,w185,w214,w229],[w125,w150,w151,w185,w214,w227],[w65,w125,w151,w185,w214,w227],[w125,w151,w181,w185,w214,w227],[w125,w151,w154,w185,w214,w229,w232],[w125,w146,w151,w185,w214,w229,w232],[w9,w125,w151,w185,w214,w227],[w125,w151,w185,w213,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_7 : LevelN true n76_T 7 n76_d7_7 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x1c0e070581c1007,0x1c02070201c2207,0x1c0807020200e07,0x1c1807061782207,0x4180c9f834180d,0x301604020301601,0x31340c0602c0e07,0x40e0103830180b,0x500bc0c2f0301008,0x31340c04830180c,0x30185d128301803,0x30aa0c0080672a1,0x44020c070303c09,0x301c0c06044021e,0x30021d06074aa11,0x30aa0c061541801,0x178185506030aa11,0x30181e064fc181e,0x403adc0f0301b40,0xc060398874201e,0x78fe2599096361e,0x49c3d3a9b4d66825,0x3c3c0f520383c99,0x2943ae90eb381c55,0x743b050f0744a1d,0x4503aa40e9543d0b,0xc07270f47c4a25,0x15548a42a80d2203,0x1543d3e0180e781e,0x7807410f1554825,0x3418020680a8403,0x30120c528301a0c,0x1752e0c0629c189a,0x3002019da84180c,0x300211060300201,0x180c088301801,0x38001004840120e,0x401210000401200,0x24120908824aa09,0x380011070001209,0xba0e070004a0e,0x1541c030000c1c0e,0x241c00070241c00,0x44005d00174000e,0x38000e07000aa00,0x38125508844aa09,0x24120e07024120e,0x40020e04840020e,0x94020e048441c01,0x41c092e8041c09,0x3812550080c1203,0x41c01070241c01,0x242009080042009,0x241209048441255,0x44025d009740209,0x38020e07004aa01,0x38125508844aa09,0x33c120e07024120e,0x943a6c0f075d41d,0x943a25080784a1d,0x74aa1e0e8743c1d,0x944a25870783aa8,0x944a2512c6c3c25,0x156781e01894061e,0x7806030195550a8,0x784a25070784a25,0xc062501838aa0f,0x1544a252a8943c03,0x9152a901878061e,0x2c160a550147c05,0x4e0160b050281515,0x100e0405014480a,0x2402010481c1605,0x50c2411048080409,0x2ac081c028102211,0x280805020100804,0x1c08040582c0804,0x40804088040804,0x10081201010080e,0x101604050101c02,0xc0201a20080204,0x1b00603018400603,0xc0603a180c0603,0xc06031280c0744,0xc06032a80c0603,0x2b04a5175945a00e,0xc0603128944a25,0x4584a552a954aa03,0xc0603128944a25,0x154aa552acf80603,0xc4a030180c0603,0xc06032a954aa55,0x74201d080742003,0x74221d070783a25,0x743a100f0383c11,0x1743a090e8243c11,0x441c0e0f1744a25,0x44061e07078220e,0x241c0e04cfc3c03,0x78220e088381c1e,0x38121e0180c3c0e,0x383c1107078120e,0x780609070781c09,0x9070781c03]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7_8 : List (List Nat) := [[w125,w151,w156,w185,w214,w229,w232],[w125,w143,w151,w185,w214,w229,w232],[w12,w125,w151,w185,w214,w227],[w124,w125,w151,w185,w214,w227],[w125,w149,w151,w185,w214,w227],[w64,w125,w151,w185,w214,w227],[w125,w151,w184,w185,w214,w227],[w125,w151,w185,w212,w214,w227],[w11,w125,w151,w185,w214,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_8 : LevelN true n76_T 7 n76_d7_8 :=
  levelStep_fast (nl := 160) (nx := n76_x6) (hintWords 512 7 [0x24160c028300a9a,0x28180c06030180c,0x10180a028300b45,0x1c08010601c1801,0x5181c0c060080409,0x10088502810180c,0x10080a020140804,0x10080702010160d,0x101c01020102201,0x101c02020100404,0x8080402010080d,0xc120100d1c0401,0x24200c01824200c,0x79c180304d181803,0x300609128300609,0x3006090180c1825,0x24200e0600c120e,0x301225048941210,0x24120c0180c1210,0x304a25128941209,0x3813400600c0603,0x24180301830120e,0x300603060241c0e,0x38120f07024120e,0x26920e07026900e,0x2b81c0e048941c0e,0x380609018381c09,0x401210070381255,0x24aa09080242009,0x38120e078241255,0x154ba5d2e9741c09,0x381e0e04954aa55,0x24aa552a9541c09,0x241c0e048241c0e,0x29409080241c00,0x255e0077024000e,0x2412550495412af,0x1e0e000241209,0x1741c0e000941c0e,0x380600018381c00,0xba00070381255,0x3c1c5500154005d,0x154aa0e04838000e,0x24120e07024aa55,0x38120e048241c0e,0x52c1c09070242010,0x381c09078381d4c,0x38125d070381225,0x24aa0e01824060e,0x2c012ef04b481c0e,0x24aa092a8256009,0x174120f048241c09,0x154aa552a974ba5d,0x381e0e070381c09,0x381c092a954aa55,0x38aa0e048241e0e,0x2412f004b4c1c09,0x3812ae04840120e,0x15412b11282562b1,0x241e0904824aa09,0x3a9a0e070241c09,0x944b172e838134e,0x24aa552a954ba5d,0x381c0e048381e0e,0xc120307038120f,0x154aa0e07024aa0e,0x381c0e12838aa55,0x1541c0e070241c09,0x75661d78875a809,0x74201d070783a25,0x743b070f0383d4f,0x1743a090e8243c55,0x5401c0e0f1744a25,0x154061e0707aa20e,0x241c0e04d043c03,0x78ba0e128381c1e,0x38121e0180c3c0e,0x1541c1e0483c1c0e,0x781c030180c0609,0xc12030480c120e,0x5480609018242010,0xc13540180c1353,0x244a0301826aa03,0x240603018940603,0x9412f204b541c03,0xc1308018244a09,0x24120f048241203,0xc0625128944a0e,0x3c1c09a100c0603,0xc060301838120e,0xc0609048381c09,0x700c0603]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7 : List (List Nat) := (((n76_d7_0 ++ n76_d7_1) ++ (n76_d7_2 ++ n76_d7_3)) ++ ((n76_d7_4 ++ n76_d7_5) ++ (n76_d7_6 ++ (n76_d7_7 ++ n76_d7_8))))
theorem n76_l7 : LevelN true n76_T 7 n76_d7 := (LevelN_append (LevelN_append (LevelN_append n76_l7_0 n76_l7_1) (LevelN_append n76_l7_2 n76_l7_3)) (LevelN_append (LevelN_append n76_l7_4 n76_l7_5) (LevelN_append n76_l7_6 (LevelN_append n76_l7_7 n76_l7_8))))
def n76_x7 := toC16 n76_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len7 : 105 = n76_d7.length := by decide +kernel
def n76_d8_0 : List (List Nat) := [[w97,w125,w151,w185,w214,w229,w232],[w44,w125,w151,w185,w214,w229,w232],[w115,w125,w151,w185,w214,w229,w232],[w5,w125,w151,w185,w214,w229,w232],[w125,w133,w151,w185,w214,w229,w232],[w58,w125,w151,w185,w214,w229,w232],[w125,w142,w151,w185,w214,w229,w232],[w125,w151,w185,w214,w225,w229,w232],[w7,w125,w151,w185,w214,w229,w232],[w62,w125,w151,w185,w214,w229,w232],[w125,w150,w151,w185,w214,w229,w232],[w65,w125,w151,w185,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_0 : LevelN true n76_T 8 n76_d8_0 :=
  levelStep_fast (nl := 105) (nx := n76_x7) (hintWords 512 7 [0x102010020416c10,0x516e0a020282613,0x2e8160405ae57004,0x4408110083808bb,0x102402070101c01,0x402010080380412,0x4020100804008b6,0x402010080417810,0x400402080400201,0x117c045e8106404,0x808010200408bf,0x4064c1193000404,0xb40402168400201,0x8042d080040210,0x802c216840322d,0x4020b6080400210,0x5014140a0502010,0x2d8cc56204d860a,0x181c1064b2016c7,0x385a0e080440c11,0x401c2d090182406,0x4020100804020b6,0x402010080402014,0x402006030402010,0x508442650400c06,0x180c106733598cb,0x1099e2d030185a10,0xb420060304084d0,0x400c06080b40c06,0xb42006168180c2d,0x202006080180cd1,0x1da6d25c01c160b,0x28145003b55a8c5,0x4020072a3581407,0x1c1e11080301c07,0x380ed80735c1811,0x342407078485a0d,0x4010bc085041d40,0x201408280402008,0x1c1608058401010,0x20aa0806020aa10,0x1db40a05364100d,0x30aadc0382db60b,0x1caa0d06954aa0c,0x30aa600382cc00b,0x1caa0d06954aa0c,0xb40e100601c1810,0xb42055168340e0d,0x20200c0803418dd,0x2dbc080582c200b,0x28100b05b7c100b,0x2c160805020160b,0x20160b08820160b,0x2c16120402c160e,0x281010040401c08,0x2c100b040201408,0x2022080882c2008,0x28140a040481012,0x380100b0582c100a,0x482412088442211,0x28100b0582c1012,0x482412088442211,0x2c1608058441012,0x44160b0402c2408,0x44221108b842411,0x51c4103904c0811,0x4c08ca390102004,0x1c8140a6c9c8140a,0x80473390040272,0x51c674050280872,0x394160405829c804,0x4408110083808e6,0x102402070101c01,0x101474050380412,0x39c080a0238ce80a,0x100404008100204,0x29d00a3a0281402,0x174e80a00804fa5d,0x4ba7405008047e,0x1841402011741401,0x4fa0200ba4fc7d,0x41041041050287d,0x38ce80a0502826ea,0x2c140b053b1d613,0x18c226307175dced,0x48c60e2e838ba11,0x5104bd071742463,0x208280a050502882,0x18cc6824102814da,0x38ce8823198d0682,0x29de0a3a028140a,0x174ba6331975e00a,0x28140a05174c663,0x18c145d0518c145d,0x28ba0a31828ba0a,0x18de27e3e98c1463,0x2170043e98cfa63,0x200810023c81010,0x1c100a0405408cb,0x2002082a81c1008,0x2c1604040081055,0x3cc140405029c804,0x41c040b3d40ef4,0x3dc02110203c235f,0x49ec0207011f00e,0x5841d6001048080f,0x2df20b778101404,0x1002047a81c1604,0x2c0e02020080801,0x154aa01009540e0b,0x300e01039540402,0x58df4550681c0407,0x2faca017e00802fb,0x28140a050619818,0x2c160b0582db60b,0x2c160b05bf816fd,0x4422110802c200b,0x281412090482411,0x2c160b7c82c140a,0x44220b0b02c160b,0x2c2412090482211,0x28160b0582c160a,0x44140b0582c160b,0x482412090442211,0x2c16110582c160b,0x2c160b0902c160b,0x44160b05838160b,0x2c160b0702c160b,0x3fc24110882c1612,0x2c0811088442211,0x12000b05810200b,0x10140b058102a0b,0x10160b05828160b,0x38020b02044020b,0x81604090081604,0x2814046690c080e,0x44160b0582c140a,0x480402090440201,0x2c1604050101404,0x10020405a40160b,0x2c1602020080801,0x48220100844160b,0x2c0201058480402,0x48221105808040b,0x1c2201088080301,0x40810100384010c5,0x40c14ec0382c160b,0x41a0b040501ce80a,0x301c070abd40f07,0x380e0e060440e11,0x2fc1c0d0901c240d,0x2014080b0219c08,0x1540ee004021b807,0x201a082a8201808,0x2dea077802814e7,0x30185505a40160b,0x4200e5506834aa55,0x30185503c24160b,0x4280e5506834aa55,0x36e607858300e0c,0x436eb0c2add01a07,0x380977064381a0c,0x101c04080242009,0x242009080102009,0x40209048441255,0x380809010081209,0x38080a070380811,0x10160e07010ba0e,0x101c0e009541c0b,0x38040e02038040e,0x1022042e810ba04,0x41c040703c0255,0x44aa0202008080e,0x24120100824aa11,0x240201048240402,0x381c09048080409,0x241c0107008030f,0x40020e04840020e,0x28020e048441c01,0x41c092e8041c09,0x3802550082c120b,0x38120e00838120e,0x400210048041c01,0x2422092a8242009,0x24120f008041c09,0x174025d008241209,0x41c012a8042201,0x41c010703c020e,0x38125508844aa09,0x381c090483c0201,0x3812012a8041209,0x381c09048381c09,0x1c01070240310]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8_1 : List (List Nat) := [[w125,w151,w181,w185,w214,w229,w232],[w9,w125,w151,w185,w214,w229,w232],[w125,w151,w185,w213,w214,w229,w232],[w12,w125,w151,w185,w214,w229,w232],[w125,w151,w185,w214,w227,w229],[w125,w151,w185,w214,w227],[w0,w125,w151,w185,w214,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l8_1 : LevelN true n76_T 8 n76_d8_1 :=
  levelStep_fast (nl := 105) (nx := n76_x7) (hintWords 512 7 [0x20a0070433c10c0,0x20141003828100a,0x1540e080401c100a,0x201a082a8201808,0x1c140a05029c807,0x2c0e0a0502814ec,0x3018558401c160a,0x2c165506834aa55,0x301c07050280e0b,0x380e0e060440e11,0x2c1c0d0901c240d,0x15414070582c160a,0x1541a0d2a954180c,0x1c1a070601c1807,0x3419113f1f4aa0d,0x40160b059f4187d,0x2c160b2802c160b,0x2c17130582c1712,0x2c160b0582c160a,0x2c160e0582c1611,0x3041c0b0582c240b,0x28145405145a051,0x44160b0582c140a,0x482412090442211,0x2c140a05029d00a,0x4423090582c160b,0x2c2412090482211,0x44160a0582c160b,0x482412090442211,0x2c160b0582c160b,0x44231409044220b,0x202008080442211,0x201c07040281010,0x400e0e038441011,0x301009038441008,0x28ba08068201208,0x38220e0701cba0a,0x2c220b038380e11,0x24120c060261407,0x441c0e038241a0d,0x2c16070701c220e,0x24220c060381207,0x441c07048341a09,0x381a0e0382c160c,0x38160c070341c07,0x1c1a07058301c07,0x34191507038120d,0x40180b04838180e,0x301609080301609,0x2c13800602c1316,0x30140c05824140c,0x2c120e05830160b,0x401c0c058241c0c,0x241409050242009,0x24180b05824200c,0x24120e04830220c,0x30140a050281209,0x30130b0602c160b,0x381c09070241811,0x30120c0582c1809,0x30120e07024120c,0x301c0b0602c180b,0x4601c0e04824180b,0x40200e06038120c,0x402010080402010,0x381e0f070402211,0x381e1107844200e,0x45f47d2e974fa10,0x381c0f0783a1811,0x4401c0f0883c230f,0x3c1e0e2e844227d,0x3c220f089f41c0e,0x381c5508838fe0e,0x4601c0f0883c2315,0x41a2106103c1e0e,0x38420dd0805c2017,0x1fdd2100783e3210,0x46a1b017fbede27f,0x1fe287f88c6c1e0f,0x3c1f1d3f83c1f1c,0x2581c96072581d1e,0x392c0e4b0392c0e,0x5c1e0f070481c11,0x402010080402010,0x441c10088442010,0x3f0fa5d2e9f41c11,0x382211074382211,0x44220e2e844227d,0xe088441c0e]) n76_cfg n76_l7 n76_len7 rfl (by decide +kernel)
def n76_d8 : List (List Nat) := (n76_d8_0 ++ n76_d8_1)
theorem n76_l8 : LevelN true n76_T 8 n76_d8 := (LevelN_append n76_l8_0 n76_l8_1)
def n76_x8 := toC16 n76_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len8 : 19 = n76_d8.length := by decide +kernel
def n76_d9_0 : List (List Nat) := [[w125,w151,w185,w214,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l9_0 : LevelN true n76_T 9 n76_d9_0 :=
  levelStep_fast (nl := 19) (nx := n76_x8) (hintWords 256 8 [0x104a104a10b710b6,0x100f0f1010b910b8,0xbb7474ba100f0f2d,0xc10f0fc0bfbebdbc,0x74c374c2d40f0fd3,0x740f0f7e740f0f7d,0xd80f0fd7c50f0fc4,0xfc80f0fc7d9c60f,0xdb]) n76_cfg n76_l8 n76_len8 rfl (by decide +kernel)
def n76_d9 : List (List Nat) := n76_d9_0
theorem n76_l9 : LevelN true n76_T 9 n76_d9 := n76_l9_0
def n76_x9 := toC16 n76_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len9 : 1 = n76_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 10 :=
  lowSearch n76_B n76_l9 (by decide +kernel)


def raw : Nat := 9224376662214545843
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n76_T) (V := 12) (p0 := 0) (p1 := 2) (p2 := 7) (p3 := 55)
    (by decide +kernel) (by decide +kernel) n76_B n76_L h hlt

end PEqualNP.Outside.V_meta_128060__k12

theorem PEqualNP.Outside.V_meta_128060__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9224376662214545843 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9224376662214545843 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128060__k12.upper, PEqualNP.Outside.V_meta_128060__k12.lower⟩
