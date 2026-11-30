import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92793

-- Signed-wire bridge, forest checker and unchanged slice certificates from
-- lean/PEqualNP/Outside/L_meta_47577.lean at 8f12e5b96ad4684d63793c92d357ed4795ecb841.
-- The root truth word, separating pairs, surviving pool choices and forest are new.
open PEqualNP.CircuitLowerBounds
abbrev Row := Fin 128
abbrev Wire := Row → Bool
def bin (d a b : Nat) : Nat :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def flipOp (d : Nat) : Nat :=
  match d with
  | 2 => 3
  | 3 => 2
  | _ => d
lemma bin_comm_flip (d : Nat) (hd : d < 4) (a b : Nat) : bin d a b = bin (flipOp d) b a := by
  interval_cases d <;> simp [bin, flipOp, Nat.and_comm, Nat.or_comm]
lemma flipOp_lt {d : Nat} (hd : d < 4) : flipOp d < 4 := by
  interval_cases d <;> decide
lemma testBit_bin (d a b r : Nat) :
    (bin d a b).testBit r =
      match d with
      | 0 => a.testBit r && b.testBit r
      | 1 => a.testBit r || b.testBit r
      | 2 => a.testBit r && !b.testBit r
      | _ => !a.testBit r && b.testBit r := by
  rcases d with _ | _ | _ | d <;>
    simp [bin, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit r <;> cases b.testBit r <;> rfl
lemma bin_lt (d a b : Nat) (ha : a < 2^128) (hb : b < 2^128) : bin d a b < 2^128 := by
  have h1 : ∀ x y : Nat, x < 2^128 → y < 2^128 → (x &&& y) < 2^128 := fun x y hx _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have h2 : ∀ x y : Nat, x < 2^128 → y < 2^128 → (x ||| y) < 2^128 := fun x y hx hy =>
    Nat.or_lt_two_pow hx hy
  have h3 : ∀ x y : Nat, x < 2^128 → y < 2^128 → (x ^^^ y) < 2^128 := fun x y hx hy =>
    Nat.xor_lt_two_pow hx hy
  rcases d with _ | _ | _ | d
  · exact h1 a b ha hb
  · exact h2 a b ha hb
  · exact h3 a (a &&& b) ha (h1 a b ha hb)
  · exact h3 b (a &&& b) hb (h1 a b ha hb)
lemma bin_bit0 (d a b : Nat) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) :
    (bin d a b).testBit 0 = false := by
  rw [testBit_bin]
  rcases d with _ | _ | _ | d <;> simp [ha, hb]
def Live (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live T k (insert (bin d a b) U)
lemma live_nonzero {T k S} (h : Live T k S) : ∀ a ∈ S, a ≠ 0 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hT⟩ := h; simpa using hT
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, ha, hb, _, _, tail⟩ := h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    exact ih tail x (Finset.mem_insert_of_mem hx)
lemma live_size {T k S} (h : Live T k S) : S.card ≤ k + 1 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; simp
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, hf, tail⟩ := h
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ht := ih tail
    rw [Finset.card_insert_of_notMem hu] at ht
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
lemma live_sep {T k S} (h : Live T k S) {r s : Nat} (hd : T.testBit r ≠ T.testBit s) :
    ∃ a ∈ S, a.testBit r ≠ a.testBit s := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨T, by simp, hd⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨v, hv, hvd⟩ := ih tail
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ha : a.testBit r = a.testBit s
      · refine ⟨b, by simp, fun hb => hvd ?_⟩
        rw [testBit_bin, testBit_bin, ha, hb]
      · exact ⟨a, by simp, ha⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hvd⟩
abbrev SWire := Bool × Nat
def swZero : SWire := (false, 0)
def swFlip (a : SWire) : SWire := (!a.1, a.2)
def opIdx (s t : Bool) : Nat := if s then (if t then 1 else 3) else (if t then 2 else 0)
def swMeet (a b : SWire) : SWire := (a.1 && b.1, bin (opIdx a.1 b.1) a.2 b.2)
def swJoin (a b : SWire) : SWire := swFlip (swMeet (swFlip a) (swFlip b))
def swRead (j : Nat) (a : SWire) : Bool := a.1 != a.2.testBit j
lemma swRead_zero (j : Nat) : swRead j swZero = false := by simp [swRead, swZero]
lemma swRead_flip (j : Nat) (a : SWire) : swRead j (swFlip a) = !(swRead j a) := by
  cases a with | mk s v => cases s <;> cases h : v.testBit j <;> simp [swRead, swFlip, h]
lemma swRead_meet (j : Nat) (a b : SWire) : swRead j (swMeet a b) = (swRead j a && swRead j b) := by
  obtain ⟨s, u⟩ := a; obtain ⟨t, v⟩ := b
  cases s <;> cases t <;> cases hu : u.testBit j <;> cases hv : v.testBit j <;>
    simp [swRead, swMeet, opIdx, testBit_bin, hu, hv]
lemma swRead_join (j : Nat) (a b : SWire) : swRead j (swJoin a b) = (swRead j a || swRead j b) := by
  simp only [swJoin, swRead_flip, swRead_meet]
  cases swRead j a <;> cases swRead j b <;> rfl
def swGate (w : List SWire) (g : Gate) : SWire :=
  let arg := fun i => w.getD i swZero
  match g.op, g.inputs with
  | .not, xs => swFlip (arg (xs.headD w.length))
  | .and, [] => swFlip swZero
  | .or, [] => swZero
  | .and, [i] | .or, [i] => arg i
  | .and, i :: j :: _ => swMeet (arg i) (arg j)
  | .or, i :: j :: _ => swJoin (arg i) (arg j)
  | _, _ => swZero
def swExec (gs : List Gate) (w : List SWire) : List SWire :=
  gs.foldl (fun w g => w ++ [swGate w g]) w
def isBin (g : Gate) : Bool := match g.op with | .not => false | _ => true
def reps (w : List SWire) : List Nat := w.map Prod.snd
def simple (w : List SWire) (z : Nat) : Prop := z = 0 ∨ z ∈ reps w
def priced (w : List SWire) (paid : Bool) (z : Nat) : Prop :=
  simple w z ∨ (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b)
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
lemma get_simple (w : List SWire) (i : Nat) : simple w (w.getD i swZero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a, List.mem_of_getElem? eq, rfl⟩)
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
lemma swGate_priced (w : List SWire) (g : Gate) : priced w (isBin g) (swGate w g).2 := by
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | not => exact Or.inl (get_simple w _)
  | _ => exact Or.inl (Or.inl rfl)
lemma swGate_lt (w : List SWire) (hw : ∀ u ∈ w, u.2 < 2^128 ∧ u.2.testBit 0 = false) (g : Gate) :
    (swGate w g).2 < 2^128 ∧ (swGate w g).2.testBit 0 = false := by
  have hz : (0 : Nat) < 2^128 ∧ (0 : Nat).testBit 0 = false := ⟨by decide, by decide⟩
  have hg (i : Nat) : (w.getD i swZero).2 < 2^128 ∧ (w.getD i swZero).2.testBit 0 = false := by
    simp only [List.getD_eq_getElem?_getD]
    cases eq : w[i]? with
    | none => exact hz
    | some a => exact hw a (List.mem_of_getElem? eq)
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | not => exact hg (xs.headD w.length)
  | _ => exact hz
lemma swExec_lt (gs : List Gate) (w : List SWire)
    (hw : ∀ u ∈ w, u.2 < 2^128 ∧ u.2.testBit 0 = false) :
    ∀ u ∈ swExec gs w, u.2 < 2^128 ∧ u.2.testBit 0 = false := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact swGate_lt w hw g
lemma swRead_get (j : Nat) (w : List SWire) (i : Nat) :
    (w.map (swRead j)).getD i false = swRead j (w.getD i swZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [swRead_zero]
lemma swGate_read (w : List SWire) (g : Gate)
    (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (j : Nat) :
    swRead j (swGate w g) = g.op.eval (g.inputs.map fun i => (w.map (swRead j)).getD i false) := by
  simp_rw [swRead_get]
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := legal
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨k, _ | ⟨h, rest⟩⟩⟩ <;>
    simp_all [swGate, GateOp.eval, swRead_flip, swRead_meet, swRead_join, swRead_zero]
lemma swExec_read (j : Nat) (gs : List Gate) (w : List SWire)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (swExec gs w).map (swRead j) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (swRead j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (swExec gs (w ++ [swGate w g])).map (swRead j) = _
    rw [ih _ (fun v hv => legal v (List.mem_cons_of_mem _ hv))]
    simp [swGate_read w g (legal g List.mem_cons_self) j]
lemma pull_live {T k S w z p} (h : Live T k S) (op : priced w p z)
    (sub : ∀ a ∈ S, a ∈ reps w ++ [z]) :
    ∃ l V, l ≤ k + p.toNat ∧ Live T l V ∧ ∀ a ∈ V, a ∈ reps w := by
  by_cases needed : z ∈ S
  · by_cases avail : z ∈ reps w
    · refine ⟨k, S, by omega, h, fun a ha => ?_⟩
      rcases (by simpa using sub a ha : a ∈ reps w ∨ a = z) with old | rfl
      · exact old
      · exact avail
    · rcases op with easy | ⟨rfl, d, hd, a, ha, b, hb, na, nb, ab, rfl⟩
      · rcases easy with rfl | hm
        · exact (live_nonzero h 0 needed rfl).elim
        · exact (avail hm).elim
      · let U := S.erase (bin d a b)
        have tail : Live T k (insert (bin d a b) U) := by
          simpa [U, Finset.insert_erase needed] using h
        have old (x : Nat) (hx : x ∈ U) : x ∈ reps w := by
          obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
          exact (by simpa using sub x mem : x ∈ reps w ∨ x = bin d a b).resolve_right ne
        have fresh : bin d a b ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e | h'
          · exact avail (e.symm ▸ ha)
          rcases Finset.mem_insert.mp h' with e | u
          · exact avail (e.symm ▸ hb)
          · exact avail (old _ u)
        exact ⟨k + 1, insert a (insert b U), by simp,
          ⟨U, a, b, d, hd, rfl, na, nb, ab, fresh, tail⟩, by simpa using And.intro ha (And.intro hb old)⟩
  · exact ⟨k, S, by omega, h, fun a ha => (by simpa [show a ≠ z from fun e => needed (e ▸ ha)] using sub a ha)⟩
lemma extract_live {T} (hT : T ≠ 0) (gs : List Gate) (w : List SWire)
    (found : T ∈ reps (swExec gs w)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, by simp, ⟨rfl, hT⟩, by simpa [swExec] using found⟩
  | cons g gs ih =>
    obtain ⟨k, S, lim, h, sub⟩ := ih (w ++ [swGate w g]) found
    have sub' : ∀ a ∈ S, a ∈ reps w ++ [(swGate w g).2] := by simpa [reps] using sub
    obtain ⟨l, V, cost, hl, raw⟩ := pull_live h (swGate_priced w g) sub'
    refine ⟨l, V, ?_, hl, raw⟩
    rw [List.countP_cons]
    cases e : isBin g <;> simp [e] at cost ⊢ <;> omega
def invW (a : Wire) : Wire := fun r => !(a r)
def comb2 (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb4 (d : Nat) (a b : Wire) : Wire :=
  match d with
  | 0 => comb2 false a b
  | 1 => comb2 true a b
  | 2 => comb2 false a (invW b)
  | _ => comb2 false (invW a) b
def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def wcost (a : Wire) : Nat := by classical exact if Constant a then 1 else 0
noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum
def Avail (pool : List Wire) (v : Wire) : Prop := v ∈ pool ∨ Constant v ∨ invW v ∈ pool
def Supply (pool xs : List Wire) : Prop := ∀ a ∈ xs, Avail pool a
def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ c = comb2 op a b :: bank
def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α := if save then x :: xs else xs
def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire) (rest : List Wire),
      op < 4 ∧ (a :: b :: rest).Perm zs ∧ Run goal s (comb4 op a b :: kept ka a (kept kb b rest))
lemma invW_inv (a : Wire) : invW (invW a) = a := by funext r; simp [invW]
lemma invW_const {a : Wire} (h : Constant a) : Constant (invW a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma wcost_inv (a : Wire) : wcost (invW a) = wcost a := by
  have h : Constant (invW a) ↔ Constant a := ⟨fun hc => invW_inv a ▸ invW_const hc, invW_const⟩
  by_cases hc : Constant a
  · simp [wcost, hc, h.mpr hc]
  · simp [wcost, hc, mt h.mp hc]
lemma avail_inv {bank : List Wire} {a : Wire} (h : Avail bank a) : Avail bank (invW a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (by rwa [invW_inv]))
  · exact Or.inr (Or.inl (invW_const h))
  · exact Or.inl h
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) : Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb2 op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using hb
  · simpa [comb2] using hb
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using ha
  · simpa [comb2] using ha
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb2 op a b) := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; cases op <;> exact ⟨_, rfl⟩
lemma extend_comb (roots : List Wire) {p bank a b} (d : Nat) (hd : d < 4)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb4 d a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧ q + wcost a + wcost b ≤ p + 1 + wcost (comb4 d a b) := by
  have hprep : ∃ op x y, comb4 d a b = comb2 op x y ∧ Avail bank x ∧ Avail bank y ∧
      wcost x = wcost a ∧ wcost y = wcost b := by
    interval_cases d
    · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨false, a, invW b, rfl, ha, avail_inv hb, rfl, wcost_inv b⟩
    · exact ⟨false, invW a, b, rfl, avail_inv ha, hb, wcost_inv a, rfl⟩
  obtain ⟨op, x, y, eq, hx, hy, cx, cy⟩ := hprep
  rw [eq, ← cx, ← cy]
  classical
  by_cases c : Constant x ∨ Constant y
  · refine ⟨p, bank, hp, from_const op c hx hy, fun _ h => h, ?_⟩
    by_cases hcx : Constant x <;> by_cases hcy : Constant y
    · simp [wcost, hcx, hcy, both_const op hcx hcy]
    · simp [wcost, hcx, hcy]
    · simp [wcost, hcx, hcy]
    · exact (c.elim hcx hcy).elim
  · have hcx : ¬Constant x := fun h => c (Or.inl h)
    have hcy : ¬Constant y := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, hcx, hcy]⟩
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) : wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]
lemma contraction {goal : Wire} (nc : ¬Constant goal) {s ws} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have := (h.map wcost).sum_eq
      simpa [wmass] using this.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp hsa hsb
    have ht : Supply T (comb4 op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc; apply hs; apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using this.symm
    have hcons : wmass (comb4 op a b :: kept ka a (kept kb b rest)) =
        wcost (comb4 op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩
def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)
lemma restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have htail := ih tail
    have hk : ∀ (k : Bool) (x : Wire) (l : List Wire),
        (kept k x l).map (restrictW f) = kept k (restrictW f x) (l.map (restrictW f)) := by
      intro k x l; cases k <;> rfl
    have hc : restrictW f (comb4 op a b) = comb4 op (restrictW f a) (restrictW f b) := by
      funext r; rcases op with _ | _ | _ | op <;> rfl
    simp only [List.map_cons, hk, hc] at htail
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f), hd,
      by simpa using perm.map (restrictW f), htail⟩
def obs (a : Nat) : Wire := fun r => a.testBit r.val
lemma obs_bin (d a b : Nat) : obs (bin d a b) = comb4 d (obs a) (obs b) := by
  funext r
  simp only [obs, testBit_bin, comb4, comb2, invW]
  rcases d with _ | _ | _ | d <;> rfl
lemma kept_nodup {α : Type} (c : Bool) (x : α) (l : List α) (hl : l.Nodup) (hx : x ∉ l) :
    (kept c x l).Nodup := by
  cases c <;> simp [kept, hl, hx]
lemma live_to_run {T k S} (h : Live T k S) (v : List Nat) (nd : v.Nodup) (eqv : v.toFinset = S) :
    Run (obs T) k (v.map obs) := by
  classical
  induction k generalizing S v with
  | zero =>
    obtain ⟨rfl, _⟩ := h
    have hp : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact hp.map obs
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, fresh, tail⟩ := h
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tl := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm : mid.Nodup := kept_nodup kb b rest hr br
    have am : a ∉ mid := by cases hkb : kb <;> simp [mid, kept, hkb, hab, ar]
    have ntl : tl.Nodup := kept_nodup ka a mid bm am
    have htl : tl.toFinset = U := by
      have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kf, kf, er]
      ext j
      by_cases ha' : a ∈ U <;> by_cases hb' : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;>
        simp_all [ka, kb]
    have hf : bin d a b ∉ tl := fun hm =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htl ▸ List.mem_toFinset.mpr hm)))
    have prog := ih tail (bin d a b :: tl) (List.nodup_cons.mpr ⟨hf, ntl⟩) (by simp [htl])
    have hk : ∀ (c : Bool) (x : Nat) (l : List Nat), (kept c x l).map obs = kept c (obs x) (l.map obs) := by
      intro c x l; cases c <;> rfl
    change Run (obs T) k ((bin d a b :: kept ka a (kept kb b rest)).map obs) at prog
    rw [List.map_cons, hk, hk, obs_bin] at prog
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) nd
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all
    exact ⟨d, ka, kb, obs a, obs b, rest.map obs, hd, by simpa using perm.map obs, prog⟩
def normPack (f : Wire) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).toNat
lemma testBit_normPack (f : Wire) (r : Nat) :
    (normPack f).testBit r = if h : r < 128 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 128 <;> simp [h]
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^128) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 128
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 128
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 128 <;> simp [hr]
lemma normPack_comb2 (op : Bool) (a b : Wire) :
    ∃ d < 4, normPack (comb2 op a b) = bin d (normPack a) (normPack b) := by
  refine ⟨opIdx (if op then !(a 0) else a 0) (if op then !(b 0) else b 0), opIdx_lt _ _, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_bin, testBit_normPack, testBit_normPack]
  by_cases hr : r < 128
  · simp only [hr, dite_true]
    cases op <;> cases ha0 : a 0 <;> cases hb0 : b 0 <;>
      cases har : a ⟨r, hr⟩ <;> cases hbr : b ⟨r, hr⟩ <;>
      simp [comb2, opIdx, ha0, hb0, har, hbr]
  · simp only [hr, dite_false]
    rcases opIdx _ _ with _ | _ | _ | d <;> rfl
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
lemma reach_to_live_sub {roots : List Wire} {p bank} (h : Reach roots p bank)
    {T k S} (run : Live T k S) (sub : ∀ a ∈ S, a ∈ bank.map normPack) :
    ∃ l V, l ≤ p + k ∧ Live T l V ∧ ∀ a ∈ V, a ∈ roots.map normPack := by
  induction p generalizing bank k S with
  | zero =>
    rcases h with rfl
    exact ⟨k, S, by omega, run, sub⟩
  | succ p ih =>
    obtain ⟨op, prev, a, b, hr, ha, hb, rfl⟩ := h
    obtain ⟨d, hd, eq⟩ := normPack_comb2 op a b
    let w := prev.map (fun f => (false, normPack f))
    have hreps : reps w = prev.map normPack := by simp [w, reps, List.map_map, Function.comp_def]
    have hp : priced w true (normPack (comb2 op a b)) := by
      rw [eq]
      exact made_priced w d (false, normPack a) (false, normPack b) hd
        (by simpa [simple, hreps] using avail_normPack ha)
        (by simpa [simple, hreps] using avail_normPack hb)
    have hsub' : ∀ x ∈ S, x ∈ reps w ++ [normPack (comb2 op a b)] := by
      intro x hx
      rcases List.mem_cons.mp (sub x hx) with rfl | hm
      · simp
      · simp [hreps, hm]
    obtain ⟨k', S', hk', run', sub'⟩ := pull_live run hp hsub'
    obtain ⟨l, V, hl, run'', sub''⟩ := ih hr run' (by simpa [hreps] using sub')
    simp only [Bool.toNat_true] at hk'
    exact ⟨l, V, by omega, run'', sub''⟩
def Lower (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs T) → L ≤ p
def Impossible (T : Nat) (cap : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ cap, ¬Live T k S
def Essential (T : Nat) (roots : List Nat) (a : Nat) : Prop :=
  ∃ r s : Row, T.testBit r.val ≠ T.testBit s.val ∧ ∀ v ∈ roots, v ≠ a → v.testBit r.val = v.testBit s.val
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
lemma lower_of_impossible {roots : List Nat} {T L : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^128 ∧ a.testBit 0 = false)
    (ess : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L + 1) := by
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hnz : normPack (obs T) ≠ 0 := by rwa [hnormT]
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left hnz
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id roots]
    apply List.map_congr_left
    intro a ha'
    exact normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have heq : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    exact ⟨fun ha' => raw_required run roots a sub (ess a ha'), sub a⟩
  by_contra! small
  exact noRun k (by omega) (heq.symm ▸ run)
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false) :
    ¬Constant (obs T) := by
  intro hc
  have h := normPack_const hc
  rw [normPack_eq_of_obs hTlt hTb0] at h
  exact hT0 h
def Slice (raw : List Nat) (T d : Nat) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Nat),
    (∀ r : Row, d.testBit (f r).val = true) ∧
    (∀ a ∈ raw, Avail (roots.map obs) (restrictW f (obs a))) ∧
    ¬Constant (restrictW f (obs T)) ∧
    ∀ p bank, Reach (roots.map obs) p bank → Avail bank (restrictW f (obs T)) → L ≤ p
def isConstM (d a : Nat) : Bool := (a &&& d == 0) || (a &&& d == d)
def availM (d : Nat) (pm : List Nat) (a : Nat) : Bool :=
  let m := a &&& d
  m == 0 || m == d || pm.contains m || pm.contains (d ^^^ m)
lemma masked_eq_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (b &&& d)) : restrictW f (obs a) = restrictW f (obs b) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_zero_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = 0) : restrictW f (obs a) = fun _ => false := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_one_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = d) : restrictW f (obs a) = fun _ => true := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_comp_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (d ^^^ (b &&& d))) : restrictW f (obs a) = invW (restrictW f (obs b)) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simp only [Nat.testBit_and, Nat.testBit_xor, dom r, Bool.and_true] at h
  simp only [restrictW, obs, invW, h]
  cases b.testBit (f r).val <;> rfl
def poolSupply (f : Row → Row) (bank : List Wire) (pool : List Nat) : Prop :=
  ∀ a ∈ pool, Avail bank (restrictW f (obs a))
lemma availM_sound {f : Row → Row} {d a : Nat} {bank : List Wire} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hs : poolSupply f bank pool)
    (ok : availM d (pool.map (· &&& d)) a = true) :
    Avail bank (restrictW f (obs a)) := by
  simp only [availM, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at ok
  rcases ok with ((h0 | h1) | ⟨v, hv, he⟩) | ⟨v, hv, he⟩
  · exact Or.inr (Or.inl ⟨false, masked_zero_obs dom h0⟩)
  · exact Or.inr (Or.inl ⟨true, masked_one_obs dom h1⟩)
  · exact (masked_eq_obs dom he.symm) ▸ hs v hv
  · have hinv := avail_inv (hs v hv)
    have hcomp : restrictW f (obs a) = invW (restrictW f (obs v)) := by
      have hx : (a &&& d) = d ^^^ (v &&& d) := by
        have := congrArg (d ^^^ ·) he
        simpa [Nat.xor_assoc, Nat.xor_comm, Nat.xor_self] using this.symm
      exact masked_comp_obs dom hx
    exact hcomp ▸ hinv
abbrev Choice := Nat × Nat × Nat
def choiceVal (c : Choice) : Nat := bin c.1 c.2.1 c.2.2
def choiceOK (d : Nat) (pm : List Nat) (c : Choice) : Bool :=
  decide (c.1 < 4) && availM d pm c.2.1 && availM d pm c.2.2
def makePool (d : Nat) (pool : List Nat) : List Choice → Option (List Nat)
  | [] => some pool
  | c :: cs => if choiceOK d (pool.map (· &&& d)) c then makePool d (choiceVal c :: pool) cs else none
lemma pay_choice {f : Row → Row} {d : Nat} {roots bank q} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d (pool.map (· &&& d)) c = true) :
    ∃ next, Reach roots (q + 1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  simp only [choiceOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  have ha := availM_sound dom hs valid.1.2
  have hb := availM_sound dom hs valid.2
  have hprep : ∃ op x y, comb4 c.1 (restrictW f (obs c.2.1)) (restrictW f (obs c.2.2)) = comb2 op x y ∧
      Avail bank x ∧ Avail bank y := by
    have hd := valid.1.1
    interval_cases c.1
    · exact ⟨false, _, _, rfl, ha, hb⟩
    · exact ⟨true, _, _, rfl, ha, hb⟩
    · exact ⟨false, _, _, rfl, ha, avail_inv hb⟩
    · exact ⟨false, _, _, rfl, avail_inv ha, hb⟩
  obtain ⟨op, x, y, eq, hx, hy⟩ := hprep
  refine ⟨comb2 op x y :: bank, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · have hcv : restrictW f (obs (choiceVal c)) = comb2 op x y := by
      rw [← eq]; funext r; simp only [choiceVal, restrictW, obs, testBit_bin, comb4, comb2, invW]
      rcases c.1 with _ | _ | _ | d' <;> rfl
    exact hcv ▸ Or.inl (by simp)
  · exact avail_cons _ (hs v hv)
lemma makePool_sound {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {res} (ok : makePool d pool cs = some res) :
    ∃ next, Reach roots (q + cs.length) next ∧ poolSupply f next res := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨bank, hp, hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next, hr, sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out, hr', sh'⟩ := ih hr sh ok
      exact ⟨out, by simpa [Nat.add_assoc, Nat.add_comm 1] using hr', sh'⟩
    next => contradiction
lemma count_constM {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (ws : List Nat) : ws.countP (isConstM d) ≤ wmass ((ws.map obs).map (restrictW f)) := by
  classical
  induction ws with
  | nil => simp [wmass]
  | cons a ws ih =>
    simp only [List.countP_cons, List.map_cons, wmass, List.sum_cons] at ih ⊢
    cases h : isConstM d a
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih.trans (Nat.le_add_left _ _)
    · have hc : Constant (restrictW f (obs a)) := by
        simp only [isConstM, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | h1
        · exact ⟨false, masked_zero_obs dom h0⟩
        · exact ⟨true, masked_one_obs dom h1⟩
      simp only [ite_true, wcost, hc]
      omega
structure BoundPool where
  dom : Nat
  lb : Nat
  paid : Nat
  wires : List Nat
  pm : List Nat
def ValidPool (_raw : List Nat) (T : Nat) (c : BoundPool) : Prop :=
  c.pm = c.wires.map (· &&& c.dom) ∧
  ∃ (f : Row → Row) (roots : List Nat) (bank : List Wire),
    (∀ r : Row, c.dom.testBit (f r).val = true) ∧ ¬Constant (restrictW f (obs T)) ∧
    (∀ q ws, Reach (roots.map obs) q ws → Avail ws (restrictW f (obs T)) → c.lb ≤ q) ∧
    Reach (roots.map obs) c.paid bank ∧ poolSupply f bank c.wires
def materialize (raw : List Nat) (cs : List Choice) (d lb : Nat) : Option BoundPool :=
  (makePool d raw cs).map fun pool => ⟨d, lb, cs.length, pool, pool.map (· &&& d)⟩
lemma materialize_sound {raw T d L cs c} (sl : Slice raw T d L)
    (h : materialize raw cs d L = some c) : ValidPool raw T c := by
  unfold materialize at h
  cases he : makePool d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst c
    obtain ⟨f, roots, dom, base, nc, lo⟩ := sl
    obtain ⟨bank, hr, hs⟩ := makePool_sound dom (show Reach (roots.map obs) 0 (roots.map obs) from rfl) base cs he
    exact ⟨rfl, f, roots, bank, dom, nc, lo, by simpa using hr, hs⟩
def scalarPoolCut (c : BoundPool) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let z := choiceVal op
  let extra := !(availM c.dom c.pm z)
  decide (k + c.paid + extra.toNat < c.lb + (z :: rest).countP (isConstM c.dom)) &&
    rest.all (availM c.dom c.pm) && (!extra || choiceOK c.dom c.pm op)
lemma scalarPoolCut_sound {raw T c} (valid : ValidPool raw T c) {k rest op}
    (nd : (choiceVal op :: rest).Nodup) (cut : scalarPoolCut c k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  obtain ⟨hpm, f, roots, bank, dom, nc, lo, hp, hs⟩ := valid
  simp only [scalarPoolCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at cut
  intro t ht run
  have finish (n : Nat) (out : List Wire) (hr : Reach (roots.map obs) n out)
      (hsup : poolSupply f out (choiceVal op :: rest))
      (hle : n = c.paid + (!(availM c.dom c.pm (choiceVal op))).toNat) : False := by
    have hcov : Supply out (((choiceVal op :: rest).map obs).map (restrictW f)) := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact hsup a ha
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction nc (restrict_run f (live_to_run run (choiceVal op :: rest) nd rfl)) (roots.map obs) hr hcov
    have hlo := lo q next hq hav
    have hcm := count_constM dom (choiceVal op :: rest)
    have hineq := cut.1.1
    omega
  cases hav : availM c.dom c.pm (choiceVal op) with
  | true =>
    apply finish c.paid bank hp _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact availM_sound dom hs (hpm ▸ hav)
    · exact availM_sound dom hs (hpm ▸ cut.1.2 a ha)
  | false =>
    have hok : choiceOK c.dom (c.wires.map (· &&& c.dom)) op = true := by
      have h2 := cut.2
      simp only [hav, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_or] at h2
      exact hpm ▸ h2
    obtain ⟨out, hr, hc⟩ := pay_choice dom hp hs op hok
    apply finish (c.paid + 1) out hr _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc (choiceVal op) (by simp)
    · have hpt : poolSupply f out c.wires := fun v hv => hc v (List.mem_cons_of_mem _ hv)
      exact availM_sound dom hpt (hpm ▸ cut.1.2 a ha)
def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (127 ^^^ z)) ||| o) % 128, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^128 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
lemma renameW_bin (f : Row → Row) (d a b : Nat) :
    renameW f (bin d a b) = bin d (renameW f a) (renameW f b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 128
  · rw [testBit_renameW f _ ⟨r, hr⟩, testBit_bin, testBit_bin, testBit_renameW f _ ⟨r, hr⟩, testBit_renameW f _ ⟨r, hr⟩]
  · have hlt (x : Nat) : (renameW f x).testBit r = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f x) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hlt, testBit_bin, hlt, hlt]
    rcases d with _ | _ | _ | d <;> rfl
lemma renameW_zero (f : Row → Row) : renameW f 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · simpa using testBit_renameW f 0 ⟨r, hr⟩
  · rw [Nat.zero_testBit]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f 0) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 128 ≤ r)))
lemma renameW_inj (f : Row → Row) (onto : Function.Surjective f) {a b : Nat}
    (ha : a < 2^128) (hb : b < 2^128) (eq : renameW f a = renameW f b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · obtain ⟨q, hq⟩ := onto ⟨r, hr⟩
    have h := congrArg (fun x => x.testBit q.val) eq
    rw [testBit_renameW, testBit_renameW, hq] at h
    exact h
  · have hge : 128 ≤ r := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
lemma live_renameW {T k S} (h : Live T k S) (hS : ∀ a ∈ S, a < 2^128) (f : Row → Row)
    (onto : Function.Surjective f) : Live (renameW f T) k (S.image (renameW f)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hT⟩ := h
    have hTlt : T < 2^128 := hS T (by simp)
    refine ⟨by simp, fun hz => hT (renameW_inj f onto hTlt (by decide) (hz.trans (renameW_zero f).symm))⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, fresh, tail⟩ := h
    have halt : a < 2^128 := hS a (by simp)
    have hblt : b < 2^128 := hS b (by simp)
    have hUlt : ∀ x ∈ U, x < 2^128 := fun x hx => hS x (by simp [hx])
    have hzlt : bin d a b < 2^128 := bin_lt d a b halt hblt
    have htail_lt : ∀ x ∈ insert (bin d a b) U, x < 2^128 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exact hzlt; exact hUlt x hx
    have nr := ih tail htail_lt
    simp only [Finset.image_insert, renameW_bin] at nr ⊢
    refine ⟨U.image (renameW f), renameW f a, renameW f b, d, hd, rfl,
      fun hz => ha (renameW_inj f onto halt (by decide) (hz.trans (renameW_zero f).symm)),
      fun hz => hb (renameW_inj f onto hblt (by decide) (hz.trans (renameW_zero f).symm)),
      fun heq => hab (renameW_inj f onto halt hblt heq), ?_, nr⟩
    intro hm
    rw [← renameW_bin] at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt halt heq]; simp)
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt hblt heq]; simp)
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
    exact fresh (by rw [renameW_inj f onto hzlt (hUlt x hx) heq.symm]; simp [hx])
lemma wmass_append (a b : List Wire) : wmass (a ++ b) = wmass a + wmass b := by simp [wmass]
lemma wmass_consts (xs : List Wire) (hc : ∀ x ∈ xs, Constant x) : wmass xs = xs.length := by
  classical
  induction xs with
  | nil => simp [wmass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [wmass, List.map_cons, List.sum_cons, List.length_cons, wcost, ha, ite_true]
    have := ih (fun x hx => hc x (by simp [hx]))
    simp only [wmass] at this
    omega
lemma lower_slice {roots other : List Nat} {T G : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^128 ∧ a.testBit 0 = false)
    (hG0 : G ≠ 0) (hGlt : G < 2^128) (hGb0 : G.testBit 0 = false)
    (f : Row → Row) (eq : renameW f T = G)
    (covered : ∀ a ∈ roots, Avail (other.map obs) (restrictW f (obs a)))
    (singles : Finset Nat) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (restrictW f (obs a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left (by rwa [hnormT])
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id roots]
    exact List.map_congr_left fun a ha' => normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have subS : singles ⊆ S := fun a hs => raw_required run roots a sub (necessary a hs)
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb he => ?_⟩
    subst b; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have gc : restrictW f (obs T) = obs G := (obs_renameW f T).symm.trans (congrArg obs eq)
  have hsup : Supply (other.map obs) ((front.map obs).map (restrictW f)) := by
    intro v hv
    obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
    exact covered a (sub a (fe ▸ List.mem_toFinset.mpr ha'))
  obtain ⟨q, next, hq, hav, hbound⟩ :=
    contraction (gc ▸ obs_not_const hG0 hGlt hGb0) (restrict_run f (live_to_run run front nd fe))
      (other.map obs) (show Reach (other.map obs) 0 (other.map obs) from rfl) hsup
  have hlo := prior q next hq (gc ▸ hav)
  have hmass : singles.card ≤ wmass ((front.map obs).map (restrictW f)) := by
    simp only [front, List.map_append, wmass_append]
    let xs := (singles.toList.map obs).map (restrictW f)
    have hc : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
      exact constant a (Finset.mem_toList.mp ha')
    have hlen := wmass_consts xs hc
    simp only [xs, List.length_map, Finset.length_toList] at hlen
    change singles.card ≤ wmass xs + _
    rw [← hlen]
    exact Nat.le_add_right _ _
  have := hbound
  omega
def VAR (i : Nat) : Nat :=
  match i with
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000
  | _ => 0
def ALL128 : Nat := 0xffffffffffffffffffffffffffffffff
def swapRow (i j : Nat) (r : Row) : Row :=
  let bi := r.val.testBit i
  let bj := r.val.testBit j
  if bi == bj then r
  else ⟨(r.val ^^^ (1 <<< i) ^^^ (1 <<< j)) % 128, Nat.mod_lt _ (by decide)⟩
def swapWord (i j : Nat) (w : Nat) : Nat :=
  let a := VAR i
  let b := VAR j
  let m10 := a ^^^ (a &&& b)
  let m01 := b ^^^ (a &&& b)
  let msame := ALL128 ^^^ (m10 ||| m01)
  let d := (1 <<< j) - (1 <<< i)
  (w &&& msame) ||| ((w &&& m10) <<< d) ||| ((w &&& m01) >>> d)
def permRow (swaps : List (Nat × Nat)) (r : Row) : Row :=
  swaps.foldl (fun x p => swapRow p.1 p.2 x) r
def permWord (swaps : List (Nat × Nat)) (w : Nat) : Nat :=
  swaps.foldr (fun p x => swapWord p.1 p.2 x) w
lemma swapRow_invol (i j : Nat) (hi : i < 7) (hj : j < 7) (r : Row) :
    swapRow i j (swapRow i j r) = r := by
  revert r
  interval_cases i <;> interval_cases j <;> decide +kernel
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) (hw : w < 2^128) (r : Row) :
    (swapWord i j w).testBit r.val = w.testBit (swapRow i j r).val := by
  have hi : i < 7 := by omega
  have hspec : ∀ r : Row,
      let a := VAR i; let b := VAR j
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL128 ^^^ (m10 ||| m01)
      let d := (1 <<< j) - (1 <<< i)
      (msame.testBit r.val = true → (swapRow i j r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i j r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i j r).val = r.val + d)) := by
    revert r; interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have hr := hspec r
  simp only [swapWord, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm]
  cases hms : (ALL128 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))).testBit r.val with
  | true =>
    obtain ⟨heq, h10, h01⟩ := hr.1 hms
    rw [heq]
    by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
    · simp [hd, h10 hd, h01]
    · simp [hd, h01]
  | false =>
    rcases hr.2 hms with ⟨hd, h10, heq, h01⟩ | ⟨h10, h01, heq⟩
    · simp [hd, h10, heq, h01]
    · by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
      · simp [hd, h10 hd, h01, heq]
      · simp [hd, h01, heq]
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) : swapWord i j w < 2^128 := by
  have hi : i < 7 := by omega
  have h1 : (ALL128 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^128 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  unfold swapWord
  have e1 : (w &&& (ALL128 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j))))) < 2^128 :=
    Nat.lt_of_le_of_lt Nat.and_le_right h1
  have e2 : ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i))) < 2^128 := by
    have hle : (w &&& (VAR i ^^^ (VAR i &&& VAR j))) ≤ (VAR i ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR i ^^^ (VAR i &&& VAR j))) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftLeft_eq _ _
      _ ≤ (VAR i ^^^ (VAR i &&& VAR j)) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.mul_le_mul_right _ hle
      _ = ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) := (Nat.shiftLeft_eq _ _).symm
      _ < 2^128 := h2
  have e3 : ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i))) < 2^128 := by
    have hle : (w &&& (VAR j ^^^ (VAR i &&& VAR j))) ≤ (VAR j ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR j ^^^ (VAR i &&& VAR j))) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftRight_eq_div_pow _ _
      _ ≤ (VAR j ^^^ (VAR i &&& VAR j)) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.div_le_div_right hle
      _ = ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) := (Nat.shiftRight_eq_div_pow _ _).symm
      _ < 2^128 := h3
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow e1 e2) e3
lemma swapWord_eq_renameW (i j : Nat) (hij : i < j) (hj : j < 7) (w : Nat) (hw : w < 2^128) :
    swapWord i j w = renameW (swapRow i j) w := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · rw [swapWord_testBit i j hij hj w hw ⟨r, hr⟩, ← testBit_renameW (swapRow i j) w ⟨r, hr⟩]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (swapWord_lt i j hij hj w) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
def swapsValid (swaps : List (Nat × Nat)) : Bool :=
  swaps.all fun p => decide (p.1 < p.2) && decide (p.2 < 7)
lemma permWord_eq_renameW (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (w : Nat) (hw : w < 2^128) : permWord swaps w = renameW (permRow swaps) w := by
  induction swaps generalizing w with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 128
    · exact (testBit_renameW (permRow []) w ⟨r, hr⟩).symm
    · rw [show permWord [] w = w from rfl,
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ihw := ih hv.2 w hw
    have hlt : permWord ps w < 2^128 := ihw ▸ renameW_lt _ w
    change swapWord p.1 p.2 (permWord ps w) = renameW (permRow (p :: ps)) w
    rw [swapWord_eq_renameW p.1 p.2 hv.1.1 hv.1.2 _ hlt, ihw]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 128
    · rw [testBit_renameW _ _ ⟨r, hr⟩, testBit_renameW _ _ (swapRow p.1 p.2 ⟨r, hr⟩), testBit_renameW _ _ ⟨r, hr⟩]
      rfl
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
lemma permRow_surj (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) :
    Function.Surjective (permRow swaps) := by
  induction swaps with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro r
    obtain ⟨q, hq⟩ := ih hv.2 r
    refine ⟨swapRow p.1 p.2 q, ?_⟩
    change permRow ps (swapRow p.1 p.2 (swapRow p.1 p.2 q)) = r
    rw [swapRow_invol p.1 p.2 (by omega) hv.1.2, hq]
lemma permRow_rev_cancel (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) (r : Row) :
    permRow swaps.reverse (permRow swaps r) = r := by
  induction swaps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
        swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
      simp [permRow, List.reverse_cons, List.foldl_append]
    rw [h1, ih hv.2, swapRow_invol p.1 p.2 (by omega) hv.1.2]
lemma rotate_impossible {T n : Nat} {ws : List Nat} (hi : Impossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^128) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^128) :
    Impossible T n (ws.map (permWord swaps)).toFinset := by
  intro k hk run
  have hr : ∀ a ∈ (ws.map (permWord swaps)).toFinset, a < 2^128 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [permWord_eq_renameW swaps hv x (hw x hx)]
    exact renameW_lt _ x
  have hvr : swapsValid swaps.reverse = true := by
    simp only [swapsValid, List.all_reverse]; exact hv
  have hinv_row2 : ∀ r : Row, permRow swaps (permRow swaps.reverse r) = r := by
    intro r; simpa using permRow_rev_cancel swaps.reverse hvr r
  have hinv_word : ∀ x : Nat, x < 2^128 → renameW (permRow swaps.reverse) (permWord swaps x) = x := by
    intro x hx
    rw [permWord_eq_renameW swaps hv x hx]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hrr : r < 128
    · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  have run' := live_renameW run hr (permRow swaps.reverse) (permRow_surj swaps.reverse hvr)
  have hT' : renameW (permRow swaps.reverse) T = T := by
    conv_lhs => rw [← hfix]
    exact hinv_word T hT
  have hS' : (ws.map (permWord swaps)).toFinset.image (renameW (permRow swaps.reverse)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hinv_word x (hw x hx)]
    · intro ha
      exact ⟨permWord swaps a, ⟨a, ha, rfl⟩, hinv_word a (hw a ha)⟩
  rw [hT', hS'] at run'
  exact hi k hk run'
abbrev Decor := Nat × Nat × Nat
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1, bin d x.2.1 y.2.1, bin d x.2.2 y.2.2)
def dsep (x : Decor) : Nat := x.2.1 ^^^ x.2.2
def projBits (rows : List Nat) (w : Nat) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
lemma testBit_projBits (rows : List Nat) (w i : Nat) :
    (projBits rows w).testBit i = match rows[i]? with | none => false | some r => w.testBit r := by
  induction rows generalizing i with
  | nil => simp [projBits]
  | cons r rs ih =>
    simp only [projBits, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Nat.not_le.mpr (by decide : 0 < 1)]
      cases w.testBit r <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      have h0 : (if w.testBit r then (1 : Nat) else 0).testBit (i + 1) = false := by
        cases w.testBit r
        · simp
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i + 1)))
      rw [h0, Bool.or_false]
      exact ih i
lemma projBits_bin (rows : List Nat) (d a b : Nat) :
    projBits rows (bin d a b) = bin d (projBits rows a) (projBits rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_projBits, testBit_bin, testBit_projBits, testBit_projBits]
  cases rows[i]? with
  | none => rcases d with _ | _ | _ | d <;> rfl
  | some r => exact testBit_bin d a b r
def faithful (pos neg : List Nat) (x : Decor) : Prop :=
  x.2.1 = projBits pos x.1 ∧ x.2.2 = projBits neg x.1
lemma faithful_bin {pos neg x y} (d : Nat) (hx : faithful pos neg x) (hy : faithful pos neg y) :
    faithful pos neg (dbin d x y) :=
  ⟨by rw [dbin, hx.1, hy.1, projBits_bin], by rw [dbin, hx.2, hy.2, projBits_bin]⟩
def goodPairs (T : Nat) (pos neg : List Nat) : Prop :=
  pos.length = neg.length ∧ ∀ i < pos.length,
    T.testBit (pos.getD i 0) = true ∧ T.testBit (neg.getD i 0) = false
def fullMask (n : Nat) : Nat := (1 <<< n) - 1
abbrev Cov := Nat × Nat × Nat
def addCov (z : Nat) (c : Cov) : Cov :=
  (z ||| c.1, (z ^^^ (z &&& c.1)) ||| (c.2.1 ^^^ (c.2.1 &&& z)),
   (z &&& c.2.1) ||| (c.2.2 ^^^ (c.2.2 &&& z)))
def coverage (v : List Decor) : Cov := v.foldr (fun a c => addCov (dsep a) c) (0, 0, 0)
def takeOne (c : Cov) (a : Nat) : Nat := c.1 ^^^ (c.1 &&& (c.2.1 &&& a))
def takeTwo (c : Cov) (a b : Nat) : Nat :=
  c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
lemma cov_one (c : Cov) (a : Nat) : takeOne (addCov a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOne, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl
lemma cov_two (c : Cov) (a b : Nat) : takeTwo (addCov a (addCov b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwo, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
lemma addCov_swap (c : Cov) (a b : Nat) : addCov a (addCov b c) = addCov b (addCov a c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [addCov, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
  · apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] <;>
      cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
lemma cov_perm {l r : List Decor} (h : l.Perm r) : coverage l = coverage r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (dsep a)) ih
  | swap _ _ _ => exact addCov_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
def delOne (ws : List Decor) (a : Decor) (k : Bool) : List Decor := if k then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) : List Decor := delOne (delOne ws a ka) b kb
def restCov (c : Cov) (a b : Nat) (ka kb : Bool) : Nat :=
  if ka then (if kb then c.1 else takeOne c b) else if kb then takeOne c a else takeTwo c a b
lemma cov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (coverage (delOne ws a k)).1 = if k then (coverage ws).1 else takeOne (coverage ws) (dsep a) := by
  cases k
  · change (coverage (ws.erase a)).1 = _
    rw [cov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
lemma cov_delTwo {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (coverage (delTwo ws a b ka kb)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb := by
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hbm))
    change (coverage ((ws.erase a).erase b)).1 = takeTwo (coverage ws) _ _
    rw [cov_perm hp]
    exact (cov_two _ _ _).symm
  · exact cov_delOne a ha false
  · exact cov_delOne b hb false
  · rfl
lemma cov_testBit (ws : List Decor) (i : Nat) :
    (coverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (dsep x).testBit i = true := by
  induction ws with
  | nil => simp [coverage]
  | cons a ws ih =>
    change (dsep a ||| (coverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
lemma cov_required {T k pos neg} {ws : List Decor}
    (gp : goodPairs T pos neg) (hf : ∀ x ∈ ws, faithful pos neg x)
    (h : Live T k (ws.map Prod.fst).toFinset) :
    ((coverage ws).1 &&& fullMask pos.length) = fullMask pos.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hfm : (fullMask pos.length).testBit i = decide (i < pos.length) := by
    simp [fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · have ⟨hp, hn⟩ := gp.2 i hi
    have hsep : T.testBit (pos.getD i 0) ≠ T.testBit (neg.getD i 0) := by rw [hp, hn]; decide
    obtain ⟨v, hv, hvd⟩ := live_sep h hsep
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hfx := hf x hx
    have hpi : pos[i]? = some (pos.getD i 0) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hni : neg[i]? = some (neg.getD i 0) := by
      have hi' : i < neg.length := gp.1 ▸ hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hbit : (dsep x).testBit i = true := by
      simp only [dsep, Nat.testBit_xor, hfx.1, hfx.2, testBit_projBits, hpi, hni]
      have h12 : x.1.testBit (pos.getD i 0) ≠ x.1.testBit (neg.getD i 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        exact hvd
      cases h1 : x.1.testBit (pos.getD i 0) <;> cases h2 : x.1.testBit (neg.getD i 0)
      · exact absurd (h1.trans h2.symm) h12
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) h12
    have hc := (cov_testBit ws i).mpr ⟨x, hx, hbit⟩
    simp [hfm, hi, hc]
  · simp [hfm, hi]
def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs
def sortNats : List Nat → List Nat
  | [] => []
  | a :: bs => insertNat a (sortNats bs)
lemma insertNat_perm (a : Nat) (l : List Nat) : (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [insertNat, h]
    · exact by simpa [insertNat, h] using (List.Perm.cons b ih).trans (.swap a b bs)
lemma sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a bs ih => exact (insertNat_perm a (sortNats bs)).trans (.cons a ih)
lemma sortNats_toFinset (l : List Nat) : (sortNats l).toFinset = l.toFinset := by
  ext x; simpa only [List.mem_toFinset] using (sortNats_perm l).mem_iff
def childTwo (ws : List Nat) (a b d : Nat) (ka kb : Bool) : List Nat :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma erase_toFinset {l : List Nat} (nd : l.Nodup) (a : Nat) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [nd.mem_erase_iff]
lemma enum_step {T cap : Nat} {ws : List Nat} (nd : ws.Nodup) (out : T ∉ ws)
    (stepOK : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d < 4, ∀ ka kb : Bool,
      a ≠ b → bin d a b ≠ 0 → bin d a b ∉ ws → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k hk h
  cases k with
  | zero =>
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  | succ k =>
    obtain ⟨U, a, b, d, hd, he, _, _, hab, hf, tail⟩ := h
    have am : a ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self a _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have fresh : bin d a b ∉ ws := fun hm => hf (he ▸ List.mem_toFinset.mpr hm)
    have hnz : bin d a b ≠ 0 := live_nonzero tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b from rfl, erase_toFinset (nd.erase _) b, erase_toFinset nd a]
    have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
      cases c <;> simp [kept]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kf, kf, er, he]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (nd.erase _).erase _
    have ar : a ∉ rest := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (nd.erase a).not_mem_erase
    have nk := kept_nodup kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have ndc : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr hm))),
        kept_nodup ka a _ nk ax⟩
    have eqc : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have hlen : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup ndc, eqc]; omega
    exact stepOK a am b bm d hd ka kb hab hnz fresh hlen k (by omega) (eqc.symm ▸ tail)
lemma delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k; exact List.erase_sublist; exact List.Sublist.refl _
lemma delTwo_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
lemma delTwo_len (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
  cases ka <;> cases kb <;> simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]
lemma unique_fst {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (eq : a.1 = b.1) : a = b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn (eq ▸ List.mem_map_of_mem hb')).elim
    · exact (hn (eq.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih ht ha' hb'
lemma delTwo_map_toFinset {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1) (d : Nat) (ka kb : Bool) :
    ((dbin d a b).1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  have wn : ws.Nodup := nd.of_map
  have dn : (delOne ws a ka).Nodup := wn.sublist (delOne_sub ws a ka)
  have m1 (l : List Decor) (hl : l.Nodup) (x y : Decor) (c : Bool) :
      y ∈ delOne l x c ↔ y ∈ l ∧ (y ≠ x ∨ c = true) := by
    cases c <;> simp [delOne, hl.mem_erase_iff, and_comm]
  have km (v : Nat) : v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
      v ∈ ws.map Prod.fst ∧ (v ≠ a.1 ∨ ka = true) ∧ (v ≠ b.1 ∨ kb = true) := by
    simp only [delTwo, List.mem_map, m1 _ wn, m1 _ dn]
    constructor
    · rintro ⟨w, ⟨⟨hw, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, h1.imp (fun h e => h (unique_fst nd hw ha e)) id,
        h2.imp (fun h e => h (unique_fst nd hw hb e)) id⟩
    · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, ⟨⟨hw, h1.imp (fun h e => h (congrArg Prod.fst e)) id⟩,
        h2.imp (fun h e => h (congrArg Prod.fst e)) id⟩, rfl⟩
  have av := List.mem_map_of_mem (f := Prod.fst) ha
  have bv := List.mem_map_of_mem (f := Prod.fst) hb
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (v : Nat) : v ∈ kept c x l ↔ (v = x ∧ c = true) ∨ v ∈ l := by
    cases c <;> simp [kept]
  ext v
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, km, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, dbin]
  by_cases va : v = a.1 <;> by_cases vb : v = b.1 <;> cases ka <;> cases kb <;> simp_all
lemma childTwo_swap (v : List Nat) (nd : v.Nodup) (a b : Nat) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (y : Nat) : y ∈ kept c x l ↔ (y = x ∧ c = true) ∨ y ∈ l := by
    cases c <;> simp [kept]
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, bin_comm_flip d hd a b]
  tauto
def varsOf (m : Nat) : List Nat :=
  (List.range 7).filterMap fun i => if m.testBit i then some (VAR i) else none
def subcube (z o : Nat) : Nat :=
  (List.range 128).foldr (fun r acc =>
    if (r &&& z == 0) && (r &&& o == o) then acc ||| (1 <<< r) else acc) 0
def fixWord (z o w : Nat) : Nat :=
  (List.range 128).foldr (fun r acc =>
    let fr := ((r &&& (127 ^^^ z)) ||| o) % 128
    if w.testBit fr then acc ||| (1 <<< r) else acc) 0
lemma testBit_foldr_bits (p : Nat → Bool) (l : List Nat) (r : Nat) :
    (l.foldr (fun i acc => if p i then acc ||| (1 <<< i) else acc) 0).testBit r =
      (decide (r ∈ l) && p r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hra : r = a
      · subst hra; simp [hpa]
      · have h1 : (decide (a ≤ r) && (1 : Nat).testBit (r - a)) = false := by
          by_cases hle : a ≤ r
          · have hpos : r - a ≠ 0 := by omega
            simp only [hle, decide_true, Bool.true_and]
            exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r - a)))
          · simp [hle]
        simp [h1, hra]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases hra : r = a
      · subst hra; simp [hpf]
      · simp [hra]
lemma fixWord_eq_renameW (z o w : Nat) : fixWord z o w = renameW (fixRow z o) w := by
  apply Nat.eq_of_testBit_eq; intro r
  unfold fixWord
  rw [testBit_foldr_bits]
  by_cases hr : r < 128
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
lemma subcube_fixRow (z o : Nat) (hz : z < 128) (ho : o < 128) (hzo : (z &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow z o r).val = true := by
  unfold subcube
  rw [testBit_foldr_bits]
  have hmem : (fixRow z o r).val ∈ List.range 128 := List.mem_range.mpr (fixRow z o r).isLt
  simp only [hmem, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have h127 : ((r.val &&& (127 ^^^ z)) ||| o) < 128 := by
    have hr := r.isLt
    have hlt1 : (r.val &&& (127 ^^^ z)) < 128 := Nat.lt_of_le_of_lt Nat.and_le_left hr
    exact Nat.or_lt_two_pow (n := 7) hlt1 ho
  have hval : (fixRow z o r).val = ((r.val &&& (127 ^^^ z)) ||| o) := Nat.mod_eq_of_lt h127
  rw [hval]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    have hzi : (z.testBit i && o.testBit i) = false := by
      have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
    by_cases hi : i < 7
    · have h7 : (127 : Nat).testBit i = true := by interval_cases i <;> decide
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all [h7]
    · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)))
      simp [hzf]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases o.testBit i <;> simp
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 128) && decide (s < 128) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL128 || other.contains w
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL128]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 128 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^128) && !w.testBit 0
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^128 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^128) && !a.testBit 0
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^128 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def carryOK (swaps : List (Nat × Nat)) (roots1 : List Nat) (T1 : Nat) (roots2 : List Nat) (T2 : Nat) : Bool :=
  swapsValid swaps && checkProper T1 && checkRoots roots1 && checkProper T2 &&
    (permWord swaps T1 == T2) && roots1.all (fun a => freeIn roots2 (permWord swaps a))
lemma carry_of {swaps roots1 T1 roots2 T2 L} (ok : carryOK swaps roots1 T1 roots2 T2 = true)
    (hL : Lower roots2 T2 L) : Lower roots1 T1 L := by
  simp only [carryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hsv, hT1⟩, hR1⟩, hT2⟩, heq⟩, hcov⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT1
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hT2
  have hR1' := checkRoots_sound hR1
  have heq' : renameW (permRow swaps) T1 = T2 := (permWord_eq_renameW swaps hsv T1 p1b).symm.trans heq
  have hcov' : ∀ a ∈ roots1, Avail (roots2.map obs) (restrictW (permRow swaps) (obs a)) := fun a ha =>
    freeIn_sound (permWord_eq_renameW swaps hsv a (hR1' a ha).1 ▸ hcov a ha)
  simpa using lower_slice p1a p1b p1c hR1' p2a p2b p2c (permRow swaps) heq' hcov' ∅ (by simp) (by simp) L hL
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL128))
lemma lift_of {z o roots T other G essPairs L} (ok : liftCheck z o roots T other G essPairs = true)
    (hL : Lower other G L) : Lower roots T (L + essPairs.length) := by
  simp only [liftCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hT, hR⟩, hG⟩, hnd⟩, heq⟩, hcov⟩, hess⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hG
  have hR' := checkRoots_sound hR
  have heq' : renameW (fixRow z o) T = G := (fixWord_eq_renameW z o T).symm.trans heq
  have hcov' : ∀ a ∈ roots, Avail (other.map obs) (restrictW (fixRow z o) (obs a)) := fun a ha =>
    freeIn_sound ((fixWord_eq_renameW z o a).symm ▸ hcov a ha)
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hcard]
  apply lower_slice p1a p1b p1c hR' p2a p2b p2c (fixRow z o) heq' hcov' (essPairs.map Prod.fst).toFinset _ _ L hL
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm).1
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := (hess (v, r, s) hm).2
    simp only [Bool.or_eq_true, beq_iff_eq, fixWord_eq_renameW] at hc
    rw [← obs_renameW]
    rcases hc with h0 | h1
    · exact ⟨false, by rw [h0]; funext r'; simp [obs]⟩
    · exact ⟨true, by rw [h1]; funext r'; simp only [obs, ALL128]; have := r'.isLt; exact Nat.testBit_two_pow_sub_one 128 r'.val |> fun e => by simpa [this] using e⟩
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def autosCheck (T : Nat) (autos : List (List (Nat × Nat))) : Bool :=
  autos.all fun sw => swapsValid sw && (permWord sw T == T)
lemma autos_of {T autos} (ok : autosCheck T autos = true) :
    ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T := by
  simp only [autosCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^128)
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^128 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def forestRootCheck (roots : List Nat) (T : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    roots.all fun a => essPairs.any fun e => (e.1 == a) && checkEss1 T roots e.1 e.2.1 e.2.2
lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp
lemma forall_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hl x hx
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev NodeSpec := List Nat × List Nat × List Nat
lemma var_testBit (i : Fin 7) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
def sliceDirectCheck (z o zDead : Nat) (raw : List Nat) (T : Nat) (qRoots : List Nat) (qGoal : Nat) : Bool :=
  decide (z < 128) && decide (o < 128) && ((z &&& o) == 0) &&
    decide (zDead < 128) && (((z ||| zDead) &&& o) == 0) &&
    checkProper qGoal && checkRoots qRoots &&
    (fixWord (z ||| zDead) o T == qGoal) &&
    raw.all (fun a => freeIn qRoots (fixWord (z ||| zDead) o a))
lemma subcube_fixRow_sup (z o zDead : Nat) (hz : z < 128) (hd : zDead < 128) (ho : o < 128)
    (hzo : ((z ||| zDead) &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow (z ||| zDead) o r).val = true := by
  have hsub := subcube_fixRow (z ||| zDead) o (Nat.or_lt_two_pow (n := 7) hz hd) ho hzo r
  unfold subcube at hsub ⊢
  rw [testBit_foldr_bits] at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub ⊢
  refine ⟨hsub.1, ?_, hsub.2.2⟩
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun x => x.testBit i) hsub.2.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
  cases hfa : (fixRow (z ||| zDead) o r).val.testBit i <;> cases hzb : z.testBit i <;> simp_all
lemma slice_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcube z o) qL := by
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, ho⟩, _hzo0⟩, hd⟩, hzo⟩, hGp⟩, hQR⟩, heq⟩, hcov⟩ := ok
  have ⟨g0, glt, gb0⟩ := checkProper_sound hGp
  refine ⟨fixRow (z ||| zDead) o, qRoots, subcube_fixRow_sup z o zDead hz hd ho hzo,
    fun a ha => freeIn_sound ((fixWord_eq_renameW (z ||| zDead) o a).symm ▸ hcov a ha),
    by rw [← obs_renameW, ← fixWord_eq_renameW, heq]; exact obs_not_const g0 glt gb0, ?_⟩
  rw [← obs_renameW, ← fixWord_eq_renameW, heq]
  exact hPrior
def evalInput6 (r : Row) : Fin 6 → Bool := fun i => r.val.testBit i.val
def packInput6 (x : Fin 6 → Bool) : Row :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat +
    16 * (x 4).toNat + 32 * (x 5).toNat, by
    have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
    have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
    omega⟩
lemma evalInput6_packInput6 (x : Fin 6 → Bool) : evalInput6 (packInput6 x) = x := by
  funext i
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 6),
      ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat).testBit j.val) =
        ([b0, b1, b2, b3, b4, b5].getD j.val false) := by decide +kernel
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i
  fin_cases i <;> simpa [evalInput6, packInput6] using hi
lemma sum_eq_packInput6 (x : Fin 6 → Bool) :
    (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = (packInput6 x).val := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two, packInput6]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> decide
lemma testBit_rep64 (T6 : Nat) (hT6 : T6 < 2^64) (r : Row) :
    (T6 ||| (T6 <<< 64)).testBit r.val = T6.testBit (r.val % 64) := by
  have hr := r.isLt
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h64 : r.val < 64
  · have hn : ¬(64 ≤ r.val) := by omega
    rw [Nat.mod_eq_of_lt h64]
    simp [hn]
  · have hge : 64 ≤ r.val := by omega
    have hmod : r.val % 64 = r.val - 64 := by omega
    rw [hmod]
    have hhi : T6.testBit r.val = false → (T6.testBit r.val || (decide (64 ≤ r.val) && T6.testBit (r.val - 64))) = T6.testBit (r.val - 64) := by
      intro hf; simp [hf, hge]
    have hf : T6.testBit r.val = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hT6 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    exact hhi hf
lemma sw_extract_full_6 (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^128) (hTb0 : T.testBit 0 = false)
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (evalInput6 r)) = T.testBit r.val) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ varsOf 63 := by
  let seeds : List SWire := (varsOf 63).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^128 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hall : (varsOf 63).all (fun a => decide (a < 2^128) && !a.testBit 0) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^128 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (evalInput6 r) := by
    apply List.ext_getElem
    · simp only [seeds, List.length_map, List.length_ofFn]; decide
    · intro i hi1 hi2
      have hi6 : i < 6 := by simpa using hi2
      have hv : (varsOf 63)[i]? = some (VAR i) := by interval_cases i <;> decide
      simp only [List.getElem_map, List.getElem_ofFn, seeds, evalInput6, swRead, Bool.false_bne]
      have hget : (varsOf 63)[i]'(by simpa [seeds] using hi1) = VAR i := (List.getElem?_eq_some_iff.mp hv).2
      rw [hget]
      exact var_testBit ⟨i, by omega⟩ r
  have hev (r : Row) : swRead r.val out = T.testBit r.val := by
    have h1 := (swRead_get r.val final o).symm
    rw [show final = swExec gs seeds from rfl, swExec_read r.val gs seeds legal, hread_seeds r] at h1
    exact h1.trans (he r)
  have hout0 : out.1 = false := by
    have h0 := hev 0
    simp only [swRead, Fin.val_zero, hfinal_lt.2, hTb0, Bool.bne_false] at h0
    exact h0
  have hout2 : out.2 = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 128
    · have h := hev ⟨r, hr⟩; simpa [swRead, hout0] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]; exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub
lemma table2_of_lower (T6 : Nat) (hT6lt : T6 < 2^64)
    (hT0 : (T6 ||| (T6 <<< 64)) ≠ 0) (hTlt : (T6 ||| (T6 <<< 64)) < 2^128) (hTb0 : (T6 ||| (T6 <<< 64)).testBit 0 = false)
    (L : Nat) (hLow : Lower (varsOf 63) (T6 ||| (T6 <<< 64)) L)
    (wit : List Gate) (wo : Nat) (hwLen : wit.length ≤ L + 1)
    (hwMono : PEqualNP.MetaComplexity.Monotone2 ⟨wit, wo⟩)
    (hwEvalR : ∀ r : Row, Circuit.eval ⟨wit, wo⟩ (List.ofFn (evalInput6 r)) = (T6 ||| (T6 <<< 64)).testBit r.val)
    (s : ℕ)
    (hcs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit T6 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit T6 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  let T := T6 ||| (T6 <<< 64)
  obtain ⟨C, hfan, hsize, heval⟩ := hcs
  have hlegal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have ⟨hm, hl⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact ⟨hm, hl⟩
  by_cases hn : ∃ g ∈ C.gates, g.op = .not
  · have hlt : C.gates.countP isBin < C.gates.length := by
      apply Nat.lt_of_le_of_ne List.countP_le_length
      intro eq
      obtain ⟨g, hg, hop⟩ := hn
      have bad := List.countP_eq_length.mp eq g hg
      simp [isBin, hop] at bad
    have heR : ∀ r : Row, Circuit.eval ⟨C.gates, C.output⟩ (List.ofFn (evalInput6 r)) = T.testBit r.val := by
      intro r
      have h1 := heval (evalInput6 r)
      have hsum : (∑ i : Fin 6, if evalInput6 r i then 2 ^ (i : ℕ) else 0) = r.val % 64 := by
        rw [sum_eq_packInput6]
        have h : ∀ j : Row, (packInput6 (evalInput6 j)).val = j.val % 64 := by decide +kernel
        exact h r
      dsimp only at h1
      rw [hsum] at h1
      exact h1.trans (testBit_rep64 T6 hT6lt r).symm
    obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full_6 T hT0 hTlt hTb0 C.gates C.output hlegal heR
    have hrun := live_to_run hlive S.toList (Finset.nodup_toList S) (by simp)
    have hsup : Supply ((varsOf 63).map obs) (S.toList.map obs) := fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction (obs_not_const hT0 hTlt hTb0) hrun ((varsOf 63).map obs)
        (show Reach ((varsOf 63).map obs) 0 ((varsOf 63).map obs) from rfl) hsup
    have hlo := hLow q next hq hav
    have hwEval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wit, wo⟩ (List.ofFn x) = Nat.testBit T6 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
      intro x
      rw [← evalInput6_packInput6 x, hwEvalR (packInput6 x), testBit_rep64 T6 hT6lt (packInput6 x)]
      rw [evalInput6_packInput6 x, sum_eq_packInput6 x]
      have hlt64 : (packInput6 x).val < 64 := by
        have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
        have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5)
        simp only [packInput6]; omega
      rw [Nat.mod_eq_of_lt hlt64]
    have hcsz : C.size = C.gates.length := rfl
    refine ⟨⟨wit, wo⟩, hwMono, ?_, hwEval⟩
    change wit.length ≤ s
    omega
  · refine ⟨C, ?_, hsize, heval⟩
    intro g hg
    have ⟨hm, hl⟩ := hlegal g hg
    refine ⟨?_, hl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hm with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn ⟨g, hg, h⟩).elim
inductive BT (α : Type) where
  | empty : BT α
  | leaf : α → BT α
  | node : BT α → BT α → BT α
def btGet {α : Type} (d : α) : BT α → Nat → α
  | .empty, _ => d
  | .leaf x, _ => x
  | .node l r, i => if i &&& 1 == 0 then btGet d l (i >>> 1) else btGet d r (i >>> 1)
def btSet {α : Type} : Nat → BT α → Nat → α → BT α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, i, v =>
    if i &&& 1 == 0 then .node (btSet d .empty (i >>> 1) v) .empty
    else .node .empty (btSet d .empty (i >>> 1) v)
  | d + 1, .leaf x, i, v =>
    if i &&& 1 == 0 then .node (btSet d (.leaf x) (i >>> 1) v) .empty
    else .node .empty (btSet d (.leaf x) (i >>> 1) v)
  | d + 1, .node l r, i, v =>
    if i &&& 1 == 0 then .node (btSet d l (i >>> 1) v) r
    else .node l (btSet d r (i >>> 1) v)
def btUpdate {α : Type} (d0 : α) : Nat → BT α → Nat → (α → α) → BT α
  | 0, .leaf x, _, f => .leaf (f x)
  | 0, _, _, f => .leaf (f d0)
  | d + 1, .empty, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d .empty (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d .empty (i >>> 1) f)
  | d + 1, .leaf x, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d (.leaf x) (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d (.leaf x) (i >>> 1) f)
  | d + 1, .node l r, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d l (i >>> 1) f) r
    else .node l (btUpdate d0 d r (i >>> 1) f)
def btAll {α : Type} (P : α → Prop) : BT α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => btAll P l ∧ btAll P r
lemma btAll_get {α : Type} {P : α → Prop} {d : α} {t : BT α} (ht : btAll P t) (hd : P d) (i : Nat) :
    P (btGet d t i) := by
  induction t generalizing i with
  | empty => exact hd
  | leaf x => exact ht
  | node l r ihl ihr =>
    unfold btGet
    split
    · exact ihl ht.1 _
    · exact ihr ht.2 _
lemma btAll_set {α : Type} {P : α → Prop} {depth : Nat} {t : BT α} {i : Nat} {v : α}
    (ht : btAll P t) (hv : P v) : btAll P (btSet depth t i v) := by
  induction depth generalizing t i with
  | zero => exact hv
  | succ d ih =>
    cases t with
    | empty =>
      unfold btSet; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btSet; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btSet; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
lemma btAll_update {α : Type} {P : α → Prop} {d0 : α} {depth : Nat} {t : BT α} {i : Nat} {f : α → α}
    (ht : btAll P t) (hd0 : P d0) (hf : ∀ x, P x → P (f x)) : btAll P (btUpdate d0 depth t i f) := by
  induction depth generalizing t i with
  | zero =>
    cases t with
    | leaf x => exact hf x ht
    | empty => exact hf d0 hd0
    | node _ _ => exact hf d0 hd0
  | succ d ih =>
    cases t with
    | empty =>
      unfold btUpdate; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btUpdate; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btUpdate; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
def btOfList {α : Type} (depth : Nat) (l : List α) : BT α :=
  (l.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) (0, BT.empty)).2
lemma btAll_ofList {α : Type} {P : α → Prop} {depth : Nat} {l : List α}
    (h : ∀ x ∈ l, P x) : btAll P (btOfList depth l) := by
  unfold btOfList
  have hgo : ∀ (xs : List α) (acc : Nat × BT α),
      (∀ x ∈ xs, P x) → btAll P acc.2 →
      btAll P (xs.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) acc).2 := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hx hacc
      exact ih (acc.1 + 1, btSet depth acc.2 acc.1 x)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (btAll_set hacc (hx x (List.mem_cons_self ..)))
  exact hgo l (0, BT.empty) h trivial
def fastBitMask (z o i : Nat) : Nat :=
  if z.testBit i then ALL128 ^^^ VAR i else if o.testBit i then VAR i else ALL128
def subcubeFast (z o : Nat) : Nat :=
  fastBitMask z o 0 &&& fastBitMask z o 1 &&& fastBitMask z o 2 &&&
  fastBitMask z o 3 &&& fastBitMask z o 4 &&& fastBitMask z o 5 &&& fastBitMask z o 6
lemma fastBitMask_testBit (z o i : Nat) (hi : i < 7) (r : Row) :
    (fastBitMask z o i).testBit r.val =
      (if z.testBit i then !(r.val.testBit i) else if o.testBit i then r.val.testBit i else true) := by
  have hall : ALL128.testBit r.val = true := by
    simp only [ALL128]; have hr := r.isLt; simpa [hr] using Nat.testBit_two_pow_sub_one 128 r.val
  have hvar : (VAR i).testBit r.val = r.val.testBit i := var_testBit ⟨i, hi⟩ r
  unfold fastBitMask
  split
  · simp [Nat.testBit_xor, hall, hvar]
  · split
    · exact hvar
    · exact hall
lemma subcubeFast_eq_subcube (z o : Nat) (hz : z < 128) (ho : o < 128) (hzo : (z &&& o) = 0) :
    subcubeFast z o = subcube z o := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 128
  · have hsub : (subcube z o).testBit r = ((r &&& z == 0) && (r &&& o == o)) := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and,
      fastBitMask_testBit z o 0 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 1 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 2 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 3 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 4 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 5 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 6 (by decide) ⟨r, hr⟩]
    have hbit (i : Nat) (hi : i < 7) :
        ((r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i) ↔
          (if z.testBit i then !r.testBit i else if o.testBit i then r.testBit i else true) = true := by
      have hzi : (z.testBit i && o.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
      simp only [Nat.testBit_and]
      cases hz' : z.testBit i <;> cases ho' : o.testBit i <;> cases hr' : r.testBit i <;> simp_all
    have heq_iff : (((r &&& z == 0) && (r &&& o == o)) = true) ↔
        ∀ i < 7, (r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ i _; rw [h1, h2, Nat.zero_testBit]; exact ⟨rfl, rfl⟩
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < 7
          · exact (h i hi).1
          · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)))
            simp [Nat.testBit_and, hzf]
        · apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < 7
          · exact (h i hi).2
          · have hof : o.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)))
            simp [Nat.testBit_and, hof]
    apply Bool.eq_iff_iff.mpr
    rw [heq_iff]
    simp only [Bool.and_eq_true]
    constructor
    · intro h i hi
      have := hbit i hi
      interval_cases i <;> tauto
    · intro h
      refine ⟨⟨⟨⟨⟨⟨(hbit 0 (by decide)).mp (h 0 (by decide)), (hbit 1 (by decide)).mp (h 1 (by decide))⟩,
        (hbit 2 (by decide)).mp (h 2 (by decide))⟩, (hbit 3 (by decide)).mp (h 3 (by decide))⟩,
        (hbit 4 (by decide)).mp (h 4 (by decide))⟩, (hbit 5 (by decide)).mp (h 5 (by decide))⟩,
        (hbit 6 (by decide)).mp (h 6 (by decide))⟩
  · have hlt_f (i : Nat) : (fastBitMask z o i).testBit r = false := by
      have hle : 128 ≤ r := by omega
      have ha : ALL128 < 2^128 := by decide
      have hv : VAR i < 2^128 := by
        unfold VAR; rcases i with _ | _ | _ | _ | _ | _ | _ | _
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · change (0 : Nat) < 2^128; decide
      have hlt_m : fastBitMask z o i < 2^128 := by
        unfold fastBitMask; split
        · exact Nat.xor_lt_two_pow ha hv
        · split; exact hv; exact ha
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have hsub : (subcube z o).testBit r = false := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and, hlt_f]
    rfl
lemma slice_fast_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) qL := by
  have ok2 := ok
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o ok2.1.1.1.1.1.1.1.1 ok2.1.1.1.1.1.1.1.2 ok2.1.1.1.1.1.1.2]
  exact slice_direct ok hPrior
def hashWs64 (ws : List Nat) : Nat :=
  (ws.foldl (fun h w => h + (w % 1000003) * 31) 0) &&& 63
def bucketContainsBT (bks : BT (List (List Nat))) (ws : List Nat) : Bool :=
  let s := sortNats ws
  (btGet [] bks (hashWs64 s)).contains s
def closeChildBT (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let ws := choiceVal op :: rest
  pools.any (fun c => scalarPoolCut c k rest op) ||
    autos.any (fun sw => bucketContainsBT prevBks (ws.map (permWord sw)))
lemma closeChildBT_sound {raw T pools autos prevBks k rest op}
    (hT : T < 2^128)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun b => ∀ xs ∈ b, Impossible T k xs.toFinset) prevBks)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^128)
    (h : closeChildBT pools autos prevBks k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChildBT, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hcut⟩ | ⟨sw, hsw, hhit⟩
  · exact scalarPoolCut_sound (hPools c hc) nd hcut
  · unfold bucketContainsBT at hhit
    have hmem := List.contains_iff_mem.mp hhit
    have hb : ∀ xs ∈ btGet [] prevBks (hashWs64 (sortNats ((choiceVal op :: rest).map (permWord sw)))),
        Impossible T k xs.toFinset :=
      btAll_get hPrev (fun _ hx => (List.not_mem_nil hx).elim) _
    have himp := hb _ hmem
    rw [sortNats_toFinset] at himp
    have ⟨hsv, hfix⟩ := hAutos sw hsw
    have hvr : swapsValid sw.reverse = true := by simp only [swapsValid, List.all_reverse]; exact hsv
    have hinv_row_gen : ∀ (l : List (Nat × Nat)), swapsValid l = true →
        ∀ r : Row, permRow l.reverse (permRow l r) = r := by
      intro l hl
      induction l with
      | nil => intro r; rfl
      | cons p ps ih =>
        simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        intro r
        have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
            swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
          simp [permRow, List.reverse_cons, List.foldl_append]
        rw [h1, ih hl.2, swapRow_invol p.1 p.2 (by omega) hl.1.2]
    have hinv_row2 : ∀ r : Row, permRow sw (permRow sw.reverse r) = r := by
      simpa using hinv_row_gen sw.reverse hvr
    have hinv_w : ∀ x : Nat, x < 2^128 → permWord sw.reverse (permWord sw x) = x := by
      intro x hx
      have h1 := permWord_eq_renameW sw hsv x hx
      have h2 := permWord_eq_renameW sw.reverse hvr (permWord sw x) (h1 ▸ renameW_lt _ x)
      rw [h2, h1]
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hrr : r < 128
      · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
    have hfixr : permWord sw.reverse T = T := by
      have := hinv_w T hT; rwa [hfix] at this
    have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^128 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [permWord_eq_renameW sw hsv x (hlt x hx)]
      exact renameW_lt _ x
    have hrot := rotate_impossible himp sw.reverse hvr hT hfixr hmap_lt
    have hback : (((choiceVal op :: rest).map (permWord sw)).map (permWord sw.reverse)) = (choiceVal op :: rest) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (choiceVal op :: rest)]
      exact List.map_congr_left fun x hx => hinv_w x (hlt x hx)
    rwa [hback] at hrot
abbrev FastPool := BoundPool × List Nat × Nat
def prepPool (vals : List Nat) (c : BoundPool) : Option FastPool :=
  let miss := vals.filter (fun w => !availM c.dom c.pm w)
  if miss.length > 2 then none
  else some (c, miss, vals.countP (isConstM c.dom))
def fastPoolCut (fp : FastPool) (k : Nat) (a b d : Nat) (ka kb : Bool) : Bool :=
  let c := fp.1
  let miss := fp.2.1
  let totC := fp.2.2
  if !miss.all (fun m => (!ka && m == a) || (!kb && m == b)) then false
  else
    let dropA := if !ka && isConstM c.dom a then 1 else 0
    let dropB := if !kb && isConstM c.dom b then 1 else 0
    let z := bin d a b
    let cRest := totC - dropA - dropB + (if isConstM c.dom z then 1 else 0)
    let zIn := availM c.dom c.pm z
    let extra := if zIn then 0 else 1
    decide (k + c.paid + extra < c.lb + cRest) && (zIn || choiceOK c.dom c.pm (d, a, b))
lemma countP_erase {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).countP p + (if p x then 1 else 0) = l.countP p := by
  have hp := List.perm_cons_erase hx
  have h1 := List.Perm.countP_eq p hp
  simp only [List.countP_cons] at h1
  omega
lemma countP_delTwo_fst (p : Nat → Bool) {ws : List Decor} {a b : Decor}
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map Prod.fst).countP p =
      (ws.map Prod.fst).countP p - (if !ka && p a.1 then 1 else 0) - (if !kb && p b.1 then 1 else 0) := by
  have hne : a ≠ b := fun e => hab (congrArg Prod.fst e)
  have hmap_erase : ∀ (l : List Decor) (x : Decor), (l.map Prod.fst).Nodup → x ∈ l →
      (l.erase x).map Prod.fst = (l.map Prod.fst).erase x.1 := by
    intro l x hnd hx
    induction l with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne1 : y.1 ≠ x.1 := by
          intro eq; apply hnd.1; rw [eq]
          exact List.mem_map_of_mem ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))
        have h1 : (y == x) = false := beq_false_of_ne hyx
        have h2 : (y.1 == x.1) = false := beq_false_of_ne hne1
        simp only [List.erase_cons, h1, h2, List.map_cons]
        exact congrArg (y.1 :: ·) (ih hnd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx)))
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne hne.symm).mpr hb
    have hnd1 : ((ws.erase a).map Prod.fst).Nodup := ((List.erase_sublist).map Prod.fst).nodup nd
    change (((ws.erase a).erase b).map Prod.fst).countP p = _
    rw [hmap_erase _ b hnd1 hbm, hmap_erase ws a nd ha]
    have ha1 : a.1 ∈ ws.map Prod.fst := List.mem_map_of_mem ha
    have hb1 : b.1 ∈ (ws.map Prod.fst).erase a.1 := (List.mem_erase_of_ne hab.symm).mpr (List.mem_map_of_mem hb)
    have c1 := countP_erase p ha1
    have c2 := countP_erase p hb1
    cases hpa : p a.1 <;> cases hpb : p b.1 <;> simp [hpa, hpb] at c1 c2 ⊢ <;> omega
  · change ((ws.erase a).map Prod.fst).countP p = _
    rw [hmap_erase ws a nd ha]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) ha)
    cases hpa : p a.1 <;> simp [hpa] at c1 ⊢ <;> omega
  · change ((ws.erase b).map Prod.fst).countP p = _
    rw [hmap_erase ws b nd hb]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) hb)
    cases hpb : p b.1 <;> simp [hpb] at c1 ⊢ <;> omega
  · simp [delTwo, delOne]
lemma fastPoolCut_sound {raw T ws a b d ka kb k c fp}
    (hP : ValidPool raw T c) (hprep : prepPool (ws.map Prod.fst) c = some fp)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1)
    (ndc : (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).Nodup)
    (hcut : fastPoolCut fp k a.1 b.1 d ka kb = true) :
    Impossible T k (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset := by
  unfold prepPool at hprep
  dsimp only at hprep
  split at hprep
  · simp at hprep
  · simp only [Option.some.injEq] at hprep
    subst hprep
    unfold fastPoolCut at hcut
    dsimp only at hcut
    split at hcut
    · simp at hcut
    · next hmiss =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_filter, Bool.not_eq_true'] at hmiss
      have hsub := (delTwo_sub ws a b ka kb).map Prod.fst
      have h_all_avail : ((delTwo ws a b ka kb).map Prod.fst).all (availM c.dom c.pm) = true := by
        rw [List.all_eq_true]; intro w hw
        by_contra hna
        have hnf : availM c.dom c.pm w = false := Bool.eq_false_iff.mpr hna
        have hmem_ws : w ∈ ws.map Prod.fst := hsub.subset hw
        have hm := hmiss w ⟨hmem_ws, hnf⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
        have hne_ab : a ≠ b := fun e => hab (congrArg Prod.fst e)
        have hnot_in : ∀ (x : Decor) (kx : Bool), kx = false → x ∈ ws → x.1 ∉ (delTwo ws a b ka kb).map Prod.fst → True := fun _ _ _ _ _ => trivial
        have hmem_del : ∀ u ∈ delTwo ws a b ka kb, u.1 = w → (ka = false → u ≠ a) ∧ (kb = false → u ≠ b) := by
          intro u hu _
          constructor
          · intro hka; subst hka
            have hsub1 : (delTwo ws a b false kb).Sublist (ws.erase a) := by
              cases kb <;> simp [delTwo, delOne, List.erase_sublist]
            have hu1 := hsub1.subset hu
            intro heq; subst heq
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            exact List.Nodup.not_mem_erase hnd_ws hu1
          · intro hkb; subst hkb
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            have hnd2 : (delOne ws a ka).Nodup := by cases ka; exact hnd_ws.erase a; exact hnd_ws
            have h2 := List.Nodup.not_mem_erase hnd2 (a := b)
            exact fun heq => h2 (heq ▸ hu)
        obtain ⟨u, hu, huw⟩ := List.mem_map.mp hw
        have ⟨hna', hnb'⟩ := hmem_del u hu huw
        rcases hm with ⟨hka, hwa⟩ | ⟨hkb, hwb⟩
        · have hu_eq : u = a := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) ha (huw.trans hwa)
          exact hna' hka hu_eq
        · have hu_eq : u = b := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) hb (huw.trans hwb)
          exact hnb' hkb hu_eq
      have hcnt := countP_delTwo_fst (isConstM c.dom) nd ha hb hab ka kb
      apply scalarPoolCut_sound (op := (d, a.1, b.1)) (rest := (delTwo ws a b ka kb).map Prod.fst) hP ndc
      unfold scalarPoolCut
      simp only [choiceVal, h_all_avail, Bool.true_and, Bool.and_true, List.countP_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hcut ⊢
      rw [hcnt]
      rcases hcut with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          cases hcz : isConstM c.dom (bin d a.1 b.1) <;>
          simp only [hz, hcz, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Bool.and_eq_true, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          simp only [hz, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] at h2 ⊢ <;>
          exact h2
def evalMoveBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat)))
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (dsep a) (dsep b) ka kb
    if ((rs ||| dsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
    if fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChildBT [] autos prevBks (cap - 1) rest (d, a.1, b.1)
def testPairBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := evalMoveBT cap n fmask ws cov fpools autos prevBks d a b z
  go false false && go true false && go false true && go true true
def testAllBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1, 2, 3].all (testPairBT cap n fmask ws cov fpools autos prevBks a b)) &&
      testAllBT cap n fmask ws cov fpools autos prevBks bs
lemma evalMoveBT_sound {raw T pos neg ws fpools autos prevBks cap a b d ka kb}
    (hT : T < 2^128) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^128)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (_hd : d < 4)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (hnz : bin d a.1 b.1 ≠ 0) (hfr : bin d a.1 b.1 ∉ ws.map Prod.fst)
    (test : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d a b (dbin d a b) ka kb = true) :
    Impossible T (cap - 1) ((dbin d a b :: delTwo ws a b ka kb).map Prod.fst).toFinset := by
  let z := dbin d a b
  let rest := delTwo ws a b ka kb
  let child := (z :: rest).map Prod.fst
  have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : child.Nodup := by
    simp only [child, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hfr ((sub.map Prod.fst).subset hm), (sub.map Prod.fst).nodup nd⟩
  have hltc : ∀ x ∈ child, x < 2^128 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bin_lt d a.1 b.1 (hlt a ha) (hlt b hb)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hlt w (sub.subset hw)
  have hnz_b : (z.1 == 0) = false := beq_false_of_ne hnz
  have hfr_b : (ws.any (fun v => v.1 == z.1)) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp h
    have hvz : v.1 = bin d a.1 b.1 := beq_iff_eq.mp heq
    exact hfr (hvz ▸ List.mem_map_of_mem hv)
  have hleq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
    have hdl := delTwo_len ws a b ka kb ha hb ne
    simp only [child, rest, List.length_map, List.length_cons]
    omega
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k + 1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have hlen : child.length ≤ cap := by omega
  have hcov := cov_required gp (ws := z :: rest)
    (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact faithful_bin d (hf a ha) (hf b hb); exact hf w (sub.subset hw)) h
  have hcov_eq : (coverage (z :: rest)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z := by
    change dsep z ||| (coverage rest).1 = _
    rw [cov_delTwo a b ha hb ne ka kb, Nat.or_comm]
  rw [hcov_eq] at hcov
  have hcov_b : (((restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z) &&& fullMask pos.length) != fullMask pos.length) = false := by
    simp [hcov]
  unfold evalMoveBT at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  have hab1 : a.1 ≠ b.1 := fun eq => ne (unique_fst nd ha hb eq)
  by_cases hfp : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = true
  · obtain ⟨fp, hmem, hcut⟩ := List.any_eq_true.mp hfp
    have ⟨hv, hpr⟩ := hPools fp hmem
    exact fastPoolCut_sound hv hpr nd ha hb hab1 ndc hcut k hk h
  · have hfp_f : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = false := Bool.eq_false_iff.mpr hfp
    simp only [hfp_f, Bool.false_eq_true, ↓reduceIte] at test
    exact closeChildBT_sound (raw := raw) (op := (d, a.1, b.1)) (rest := rest.map Prod.fst) hT (fun _ hm => (List.not_mem_nil hm).elim) hAutos hPrev ndc hltc test k hk h
lemma testAllBT_pair {cap n fmask ws cov fpools autos prevBks l}
    (h : testAllBT cap n fmask ws cov fpools autos prevBks l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks a b d = true) ∨
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [testAllBT, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
lemma nodeBT_sound {raw T pos neg ws fpools autos prevBks cap}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^128) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (checks : cap = 0 ∨ testAllBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  rcases checks with rfl | hcheck
  · intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  by_cases h0 : cap = 0
  · subst h0
    intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  have hcap : 0 < cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne hnz hfr _
  obtain ⟨a, haW, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hbW, rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
  have one (x y : Decor) (d' : Nat) (hd' : d' < 4) (hx : x ∈ ws) (hy : y ∈ ws) (nxy : x.1 ≠ y.1)
      (k1 k2 : Bool) (hnz' : bin d' x.1 y.1 ≠ 0) (hfr' : bin d' x.1 y.1 ∉ ws.map Prod.fst)
      (ht : testPairBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks x y d' = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d' x y (dbin d' x y) k1 k2 = true := by
      simp only [testPairBT, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
    exact evalMoveBT_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hAutos hPrev hnz' hfr' hem
  rcases testAllBT_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    have hfl := flipOp_lt hd
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d hd a.1 b.1 ▸ hnz) (bin_comm_flip d hd a.1 b.1 ▸ hfr) (hh _ hfl)
def buildWiresBT (depth : Nat) (base : List Decor) (steps : List (Nat × Nat × Nat)) : BT Decor :=
  let init := (base.length, btOfList depth base)
  (steps.foldl (fun p s =>
    let a := btGet (0, 0, 0) p.2 s.2.1
    let b := btGet (0, 0, 0) p.2 s.2.2
    (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 a b))) init).2
lemma buildWiresBT_faithful {depth pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^128) :
    btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) (buildWiresBT depth base steps) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^128 := ⟨faithful_zero pos neg, by decide⟩
  unfold buildWiresBT
  have h0 : btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) (btOfList depth base) := btAll_ofList hbase
  have hgo : ∀ (ss : List (Nat × Nat × Nat)) (acc : Nat × BT Decor),
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) acc.2 →
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^128)
        (ss.foldl (fun p s => (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 (btGet (0, 0, 0) p.2 s.2.1) (btGet (0, 0, 0) p.2 s.2.2)))) acc).2 := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s ss ih =>
      intro acc hacc
      have ha := btAll_get hacc hdef s.2.1
      have hb := btAll_get hacc hdef s.2.2
      exact ih _ (btAll_set hacc ⟨faithful_bin s.1 ha.1 hb.1, bin_lt s.1 _ _ ha.2 hb.2⟩)
  exact hgo steps (base.length, btOfList depth base) h0
def buildPoolsBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : List PoolSpec) : BT (Option BoundPool) :=
  btOfList pdepth (pspecs.map fun (slIdx, chIdxs) =>
    match btGet none slices slIdx with
    | none => none
    | some (dom, lb) =>
      let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
      materialize raw cs dom lb)
lemma buildPoolsBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))} {pspecs : List PoolSpec}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsBT pdepth W raw slices pspecs) := by
  apply btAll_ofList
  intro o ho c hc
  obtain ⟨⟨slIdx, chIdxs⟩, _, hmat⟩ := List.mem_map.mp ho
  dsimp only at hmat
  have hsl := btAll_get (d := none) hSlices (fun _ h => by simp at h) slIdx
  cases heq : btGet none slices slIdx with
  | none => rw [heq] at hmat; exact absurd (hmat.trans hc) (by simp)
  | some sl =>
    rw [heq] at hmat
    exact materialize_sound (hsl sl heq) (hmat.trans hc)
def checkNodeBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (ns : NodeSpec) : Bool :=
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  let vals := ws.map Prod.fst
  let fpools := ns.2.1.filterMap fun pIdx =>
    match btGet none poolTable pIdx with
    | none => none
    | some c => prepPool vals c
  let nodeAutos := ns.2.2.map fun aIdx => btGet [] autosTable aIdx
  decide vals.Nodup && !(vals.contains T) &&
    (k == 0 || testAllBT k ws.length fmask ws (coverage ws) fpools nodeAutos prevBks ws)
def checkNodesBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (nodes : List NodeSpec) : Bool :=
  nodes.all (checkNodeBT W T fmask poolTable autosTable prevBks k)
lemma checkNodeBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k ns}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (ok : checkNodeBT W T (fullMask pos.length) poolTable autosTable prevBks k ns = true) :
    Impossible T k ((ns.1.map fun idx => (btGet (0, 0, 0) W idx).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^128 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (btGet (0, 0, 0) W idx) ∧ (btGet (0, 0, 0) W idx).1 < 2^128 :=
    btAll_get hW hdef idx
  unfold checkNodeBT at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq] at ok
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  have hmap : ws.map Prod.fst = ns.1.map fun idx => (btGet (0, 0, 0) W idx).1 := by simp [ws, List.map_map, Function.comp_def]
  rw [← hmap]
  apply nodeBT_sound hT gp
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).1)
    ok.1.1
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).2)
    (of_decide_eq_false ok.1.2)
    (fun fp hfp => by
      obtain ⟨pIdx, _, hmat⟩ := List.mem_filterMap.mp hfp
      cases heq : btGet none poolTable pIdx with
      | none => simp [heq] at hmat
      | some c =>
        simp only [heq] at hmat
        have hvc := btAll_get hPoolTable (fun _ h => by simp at h) pIdx c heq
        have hfp_eq : fp.1 = c := by
          unfold prepPool at hmat
          dsimp only at hmat
          split at hmat
          · simp at hmat
          · simp only [Option.some.injEq] at hmat; rw [← hmat]
        rw [hfp_eq]
        exact ⟨hvc, hmat⟩)
    (fun sw hsw => by
      obtain ⟨aIdx, _, rfl⟩ := List.mem_map.mp hsw
      exact btAll_get hAutos ⟨rfl, rfl⟩ aIdx)
    hPrev ok.2
def nodeValsBT (W : BT Decor) (ns : NodeSpec) : List Nat :=
  sortNats (ns.1.map fun idx => (btGet (0, 0, 0) W idx).1)
def buildBucketsBT (W : BT Decor) (nodes : List NodeSpec) : BT (List (List Nat)) :=
  nodes.foldl (fun acc ns =>
    let xs := nodeValsBT W ns
    btUpdate [] 6 acc (hashWs64 xs) (fun b => if b.contains xs then b else xs :: b)) BT.empty
lemma buildBucketsBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k}
    {nodes : List NodeSpec}
    (hT : T < 2^128) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^128) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  have hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := fun ns hns => by
    unfold nodeValsBT; rw [sortNats_toFinset]
    exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
  clear hNodes
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
lemma lower_of_forestBT {roots T cap} {topBks : BT (List (List Nat))} {essPairs : List (Nat × Nat × Nat)}
    (ok : forestRootCheck roots T essPairs = true)
    (hTop : btAll (fun bk => ∀ xs ∈ bk, Impossible T cap xs.toFinset) topBks)
    (hRoot : bucketContainsBT topBks roots = true) :
    Lower roots T (cap + 1) := by
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hT, hR⟩, hess⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hEss' : ∀ a ∈ roots, Essential T roots a := fun a ha => by
    obtain ⟨⟨v, r, s⟩, _, rfl, he⟩ := hess a ha
    exact checkEss1_sound he
  have hImp : Impossible T cap (sortNats roots).toFinset := by
    unfold bucketContainsBT at hRoot
    exact btAll_get hTop (fun _ h => (List.not_mem_nil h).elim) _ _ (List.contains_iff_mem.mp hRoot)
  rw [sortNats_toFinset] at hImp
  exact lower_of_impossible p1 p2 p3 hR' hEss' hImp
def h2R : List Nat := varsOf 7
def h2G : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def h2Pos : List Nat := [5,6,3,3,6,5]
def h2Neg : List Nat := [4,4,1,2,2,1]
def h2Mask : Nat := fullMask 6
def h2Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccc,30,24),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,51,3)]
def h2Steps : List (Nat × Nat × Nat) := []
def h2W : BT Decor := buildWiresBT 2 h2Base h2Steps
def h2AutoList : List (List (Nat × Nat)) := [[]]
def h2Autos : BT (List (Nat × Nat)) := btOfList 1 h2AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2Pairs : goodPairs h2G h2Pos h2Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2BaseOk : ∀ x ∈ h2Base, faithful h2Pos h2Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2WOk : btAll (fun x => faithful h2Pos h2Neg x ∧ x.1 < 2^128) h2W := buildWiresBT_faithful h2BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h2G = h2G) h2Autos := btAll_ofList (autos_of (by decide +kernel))
def h2SliceList : List (Option (Nat × Nat)) := []
def h2Slices : BT (Option (Nat × Nat)) := btOfList 1 h2SliceList
def h2Specs : List PoolSpec := []
def h2Pools : BT (Option BoundPool) := buildPoolsBT 1 h2W h2R h2Slices h2Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h2R h2G p.1 p.2) h2Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h2R h2G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h2R h2G c) h2Pools := buildPoolsBT_sound h2SlicesOk
def h2Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h2G (3 - 1) xs.toFinset) h2Empty := trivial
def h2Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2Test3_0 : checkNodesBT h2W h2G h2Mask h2Pools h2Autos h2Empty 3 h2Block3_0 = true := by decide +kernel
def h2Nodes3 : List NodeSpec := h2Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2Check3 : checkNodesBT h2W h2G h2Mask h2Pools h2Autos h2Empty 3 h2Nodes3 = true := h2Test3_0
def h2Bucket3 : BT (List (List Nat)) := buildBucketsBT h2W h2Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h2G 3 xs.toFinset) h2Bucket3 := buildBucketsBT_sound (by decide) h2Pairs h2WOk h2PoolsOk h2AutosOk h2EmptyOk h2Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h2Bound : Lower h2R h2G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)]) (by decide +kernel) h2Bucket3Ok (by decide +kernel)
def h4R : List Nat := varsOf 39
def h4G : Nat := 0xe8e8e8e8c8c8c8c8e8e8e8e8c8c8c8c8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h4Bound : Lower h4R h4G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,5,37)]) (by decide +kernel) h2Bound
def h5R : List Nat := varsOf 47
def h5G : Nat := 0xe8a8e8a8c888c888e8a8e8a8c888c888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h5Bound : Lower h5R h5G 6 := lift_of (z := 0) (o := 40) (essPairs := [(VAR 3,6,14),(VAR 5,5,37)]) (by decide +kernel) h2Bound
def h6R : List Nat := varsOf 51
def h6G : Nat := 0xeeeeaaaaaaaa8888eeeeaaaaaaaa8888
def h6Pos : List Nat := [17,50,17,33,3,17,50,33,50,3,3,3,17,3,33,19,19,35,35,49,49]
def h6Neg : List Nat := [16,48,18,32,2,1,34,1,18,1,0,18,0,34,0,18,1,34,1,48,1]
def h6Mask : Nat := fullMask 21
def h6Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1ffebd,0x1502a0),(0xcccccccccccccccccccccccccccccccc,0x7af52,0x2a954),(0xffff0000ffff0000ffff0000ffff0000,0x199167,0x88907),(0xffffffff00000000ffffffff00000000,0x1e41ca,0xa204a)]
def h6Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(0,0,2),(1,0,2),(2,0,2),(3,0,2),(0,0,3),(1,0,3),(2,0,3),(3,0,3),(0,1,2),(1,1,2),(2,1,2),(3,1,2),(0,1,3),(1,1,3),(2,1,3),(3,1,3),(0,2,3),(1,2,3),(2,2,3),(3,2,3),(1,2,4),(0,1,28),(2,2,4),(1,3,4),(0,1,31),(2,3,4),(0,2,5),(1,1,34),(3,2,5),(0,3,5),(1,1,37),(3,3,5),(2,1,8),(1,3,8),(0,2,41),(2,3,8),(3,1,9),(0,3,9),(1,2,45),(3,3,9),(2,1,12),(2,2,12),(3,1,13),(3,2,13),(1,3,18),(0,1,52),(2,3,18),(1,2,54),(1,3,19),(0,2,56),(2,3,19),(1,1,58),(1,2,22),(0,1,60),(2,2,23),(1,1,62)]
def h6W : BT Decor := buildWiresBT 6 h6Base h6Steps
def h6AutoList : List (List (Nat × Nat)) := [[]]
def h6Autos : BT (List (Nat × Nat)) := btOfList 1 h6AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Pairs : goodPairs h6G h6Pos h6Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6BaseOk : ∀ x ∈ h6Base, faithful h6Pos h6Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6WOk : btAll (fun x => faithful h6Pos h6Neg x ∧ x.1 < 2^128) h6W := buildWiresBT_faithful h6BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h6G = h6G) h6Autos := btAll_ofList (autos_of (by decide +kernel))
def h6SliceList : List (Option (Nat × Nat)) := []
def h6Slices : BT (Option (Nat × Nat)) := btOfList 1 h6SliceList
def h6Specs : List PoolSpec := []
def h6Pools : BT (Option BoundPool) := buildPoolsBT 1 h6W h6R h6Slices h6Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h6R h6G p.1 p.2) h6Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h6R h6G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h6R h6G c) h6Pools := buildPoolsBT_sound h6SlicesOk
def h6Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h6G (3 - 1) xs.toFinset) h6Empty := trivial
def h6Block3_0 : List NodeSpec := [([0,1,3,28],[],[0]),([0,1,3,30],[],[0]),([0,1,2,31],[],[0]),([0,1,2,33],[],[0]),([0,1,3,34],[],[0]),([0,1,3,36],[],[0]),([0,1,2,37],[],[0]),([0,1,2,39],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test3_0 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Empty 3 h6Block3_0 = true := by decide +kernel
def h6Block3_1 : List NodeSpec := [([0,2,3,35],[],[0]),([0,2,3,40],[],[0]),([0,1,2,41],[],[0]),([0,1,2,43],[],[0]),([0,2,3,29],[],[0]),([0,2,3,44],[],[0]),([0,1,2,45],[],[0]),([0,1,2,47],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test3_1 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Empty 3 h6Block3_1 = true := by decide +kernel
def h6Block3_2 : List NodeSpec := [([0,2,3,38],[],[0]),([0,2,3,48],[],[0]),([0,1,3,46],[],[0]),([0,1,3,49],[],[0]),([0,2,3,32],[],[0]),([0,2,3,50],[],[0]),([0,1,3,42],[],[0]),([0,1,3,51],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test3_2 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Empty 3 h6Block3_2 = true := by decide +kernel
def h6Block3_3 : List NodeSpec := [([0,3,16,17],[],[0]),([0,1,2,52],[],[0]),([0,1,2,54],[],[0]),([0,1,2,56],[],[0]),([0,1,2,58],[],[0]),([0,2,20,21],[],[0]),([0,1,3,60],[],[0]),([0,1,3,57],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test3_3 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Empty 3 h6Block3_3 = true := by decide +kernel
def h6Block3_4 : List NodeSpec := [([0,1,3,55],[],[0]),([0,1,3,62],[],[0]),([0,1,24,25],[],[0]),([0,2,3,63],[],[0]),([0,2,3,53],[],[0]),([0,2,3,59],[],[0]),([0,2,3,61],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test3_4 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Empty 3 h6Block3_4 = true := by decide +kernel
def h6Nodes3 : List NodeSpec := h6Block3_0 ++ h6Block3_1 ++ h6Block3_2 ++ h6Block3_3 ++ h6Block3_4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Check3 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Empty 3 h6Nodes3 = true := by
  unfold h6Nodes3 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨h6Test3_0,h6Test3_1⟩,h6Test3_2⟩,h6Test3_3⟩,h6Test3_4⟩
def h6Bucket3 : BT (List (List Nat)) := buildBucketsBT h6W h6Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h6G 3 xs.toFinset) h6Bucket3 := buildBucketsBT_sound (by decide) h6Pairs h6WOk h6PoolsOk h6AutosOk h6EmptyOk h6Check3
def h6Block4_0 : List NodeSpec := [([0,1,2,3,4],[],[0]),([0,1,2,3,5],[],[0]),([0,1,2,3,6],[],[0]),([0,1,2,3,7],[],[0]),([0,1,2,3,8],[],[0]),([0,1,2,3,9],[],[0]),([0,1,2,3,10],[],[0]),([0,1,2,3,11],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test4_0 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Bucket3 4 h6Block4_0 = true := by decide +kernel
def h6Block4_1 : List NodeSpec := [([0,1,2,3,12],[],[0]),([0,1,2,3,13],[],[0]),([0,1,2,3,14],[],[0]),([0,1,2,3,15],[],[0]),([0,1,2,3,16],[],[0]),([0,1,2,3,17],[],[0]),([0,1,2,3,18],[],[0]),([0,1,2,3,19],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test4_1 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Bucket3 4 h6Block4_1 = true := by decide +kernel
def h6Block4_2 : List NodeSpec := [([0,1,2,3,20],[],[0]),([0,1,2,3,21],[],[0]),([0,1,2,3,22],[],[0]),([0,1,2,3,23],[],[0]),([0,1,2,3,24],[],[0]),([0,1,2,3,25],[],[0]),([0,1,2,3,26],[],[0]),([0,1,2,3,27],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test4_2 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Bucket3 4 h6Block4_2 = true := by decide +kernel
def h6Nodes4 : List NodeSpec := h6Block4_0 ++ h6Block4_1 ++ h6Block4_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Check4 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Bucket3 4 h6Nodes4 = true := by
  unfold h6Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨h6Test4_0,h6Test4_1⟩,h6Test4_2⟩
def h6Bucket4 : BT (List (List Nat)) := buildBucketsBT h6W h6Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h6G 4 xs.toFinset) h6Bucket4 := buildBucketsBT_sound (by decide) h6Pairs h6WOk h6PoolsOk h6AutosOk h6Bucket3Ok h6Check4
def h6Block5_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Test5_0 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Bucket4 5 h6Block5_0 = true := by decide +kernel
def h6Nodes5 : List NodeSpec := h6Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Check5 : checkNodesBT h6W h6G h6Mask h6Pools h6Autos h6Bucket4 5 h6Nodes5 = true := h6Test5_0
def h6Bucket5 : BT (List (List Nat)) := buildBucketsBT h6W h6Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h6G 5 xs.toFinset) h6Bucket5 := buildBucketsBT_sound (by decide) h6Pairs h6WOk h6PoolsOk h6AutosOk h6Bucket4Ok h6Check5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h6Bound : Lower h6R h6G 6 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) h6Bucket5Ok (by decide +kernel)
def h8R : List Nat := varsOf 23
def h8G : Nat := 0xe8e8a8a8e8e8a8a8e8e8a8a8e8e8a8a8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h8Bound : Lower h8R h8G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,6,22)]) (by decide +kernel) h2Bound
def h9R : List Nat := varsOf 39
def h9G : Nat := 0xe8e8e8e8a8a8a8a8e8e8e8e8a8a8a8a8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h9Bound : Lower h9R h9G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,6,38)]) (by decide +kernel) h2Bound
def h7R : List Nat := varsOf 55
def h7G : Nat := 0xe8e8a8a8a8a88888e8e8a8a8a8a88888
def h7Pos : List Nat := [21,54,21,54,21,54,21,37,54,3,37,7,3,19,35,7,19,35,37,3,3,37,3,3,7,7,19,19,35,35,3,7,3,19,53,21,54,3,35,37,54,23,39]
def h7Neg : List Nat := [20,52,22,50,17,38,5,5,22,2,33,5,1,17,33,6,18,34,36,0,17,38,33,5,4,1,16,1,32,1,6,2,18,2,49,4,36,34,2,4,20,22,38]
def h7Mask : Nat := fullMask 43
def h7Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x6effffffed5,0x42ad07cd0),(0xcccccccccccccccccccccccccccccccc,0x773ffdbfb2a,0x663c023832c),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x79c83248dff,0x79841a489e7),(0xffff0000ffff0000ffff0000ffff0000,0x31e0c01217f,0x3050411211f),(0xffffffff00000000ffffffff00000000,0x5d4302645aa,0x4341066442a)]
def h7Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(0,0,2),(3,0,2),(0,0,3),(3,0,3),(0,0,4),(3,0,4),(2,0,5),(3,0,6),(0,2,3),(2,2,3),(0,2,4),(2,2,4),(0,2,5),(2,2,5),(0,2,6),(3,0,21),(0,3,5),(1,3,5),(2,3,5),(0,3,21),(3,3,21),(0,4,5),(1,4,5),(2,4,5),(0,4,21),(3,4,21),(2,2,6),(0,3,6),(1,0,34),(3,0,34),(2,2,34),(2,3,6),(3,3,6),(0,4,6),(1,0,40),(3,0,40),(2,2,40),(2,4,6),(3,4,6),(3,5,6),(0,1,2),(3,1,2),(0,1,3),(3,1,3),(0,1,4),(3,1,4),(3,1,21),(2,2,13),(0,3,13),(2,3,13),(0,4,13),(2,4,13),(2,2,14),(2,3,14),(2,4,14),(2,0,49),(0,2,49),(2,2,49),(1,0,50),(2,0,50),(0,2,50),(2,2,50),(2,4,50),(0,2,69),(2,2,69),(2,0,51),(0,2,51),(2,2,51),(1,0,52),(2,0,52),(0,2,52),(2,2,52),(2,3,52),(0,2,79),(2,2,79),(0,3,20),(3,3,20),(0,4,20),(3,4,20),(2,3,19),(2,2,86),(2,4,19),(2,2,88),(3,0,82),(3,0,84),(2,1,25),(2,1,30),(2,1,23),(2,2,23),(2,4,23),(2,1,28),(2,2,28),(2,3,28),(0,0,26),(1,1,26),(0,0,31),(1,1,31),(1,1,34),(1,1,40),(2,3,33),(2,4,33),(1,1,38),(2,2,38),(2,4,38),(1,1,44),(2,2,44),(2,3,44),(2,4,55),(2,3,57),(2,4,60),(2,3,61),(2,2,9),(2,2,10),(2,4,9),(2,1,100),(2,17,100),(2,4,100),(2,2,123),(2,2,92),(2,4,92),(2,2,11),(2,2,12),(2,3,11),(2,1,102),(2,15,102),(2,3,102),(2,2,132),(2,2,93),(2,3,93),(0,2,35),(0,4,35),(2,4,67),(0,2,41),(0,3,41),(2,3,77)]
def h7W : BT Decor := buildWiresBT 8 h7Base h7Steps
def h7AutoList : List (List (Nat × Nat)) := [[]]
def h7Autos : BT (List (Nat × Nat)) := btOfList 1 h7AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Pairs : goodPairs h7G h7Pos h7Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7BaseOk : ∀ x ∈ h7Base, faithful h7Pos h7Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7WOk : btAll (fun x => faithful h7Pos h7Neg x ∧ x.1 < 2^128) h7W := buildWiresBT_faithful h7BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h7G = h7G) h7Autos := btAll_ofList (autos_of (by decide +kernel))
def h7SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 4,6),some (subcubeFast 0 16,5),some (subcubeFast 0 32,5),some (subcubeFast 0 48,4)]
def h7Slices : BT (Option (Nat × Nat)) := btOfList 2 h7SliceList
def h7Specs : List PoolSpec := [(0,[]),(0,[(0,0,1)]),(1,[]),(2,[]),(0,[(0,0,1),(0,3,20)]),(0,[(0,0,1),(0,4,20)]),(0,[(0,0,1),(1,3,5)]),(3,[]),(0,[(0,0,1),(2,3,5)]),(0,[(0,0,1),(1,4,5)]),(0,[(0,0,1),(2,4,5)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,3,21)]),(0,[(1,0,1),(0,4,21)]),(0,[(1,0,1),(0,3,6)]),(0,[(1,0,1),(3,3,6)]),(0,[(1,0,1),(0,4,6)]),(0,[(1,0,1),(3,4,6)]),(2,[(3,0,3)]),(2,[(0,1,3)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,4,9)]),(0,[(3,0,3)]),(1,[(3,0,4)]),(1,[(0,1,4)]),(0,[(0,0,4)]),(0,[(0,0,4),(2,3,11)]),(0,[(3,0,4)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(3,1,3),(2,4,50)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(0,[(3,1,4),(2,3,52)])]
def h7Pools : BT (Option BoundPool) := buildPoolsBT 6 h7W h7R h7Slices h7Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Slice3 : Slice h7R h7G (subcubeFast 0 48) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Slice2 : Slice h7R h7G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Slice1 : Slice h7R h7G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h9Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Slice0 : Slice h7R h7G (subcubeFast 0 4) 6 := slice_fast_direct (zDead := 0) (by decide +kernel) h6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h7R h7G p.1 p.2) h7Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h7R h7G p.1 p.2) (forall_cons (fun _ h => by cases h; exact h7Slice0) (forall_cons (fun _ h => by cases h; exact h7Slice1) (forall_cons (fun _ h => by cases h; exact h7Slice2) (forall_cons (fun _ h => by cases h; exact h7Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h7R h7G c) h7Pools := buildPoolsBT_sound h7SlicesOk
def h7Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h7G (3 - 1) xs.toFinset) h7Empty := trivial
def h7Block3_0 : List NodeSpec := [([0,1,82,84],[],[0]),([0,1,26,31],[],[0]),([0,3,17,101],[],[0]),([0,1,15,122],[],[0]),([0,4,15,103],[],[0]),([0,1,17,131],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test3_0 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Empty 3 h7Block3_0 = true := by decide +kernel
def h7Nodes3 : List NodeSpec := h7Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Check3 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Empty 3 h7Nodes3 = true := h7Test3_0
def h7Bucket3 : BT (List (List Nat)) := buildBucketsBT h7W h7Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h7G 3 xs.toFinset) h7Bucket3 := buildBucketsBT_sound (by decide) h7Pairs h7WOk h7PoolsOk h7AutosOk h7EmptyOk h7Check3
def h7Block4_0 : List NodeSpec := [([0,3,4,5,21],[],[0]),([0,2,4,5,34],[],[0]),([0,2,3,5,40],[],[0]),([0,2,3,4,46],[],[0]),([1,3,4,5,21],[],[0]),([1,2,3,4,46],[],[0]),([0,2,3,5,69],[],[0]),([0,2,4,5,79],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_0 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_0 = true := by decide +kernel
def h7Block4_1 : List NodeSpec := [([0,1,3,4,20],[],[0]),([0,1,2,4,86],[],[0]),([0,1,2,3,88],[],[0]),([0,1,4,20,82],[],[0]),([0,1,4,20,83],[],[0]),([0,1,3,20,84],[],[0]),([0,1,3,20,85],[],[0]),([0,1,2,4,82],[4],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_1 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_1 = true := by decide +kernel
def h7Block4_2 : List NodeSpec := [([0,1,2,3,84],[5],[0]),([0,1,4,20,24],[],[0]),([0,1,4,20,25],[],[0]),([0,1,3,20,29],[],[0]),([0,1,3,20,30],[],[0]),([0,1,3,4,95],[],[0]),([0,1,2,4,25],[],[0]),([0,1,2,3,96],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_2 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_2 = true := by decide +kernel
def h7Block4_3 : List NodeSpec := [([0,1,2,24,30],[],[0]),([0,1,2,4,87],[],[0]),([0,1,2,25,29],[],[0]),([0,1,2,25,30],[],[0]),([0,1,3,4,98],[],[0]),([0,1,2,4,99],[],[0]),([0,1,2,3,30],[],[0]),([0,1,2,3,89],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_3 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_3 = true := by decide +kernel
def h7Block4_4 : List NodeSpec := [([0,3,4,13,21],[],[0]),([0,2,4,13,34],[],[0]),([0,2,3,13,40],[],[0]),([1,3,4,14,21],[],[0]),([0,1,4,21,26],[],[0]),([0,1,4,21,27],[],[0]),([0,1,3,21,31],[],[0]),([0,1,3,21,32],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_4 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_4 = true := by decide +kernel
def h7Block4_5 : List NodeSpec := [([0,1,2,4,26],[12],[0]),([0,1,2,3,31],[13],[0]),([0,1,4,21,34],[],[0]),([0,1,4,21,39],[],[0]),([0,1,3,21,40],[],[0]),([0,1,3,21,45],[],[0]),([0,1,3,4,21],[],[0]),([0,1,2,4,106],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_5 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_5 = true := by decide +kernel
def h7Block4_6 : List NodeSpec := [([0,1,2,3,107],[],[0]),([0,1,2,4,37],[],[0]),([0,1,2,34,40],[],[0]),([0,1,2,34,45],[],[0]),([0,1,3,4,109],[],[0]),([0,1,2,4,34],[],[0]),([0,1,2,3,110],[],[0]),([0,1,2,39,40],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_6 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_6 = true := by decide +kernel
def h7Block4_7 : List NodeSpec := [([0,1,2,3,43],[],[0]),([0,1,3,4,112],[],[0]),([0,1,2,4,113],[],[0]),([0,1,2,3,40],[],[0]),([0,4,13,15,48],[],[0]),([0,3,13,17,48],[],[0]),([0,2,3,13,69],[],[0]),([0,2,4,13,79],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_7 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_7 = true := by decide +kernel
def h7Block4_8 : List NodeSpec := [([0,1,13,15,17],[],[0]),([0,1,4,15,53],[],[0]),([0,1,3,17,53],[],[0]),([0,1,2,3,114],[],[0]),([0,1,2,4,115],[],[0]),([1,4,7,14,15],[],[0]),([1,3,7,14,17],[],[0]),([0,1,14,15,17],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_8 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_8 = true := by decide +kernel
def h7Block4_9 : List NodeSpec := [([0,1,4,15,59],[],[0]),([0,1,3,17,59],[],[0]),([0,1,2,3,116],[],[0]),([0,1,2,4,117],[],[0]),([0,2,3,4,101],[],[0]),([0,2,3,4,121],[],[0]),([0,1,3,17,100],[3],[0]),([0,1,2,3,123],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_9 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_9 = true := by decide +kernel
def h7Block4_10 : List NodeSpec := [([0,1,2,3,122],[],[0]),([0,1,2,3,124],[],[0]),([0,1,3,4,125],[],[0]),([0,1,2,3,126],[],[0]),([0,2,3,4,103],[],[0]),([0,2,3,4,130],[],[0]),([0,1,4,15,102],[2],[0]),([0,1,2,4,132],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_10 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_10 = true := by decide +kernel
def h7Block4_11 : List NodeSpec := [([0,1,2,4,131],[],[0]),([0,1,2,4,133],[],[0]),([0,1,3,4,134],[],[0]),([0,1,2,4,135],[],[0]),([0,1,3,4,136],[],[0]),([0,1,2,3,137],[],[0]),([0,1,2,3,138],[],[0]),([0,1,2,3,70],[30],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_11 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_11 = true := by decide +kernel
def h7Block4_12 : List NodeSpec := [([0,1,2,3,71],[],[0]),([0,1,3,4,139],[],[0]),([0,1,2,4,140],[],[0]),([0,1,2,4,141],[],[0]),([0,1,2,4,80],[33],[0]),([0,1,2,4,81],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test4_12 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Block4_12 = true := by decide +kernel
def h7Nodes4 : List NodeSpec := h7Block4_0 ++ h7Block4_1 ++ h7Block4_2 ++ h7Block4_3 ++ h7Block4_4 ++ h7Block4_5 ++ h7Block4_6 ++ h7Block4_7 ++ h7Block4_8 ++ h7Block4_9 ++ h7Block4_10 ++ h7Block4_11 ++ h7Block4_12
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Check4 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket3 4 h7Nodes4 = true := by
  unfold h7Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h7Test4_0,h7Test4_1⟩,h7Test4_2⟩,h7Test4_3⟩,h7Test4_4⟩,h7Test4_5⟩,h7Test4_6⟩,h7Test4_7⟩,h7Test4_8⟩,h7Test4_9⟩,h7Test4_10⟩,h7Test4_11⟩,h7Test4_12⟩
def h7Bucket4 : BT (List (List Nat)) := buildBucketsBT h7W h7Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h7G 4 xs.toFinset) h7Bucket4 := buildBucketsBT_sound (by decide) h7Pairs h7WOk h7PoolsOk h7AutosOk h7Bucket3Ok h7Check4
def h7Block5_0 : List NodeSpec := [([0,2,3,4,5,6],[],[0]),([1,2,3,4,5,6],[],[0]),([1,2,3,4,5,13],[0],[0]),([0,2,3,4,5,14],[0],[0]),([0,1,2,3,4,13],[],[0]),([0,2,3,4,5,49],[2],[0]),([0,2,3,4,5,50],[2],[0]),([0,2,3,4,5,51],[3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_0 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_0 = true := by decide +kernel
def h7Block5_1 : List NodeSpec := [([0,2,3,4,5,52],[3],[0]),([0,1,2,3,4,14],[],[0]),([0,1,2,3,4,19],[2,3],[0]),([0,1,3,4,20],[],[0]),([0,1,2,3,4,20],[1,2,3],[0]),([0,1,3,4,5,20],[0],[0]),([0,1,2,3,4,23],[0,3],[0]),([0,1,2,4,5,24],[6,7],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_1 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_1 = true := by decide +kernel
def h7Block5_2 : List NodeSpec := [([0,1,2,4,25],[8],[0]),([0,1,2,3,4,25],[],[0]),([0,1,2,4,5,25],[2,8],[0]),([0,1,2,3,4,28],[0,2],[0]),([0,1,2,3,5,29],[7,9],[0]),([0,1,2,3,30],[10],[0]),([0,1,2,3,4,30],[],[0]),([0,1,2,3,5,30],[3,10],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_2 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_2 = true := by decide +kernel
def h7Block5_3 : List NodeSpec := [([0,2,3,4,6,13],[0],[0]),([1,2,3,4,6,14],[0],[0]),([0,1,3,4,21],[],[0]),([0,1,2,3,4,21],[2,3,11],[0]),([0,1,3,4,6,21],[0],[0]),([0,1,2,3,4,33],[2,3],[0]),([0,1,2,4,34],[14],[0]),([0,1,2,3,4,34],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_3 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_3 = true := by decide +kernel
def h7Block5_4 : List NodeSpec := [([0,1,2,4,6,34],[2,14],[0]),([0,1,2,3,4,38],[0,3],[0]),([0,1,2,4,6,39],[7,15],[0]),([0,1,2,3,40],[16],[0]),([0,1,2,3,4,40],[],[0]),([0,1,2,3,6,40],[3,16],[0]),([0,1,2,3,4,44],[0,2],[0]),([0,1,2,3,6,45],[7,17],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_4 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_4 = true := by decide +kernel
def h7Block5_5 : List NodeSpec := [([0,2,3,4,13,14],[],[0]),([1,2,3,4,13,14],[],[0]),([0,1,2,3,4,5],[0,2,3],[0]),([0,2,3,4,13,47],[],[0]),([0,2,3,4,13,48],[0],[0]),([0,2,3,4,13,49],[],[0]),([0,2,3,4,13,50],[2],[0]),([0,2,3,4,13,51],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_5 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_5 = true := by decide +kernel
def h7Block5_6 : List NodeSpec := [([0,2,3,4,13,52],[3],[0]),([0,1,2,3,4,6],[0,2,3],[0]),([0,1,2,4,13,15],[0],[0]),([0,1,2,4,13,16],[],[0]),([0,1,2,3,13,17],[0],[0]),([0,1,2,3,13,18],[],[0]),([0,1,2,3,4,53],[],[0]),([0,1,2,3,4,54],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_6 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_6 = true := by decide +kernel
def h7Block5_7 : List NodeSpec := [([0,1,2,3,4,55],[3],[0]),([0,1,2,3,4,56],[],[0]),([0,1,2,3,4,57],[2],[0]),([0,1,2,3,4,58],[],[0]),([1,2,3,4,7,14],[],[0]),([1,2,3,4,8,14],[0],[0]),([0,1,2,4,14,15],[0],[0]),([0,1,2,4,14,16],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_7 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_7 = true := by decide +kernel
def h7Block5_8 : List NodeSpec := [([0,1,2,3,14,17],[0],[0]),([0,1,2,3,14,18],[],[0]),([0,1,2,3,4,22],[],[0]),([0,1,2,3,4,59],[],[0]),([0,1,2,3,4,36],[],[0]),([0,1,2,3,4,60],[3],[0]),([0,1,2,3,4,42],[],[0]),([0,1,2,3,4,61],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_8 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_8 = true := by decide +kernel
def h7Block5_9 : List NodeSpec := [([0,1,2,4,9,10],[0,18],[0]),([0,1,2,4,9,49],[19],[0]),([0,1,2,3,4,104],[],[0]),([0,1,2,3,4,94],[],[0]),([0,1,2,3,4,100],[3],[0]),([0,1,2,3,4,118],[0,3,20],[0]),([0,1,2,3,120],[21],[0]),([0,1,2,3,9,120],[3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_9 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_9 = true := by decide +kernel
def h7Block5_10 : List NodeSpec := [([0,1,2,4,10,50],[18],[0]),([0,1,2,3,4,108],[],[0]),([0,1,2,3,4,92],[0,3],[0]),([0,1,2,3,4,90],[],[0]),([0,1,2,3,4,119],[0,22],[0]),([0,1,2,3,11,12],[0,23],[0]),([0,1,2,3,11,51],[24],[0]),([0,1,2,3,4,105],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_10 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_10 = true := by decide +kernel
def h7Block5_11 : List NodeSpec := [([0,1,2,3,4,97],[],[0]),([0,1,2,3,4,102],[2],[0]),([0,1,2,3,4,127],[0,2,25],[0]),([0,1,2,4,129],[26],[0]),([0,1,2,4,11,129],[2],[0]),([0,1,2,3,12,52],[23],[0]),([0,1,2,3,4,111],[],[0]),([0,1,2,3,4,93],[0,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_11 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_11 = true := by decide +kernel
def h7Block5_12 : List NodeSpec := [([0,1,2,3,4,91],[],[0]),([0,1,2,3,4,128],[0,27],[0]),([0,1,2,3,4,35],[0,2,3],[0]),([0,1,2,3,4,62],[],[0]),([0,1,2,4,49,50],[0,19],[0]),([0,1,2,3,4,63],[],[0]),([0,1,2,3,4,64],[0,28],[0]),([0,1,2,3,4,65],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_12 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_12 = true := by decide +kernel
def h7Block5_13 : List NodeSpec := [([0,1,2,3,4,66],[],[0]),([0,1,2,3,4,67],[3,29],[0]),([0,1,2,3,4,68],[0,3,29],[0]),([0,1,2,3,69],[30],[0]),([0,1,2,3,50,69],[3],[0]),([0,1,2,3,4,41],[0,2,3],[0]),([0,1,2,3,4,72],[],[0]),([0,1,2,3,51,52],[0,24],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_13 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_13 = true := by decide +kernel
def h7Block5_14 : List NodeSpec := [([0,1,2,3,4,73],[],[0]),([0,1,2,3,4,74],[0,31],[0]),([0,1,2,3,4,75],[3],[0]),([0,1,2,3,4,76],[],[0]),([0,1,2,3,4,77],[2,32],[0]),([0,1,2,3,4,78],[0,2,32],[0]),([0,1,2,4,79],[33],[0]),([0,1,2,4,52,79],[2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test5_14 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Block5_14 = true := by decide +kernel
def h7Nodes5 : List NodeSpec := h7Block5_0 ++ h7Block5_1 ++ h7Block5_2 ++ h7Block5_3 ++ h7Block5_4 ++ h7Block5_5 ++ h7Block5_6 ++ h7Block5_7 ++ h7Block5_8 ++ h7Block5_9 ++ h7Block5_10 ++ h7Block5_11 ++ h7Block5_12 ++ h7Block5_13 ++ h7Block5_14
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Check5 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket4 5 h7Nodes5 = true := by
  unfold h7Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h7Test5_0,h7Test5_1⟩,h7Test5_2⟩,h7Test5_3⟩,h7Test5_4⟩,h7Test5_5⟩,h7Test5_6⟩,h7Test5_7⟩,h7Test5_8⟩,h7Test5_9⟩,h7Test5_10⟩,h7Test5_11⟩,h7Test5_12⟩,h7Test5_13⟩,h7Test5_14⟩
def h7Bucket5 : BT (List (List Nat)) := buildBucketsBT h7W h7Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h7G 5 xs.toFinset) h7Bucket5 := buildBucketsBT_sound (by decide) h7Pairs h7WOk h7PoolsOk h7AutosOk h7Bucket4Ok h7Check5
def h7Block6_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,6],[0,2,3,11],[0]),([0,1,2,3,4,13],[0,2,3],[0]),([0,1,2,3,4,14],[0,2,3],[0]),([0,1,2,3,4,9],[0,2,3,7,20],[0]),([0,1,2,3,4,10],[0,2,3,7,18,22],[0]),([0,1,2,3,4,11],[0,2,3,7,25],[0]),([0,1,2,3,4,12],[0,2,3,7,23,27],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test6_0 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket5 6 h7Block6_0 = true := by decide +kernel
def h7Block6_1 : List NodeSpec := [([0,1,2,3,4,49],[0,2,3,7,19,28],[0]),([0,1,2,3,4,50],[0,2,3,7,29],[0]),([0,1,2,3,4,51],[0,2,3,7,24,31],[0]),([0,1,2,3,4,52],[0,2,3,7,32],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test6_1 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket5 6 h7Block6_1 = true := by decide +kernel
def h7Nodes6 : List NodeSpec := h7Block6_0 ++ h7Block6_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Check6 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket5 6 h7Nodes6 = true := by
  unfold h7Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨h7Test6_0,h7Test6_1⟩
def h7Bucket6 : BT (List (List Nat)) := buildBucketsBT h7W h7Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h7G 6 xs.toFinset) h7Bucket6 := buildBucketsBT_sound (by decide) h7Pairs h7WOk h7PoolsOk h7AutosOk h7Bucket5Ok h7Check6
def h7Block7_0 : List NodeSpec := [([0,1,2,3,4],[0,2,3,7],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Test7_0 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket6 7 h7Block7_0 = true := by decide +kernel
def h7Nodes7 : List NodeSpec := h7Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Check7 : checkNodesBT h7W h7G h7Mask h7Pools h7Autos h7Bucket6 7 h7Nodes7 = true := h7Test7_0
def h7Bucket7 : BT (List (List Nat)) := buildBucketsBT h7W h7Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h7G 7 xs.toFinset) h7Bucket7 := buildBucketsBT_sound (by decide) h7Pairs h7WOk h7PoolsOk h7AutosOk h7Bucket6Ok h7Check7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h7Bound : Lower h7R h7G 8 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,17,21),(VAR 4,5,21),(VAR 5,5,37)]) (by decide +kernel) h7Bucket7Ok (by decide +kernel)
def h10R : List Nat := varsOf 11
def h10G : Nat := 0xee88ee88ee88ee88ee88ee88ee88ee88
def h10Pos : List Nat := [9,10,3,3,10,9]
def h10Neg : List Nat := [8,8,1,2,2,1]
def h10Mask : Nat := fullMask 6
def h10Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccc,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def h10Steps : List (Nat × Nat × Nat) := []
def h10W : BT Decor := buildWiresBT 2 h10Base h10Steps
def h10AutoList : List (List (Nat × Nat)) := [[]]
def h10Autos : BT (List (Nat × Nat)) := btOfList 1 h10AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10Pairs : goodPairs h10G h10Pos h10Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10BaseOk : ∀ x ∈ h10Base, faithful h10Pos h10Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10WOk : btAll (fun x => faithful h10Pos h10Neg x ∧ x.1 < 2^128) h10W := buildWiresBT_faithful h10BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h10G = h10G) h10Autos := btAll_ofList (autos_of (by decide +kernel))
def h10SliceList : List (Option (Nat × Nat)) := []
def h10Slices : BT (Option (Nat × Nat)) := btOfList 1 h10SliceList
def h10Specs : List PoolSpec := []
def h10Pools : BT (Option BoundPool) := buildPoolsBT 1 h10W h10R h10Slices h10Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h10R h10G p.1 p.2) h10Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h10R h10G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h10R h10G c) h10Pools := buildPoolsBT_sound h10SlicesOk
def h10Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h10G (3 - 1) xs.toFinset) h10Empty := trivial
def h10Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10Test3_0 : checkNodesBT h10W h10G h10Mask h10Pools h10Autos h10Empty 3 h10Block3_0 = true := by decide +kernel
def h10Nodes3 : List NodeSpec := h10Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10Check3 : checkNodesBT h10W h10G h10Mask h10Pools h10Autos h10Empty 3 h10Nodes3 = true := h10Test3_0
def h10Bucket3 : BT (List (List Nat)) := buildBucketsBT h10W h10Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h10G 3 xs.toFinset) h10Bucket3 := buildBucketsBT_sound (by decide) h10Pairs h10WOk h10PoolsOk h10AutosOk h10EmptyOk h10Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h10Bound : Lower h10R h10G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9)]) (by decide +kernel) h10Bucket3Ok (by decide +kernel)
def h11R : List Nat := varsOf 19
def h11G : Nat := 0xeeee8888eeee8888eeee8888eeee8888
def h11Pos : List Nat := [17,18,3,3,18,17]
def h11Neg : List Nat := [16,16,1,2,2,1]
def h11Mask : Nat := fullMask 6
def h11Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccc,30,24),(0xffff0000ffff0000ffff0000ffff0000,51,3)]
def h11Steps : List (Nat × Nat × Nat) := []
def h11W : BT Decor := buildWiresBT 2 h11Base h11Steps
def h11AutoList : List (List (Nat × Nat)) := [[]]
def h11Autos : BT (List (Nat × Nat)) := btOfList 1 h11AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11Pairs : goodPairs h11G h11Pos h11Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11BaseOk : ∀ x ∈ h11Base, faithful h11Pos h11Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11WOk : btAll (fun x => faithful h11Pos h11Neg x ∧ x.1 < 2^128) h11W := buildWiresBT_faithful h11BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h11G = h11G) h11Autos := btAll_ofList (autos_of (by decide +kernel))
def h11SliceList : List (Option (Nat × Nat)) := []
def h11Slices : BT (Option (Nat × Nat)) := btOfList 1 h11SliceList
def h11Specs : List PoolSpec := []
def h11Pools : BT (Option BoundPool) := buildPoolsBT 1 h11W h11R h11Slices h11Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h11R h11G p.1 p.2) h11Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h11R h11G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h11R h11G c) h11Pools := buildPoolsBT_sound h11SlicesOk
def h11Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h11G (3 - 1) xs.toFinset) h11Empty := trivial
def h11Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11Test3_0 : checkNodesBT h11W h11G h11Mask h11Pools h11Autos h11Empty 3 h11Block3_0 = true := by decide +kernel
def h11Nodes3 : List NodeSpec := h11Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11Check3 : checkNodesBT h11W h11G h11Mask h11Pools h11Autos h11Empty 3 h11Nodes3 = true := h11Test3_0
def h11Bucket3 : BT (List (List Nat)) := buildBucketsBT h11W h11Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h11G 3 xs.toFinset) h11Bucket3 := buildBucketsBT_sound (by decide) h11Pairs h11WOk h11PoolsOk h11AutosOk h11EmptyOk h11Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h11Bound : Lower h11R h11G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 4,1,17)]) (by decide +kernel) h11Bucket3Ok (by decide +kernel)
def h12R : List Nat := varsOf 27
def h12G : Nat := 0xee888888ee888888ee888888ee888888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h12Bound : Lower h12R h12G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,17,25)]) (by decide +kernel) h11Bound
def h17R : List Nat := varsOf 13
def h17G : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0
def h17Pos : List Nat := [9,12,5,5,12,9]
def h17Neg : List Nat := [8,8,1,4,4,1]
def h17Mask : Nat := fullMask 6
def h17Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xff00ff00ff00ff00ff00ff00ff00ff00,51,3)]
def h17Steps : List (Nat × Nat × Nat) := []
def h17W : BT Decor := buildWiresBT 2 h17Base h17Steps
def h17AutoList : List (List (Nat × Nat)) := [[]]
def h17Autos : BT (List (Nat × Nat)) := btOfList 1 h17AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17Pairs : goodPairs h17G h17Pos h17Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17BaseOk : ∀ x ∈ h17Base, faithful h17Pos h17Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17WOk : btAll (fun x => faithful h17Pos h17Neg x ∧ x.1 < 2^128) h17W := buildWiresBT_faithful h17BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h17G = h17G) h17Autos := btAll_ofList (autos_of (by decide +kernel))
def h17SliceList : List (Option (Nat × Nat)) := []
def h17Slices : BT (Option (Nat × Nat)) := btOfList 1 h17SliceList
def h17Specs : List PoolSpec := []
def h17Pools : BT (Option BoundPool) := buildPoolsBT 1 h17W h17R h17Slices h17Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h17R h17G p.1 p.2) h17Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h17R h17G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h17R h17G c) h17Pools := buildPoolsBT_sound h17SlicesOk
def h17Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h17G (3 - 1) xs.toFinset) h17Empty := trivial
def h17Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17Test3_0 : checkNodesBT h17W h17G h17Mask h17Pools h17Autos h17Empty 3 h17Block3_0 = true := by decide +kernel
def h17Nodes3 : List NodeSpec := h17Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17Check3 : checkNodesBT h17W h17G h17Mask h17Pools h17Autos h17Empty 3 h17Nodes3 = true := h17Test3_0
def h17Bucket3 : BT (List (List Nat)) := buildBucketsBT h17W h17Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h17G 3 xs.toFinset) h17Bucket3 := buildBucketsBT_sound (by decide) h17Pairs h17WOk h17PoolsOk h17AutosOk h17EmptyOk h17Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h17Bound : Lower h17R h17G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 3,1,9)]) (by decide +kernel) h17Bucket3Ok (by decide +kernel)
def h19R : List Nat := varsOf 21
def h19G : Nat := 0xfafaa0a0fafaa0a0fafaa0a0fafaa0a0
def h19Pos : List Nat := [17,20,5,5,20,17]
def h19Neg : List Nat := [16,16,1,4,4,1]
def h19Mask : Nat := fullMask 6
def h19Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffff0000ffff0000ffff0000ffff0000,51,3)]
def h19Steps : List (Nat × Nat × Nat) := []
def h19W : BT Decor := buildWiresBT 2 h19Base h19Steps
def h19AutoList : List (List (Nat × Nat)) := [[]]
def h19Autos : BT (List (Nat × Nat)) := btOfList 1 h19AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19Pairs : goodPairs h19G h19Pos h19Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19BaseOk : ∀ x ∈ h19Base, faithful h19Pos h19Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19WOk : btAll (fun x => faithful h19Pos h19Neg x ∧ x.1 < 2^128) h19W := buildWiresBT_faithful h19BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h19G = h19G) h19Autos := btAll_ofList (autos_of (by decide +kernel))
def h19SliceList : List (Option (Nat × Nat)) := []
def h19Slices : BT (Option (Nat × Nat)) := btOfList 1 h19SliceList
def h19Specs : List PoolSpec := []
def h19Pools : BT (Option BoundPool) := buildPoolsBT 1 h19W h19R h19Slices h19Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h19R h19G p.1 p.2) h19Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h19R h19G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h19R h19G c) h19Pools := buildPoolsBT_sound h19SlicesOk
def h19Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h19G (3 - 1) xs.toFinset) h19Empty := trivial
def h19Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19Test3_0 : checkNodesBT h19W h19G h19Mask h19Pools h19Autos h19Empty 3 h19Block3_0 = true := by decide +kernel
def h19Nodes3 : List NodeSpec := h19Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19Check3 : checkNodesBT h19W h19G h19Mask h19Pools h19Autos h19Empty 3 h19Nodes3 = true := h19Test3_0
def h19Bucket3 : BT (List (List Nat)) := buildBucketsBT h19W h19Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h19G 3 xs.toFinset) h19Bucket3 := buildBucketsBT_sound (by decide) h19Pairs h19WOk h19PoolsOk h19AutosOk h19EmptyOk h19Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h19Bound : Lower h19R h19G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 4,1,17)]) (by decide +kernel) h19Bucket3Ok (by decide +kernel)
def h18R : List Nat := varsOf 29
def h18G : Nat := 0xfaa0a0a0faa0a0a0faa0a0a0faa0a0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h18Bound : Lower h18R h18G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,17,25)]) (by decide +kernel) h19Bound
def h21R : List Nat := varsOf 37
def h21G : Nat := 0xfafafafaa0a0a0a0fafafafaa0a0a0a0
def h21Pos : List Nat := [33,36,5,5,36,33]
def h21Neg : List Nat := [32,32,1,4,4,1]
def h21Mask : Nat := fullMask 6
def h21Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,30,24),(0xffffffff00000000ffffffff00000000,51,3)]
def h21Steps : List (Nat × Nat × Nat) := []
def h21W : BT Decor := buildWiresBT 2 h21Base h21Steps
def h21AutoList : List (List (Nat × Nat)) := [[]]
def h21Autos : BT (List (Nat × Nat)) := btOfList 1 h21AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21Pairs : goodPairs h21G h21Pos h21Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21BaseOk : ∀ x ∈ h21Base, faithful h21Pos h21Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21WOk : btAll (fun x => faithful h21Pos h21Neg x ∧ x.1 < 2^128) h21W := buildWiresBT_faithful h21BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h21G = h21G) h21Autos := btAll_ofList (autos_of (by decide +kernel))
def h21SliceList : List (Option (Nat × Nat)) := []
def h21Slices : BT (Option (Nat × Nat)) := btOfList 1 h21SliceList
def h21Specs : List PoolSpec := []
def h21Pools : BT (Option BoundPool) := buildPoolsBT 1 h21W h21R h21Slices h21Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h21R h21G p.1 p.2) h21Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h21R h21G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h21R h21G c) h21Pools := buildPoolsBT_sound h21SlicesOk
def h21Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h21G (3 - 1) xs.toFinset) h21Empty := trivial
def h21Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21Test3_0 : checkNodesBT h21W h21G h21Mask h21Pools h21Autos h21Empty 3 h21Block3_0 = true := by decide +kernel
def h21Nodes3 : List NodeSpec := h21Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21Check3 : checkNodesBT h21W h21G h21Mask h21Pools h21Autos h21Empty 3 h21Nodes3 = true := h21Test3_0
def h21Bucket3 : BT (List (List Nat)) := buildBucketsBT h21W h21Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h21G 3 xs.toFinset) h21Bucket3 := buildBucketsBT_sound (by decide) h21Pairs h21WOk h21PoolsOk h21AutosOk h21EmptyOk h21Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h21Bound : Lower h21R h21G 4 := lower_of_forestBT (essPairs := [(VAR 0,4,5),(VAR 2,1,5),(VAR 5,1,33)]) (by decide +kernel) h21Bucket3Ok (by decide +kernel)
def h20R : List Nat := varsOf 45
def h20G : Nat := 0xfaa0faa0a0a0a0a0faa0faa0a0a0a0a0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h20Bound : Lower h20R h20G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,33,41)]) (by decide +kernel) h21Bound
def h22R : List Nat := varsOf 49
def h22G : Nat := 0xffffaaaaaaaa0000ffffaaaaaaaa0000
def h22Pos : List Nat := [33,48,17,17,48,33]
def h22Neg : List Nat := [32,32,1,16,16,1]
def h22Mask : Nat := fullMask 6
def h22Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000,51,3)]
def h22Steps : List (Nat × Nat × Nat) := []
def h22W : BT Decor := buildWiresBT 2 h22Base h22Steps
def h22AutoList : List (List (Nat × Nat)) := [[]]
def h22Autos : BT (List (Nat × Nat)) := btOfList 1 h22AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22Pairs : goodPairs h22G h22Pos h22Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22BaseOk : ∀ x ∈ h22Base, faithful h22Pos h22Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22WOk : btAll (fun x => faithful h22Pos h22Neg x ∧ x.1 < 2^128) h22W := buildWiresBT_faithful h22BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h22G = h22G) h22Autos := btAll_ofList (autos_of (by decide +kernel))
def h22SliceList : List (Option (Nat × Nat)) := []
def h22Slices : BT (Option (Nat × Nat)) := btOfList 1 h22SliceList
def h22Specs : List PoolSpec := []
def h22Pools : BT (Option BoundPool) := buildPoolsBT 1 h22W h22R h22Slices h22Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h22R h22G p.1 p.2) h22Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h22R h22G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h22R h22G c) h22Pools := buildPoolsBT_sound h22SlicesOk
def h22Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h22G (3 - 1) xs.toFinset) h22Empty := trivial
def h22Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22Test3_0 : checkNodesBT h22W h22G h22Mask h22Pools h22Autos h22Empty 3 h22Block3_0 = true := by decide +kernel
def h22Nodes3 : List NodeSpec := h22Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22Check3 : checkNodesBT h22W h22G h22Mask h22Pools h22Autos h22Empty 3 h22Nodes3 = true := h22Test3_0
def h22Bucket3 : BT (List (List Nat)) := buildBucketsBT h22W h22Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h22G 3 xs.toFinset) h22Bucket3 := buildBucketsBT_sound (by decide) h22Pairs h22WOk h22PoolsOk h22AutosOk h22EmptyOk h22Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h22Bound : Lower h22R h22G 4 := lower_of_forestBT (essPairs := [(VAR 0,16,17),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) h22Bucket3Ok (by decide +kernel)
namespace Cofactor12058
def G_0 : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000
def R_0 : List Nat := varsOf 52
def pos_0 : List Nat := [20,20,36,36,48,48,20,36,48]
def neg_0 : List Nat := [16,4,32,4,32,16,32,16,4]
def fmask_0 : Nat := fullMask 9
def base_0 : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcf,0x10a),(0xffff0000ffff0000ffff0000ffff0000,0x173,0xa1),(0xffffffff00000000ffffffff00000000,0x1bc,0x54)]
def steps_0 : List (Nat × Nat × Nat) := []
def W_0 : BT Decor := buildWiresBT 2 base_0 steps_0
def autosL_0 : List (List (Nat × Nat)) := []
def autos_0 : BT (List (Nat × Nat)) := btOfList 1 autosL_0
def slicesL_0 : List (Option (Nat × Nat)) := []
def slices_0 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_0
def ps_0 : List PoolSpec := []
def P_0 : BT (Option BoundPool) := buildPoolsBT 1 W_0 R_0 slices_0 ps_0
lemma gp_0 : goodPairs G_0 pos_0 neg_0 := goodPairs_of (by decide +kernel)
lemma base_0_ok : ∀ x ∈ base_0, faithful pos_0 neg_0 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_0_ok : btAll (fun x => faithful pos_0 neg_0 x ∧ x.1 < 2^128) W_0 := buildWiresBT_faithful base_0_ok
set_option maxRecDepth 500000 in
lemma autos_0_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_0 = G_0) autos_0 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_0_ok : btAll (fun o => ∀ p, o = some p → Slice R_0 G_0 p.1 p.2) slices_0 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_0 G_0 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_0_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_0 G_0 c) P_0 := buildPoolsBT_sound slices_0_ok
def bk_0_init : BT (List (List Nat)) := BT.empty
lemma bk_0_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 (0 - 1) xs.toFinset) bk_0_init := trivial
def nodes_0_0 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_0 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_init 0 nodes_0_0 = true := by decide +kernel
def bk_0_0 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_0
set_option maxRecDepth 500000 in
lemma bk_0_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 0 xs.toFinset) bk_0_0 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_init_ok chk_0_0
def nodes_0_1 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_1 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_0 1 nodes_0_1 = true := by decide +kernel
def bk_0_1 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_1
set_option maxRecDepth 500000 in
lemma bk_0_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 1 xs.toFinset) bk_0_1 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_0_ok chk_0_1
def nodes_0_2 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_2 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_1 2 nodes_0_2 = true := by decide +kernel
def bk_0_2 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_2
set_option maxRecDepth 500000 in
lemma bk_0_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 2 xs.toFinset) bk_0_2 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_1_ok chk_0_2
def nodes_0_3 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_3 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_2 3 nodes_0_3 = true := by decide +kernel
def bk_0_3 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_3
set_option maxRecDepth 500000 in
lemma bk_0_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 3 xs.toFinset) bk_0_3 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_2_ok chk_0_3
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_0_ok : forestRootCheck R_0 G_0 [(VAR 2,20,16),(VAR 4,20,4),(VAR 5,36,4)] = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_0_in : bucketContainsBT bk_0_3 R_0 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_0 : Lower R_0 G_0 4 := lower_of_forestBT root_0_ok bk_0_3_ok root_0_in

def G_6 : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def R_6 : List Nat := varsOf 22
lemma low_6_ok : carryOK [(3,5),(1,3),(1,4),(1,2)] R_6 G_6 R_0 G_0 = true := by decide +kernel
lemma low_6 : Lower R_6 G_6 4 := carry_of low_6_ok low_0

def G_7 : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def R_7 : List Nat := varsOf 38
lemma low_7_ok : carryOK [(1,3),(1,4),(1,2)] R_7 G_7 R_0 G_0 = true := by decide +kernel
lemma low_7 : Lower R_7 G_7 4 := carry_of low_7_ok low_0

def G_9 : Nat := 0xffffcccccccc0000ffffcccccccc0000
def R_9 : List Nat := varsOf 50
lemma low_9_ok : carryOK [(1,2)] R_9 G_9 R_0 G_0 = true := by decide +kernel
lemma low_9 : Lower R_9 G_9 4 := carry_of low_9_ok low_0

def G_10 : Nat := 0xfcfcc0c0c0c00000fcfcc0c0c0c00000
def R_10 : List Nat := varsOf 54
def pos_10 : List Nat := [22,22,22,38,38,38,50,50,50,52,52,52,22,22,22,38,38,38,50,50,50,52,52,52]
def neg_10 : List Nat := [20,18,6,36,34,6,48,34,18,48,36,20,34,36,48,18,20,48,6,20,36,6,18,34]
def fmask_10 : Nat := fullMask 24
def base_10 : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x1ff1ff,0xe491b6),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe3fe3f,0x3d2c2d),(0xffff0000ffff0000ffff0000ffff0000,0xfc7fc7,0x4bcb43),(0xffffffff00000000ffffffff00000000,0xff8ff8,0x9276d8)]
def steps_10 : List (Nat × Nat × Nat) := [(0,0,1),(3,4,2),(0,0,2),(0,4,2),(0,1,2),(3,7,3)]
def W_10 : BT Decor := buildWiresBT 4 base_10 steps_10
def autosL_10 : List (List (Nat × Nat)) := [[],[(4,5)],[(1,2)],[(4,5),(1,2)],[(2,4)],[(2,5),(2,4)],[(1,2),(1,4)],[(2,5),(1,2),(1,4)],[(2,5),(1,4)]]
def autos_10 : BT (List (Nat × Nat)) := btOfList 4 autosL_10
def slicesL_10 : List (Option (Nat × Nat)) := [some (subcubeFast 0 16,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 32,4)]
def slices_10 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_10
def ps_10 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def P_10 : BT (Option BoundPool) := buildPoolsBT 2 W_10 R_10 slices_10 ps_10
lemma gp_10 : goodPairs G_10 pos_10 neg_10 := goodPairs_of (by decide +kernel)
lemma base_10_ok : ∀ x ∈ base_10, faithful pos_10 neg_10 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_10_ok : btAll (fun x => faithful pos_10 neg_10 x ∧ x.1 < 2^128) W_10 := buildWiresBT_faithful base_10_ok
set_option maxRecDepth 500000 in
lemma autos_10_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_10 = G_10) autos_10 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_10_0_ok : sliceDirectCheck 0 16 0 R_10 G_10 R_7 G_7 = true := by decide +kernel
lemma sl_10_0 : Slice R_10 G_10 (subcubeFast 0 16) 4 := slice_fast_direct sl_10_0_ok low_7
lemma sl_10_1_ok : sliceDirectCheck 0 2 0 R_10 G_10 R_0 G_0 = true := by decide +kernel
lemma sl_10_1 : Slice R_10 G_10 (subcubeFast 0 2) 4 := slice_fast_direct sl_10_1_ok low_0
lemma sl_10_2_ok : sliceDirectCheck 0 4 0 R_10 G_10 R_9 G_9 = true := by decide +kernel
lemma sl_10_2 : Slice R_10 G_10 (subcubeFast 0 4) 4 := slice_fast_direct sl_10_2_ok low_9
lemma sl_10_3_ok : sliceDirectCheck 0 32 0 R_10 G_10 R_6 G_6 = true := by decide +kernel
lemma sl_10_3 : Slice R_10 G_10 (subcubeFast 0 32) 4 := slice_fast_direct sl_10_3_ok low_6
set_option maxRecDepth 500000 in
lemma slices_10_ok : btAll (fun o => ∀ p, o = some p → Slice R_10 G_10 p.1 p.2) slices_10 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_10 G_10 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_10_0) (forall_cons (fun _ h => by cases h; exact sl_10_1) (forall_cons (fun _ h => by cases h; exact sl_10_2) (forall_cons (fun _ h => by cases h; exact sl_10_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_10_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_10 G_10 c) P_10 := buildPoolsBT_sound slices_10_ok
def bk_10_init : BT (List (List Nat)) := BT.empty
lemma bk_10_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 (0 - 1) xs.toFinset) bk_10_init := trivial
def nodes_10_0 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_10_0 : checkNodesBT W_10 G_10 fmask_10 P_10 autos_10 bk_10_init 0 nodes_10_0 = true := by decide +kernel
def bk_10_0 : BT (List (List Nat)) := buildBucketsBT W_10 nodes_10_0
set_option maxRecDepth 500000 in
lemma bk_10_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 0 xs.toFinset) bk_10_0 :=
  buildBucketsBT_sound (by decide) gp_10 W_10_ok P_10_ok autos_10_ok bk_10_init_ok chk_10_0
def nodes_10_1 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_10_1 : checkNodesBT W_10 G_10 fmask_10 P_10 autos_10 bk_10_0 1 nodes_10_1 = true := by decide +kernel
def bk_10_1 : BT (List (List Nat)) := buildBucketsBT W_10 nodes_10_1
set_option maxRecDepth 500000 in
lemma bk_10_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 1 xs.toFinset) bk_10_1 :=
  buildBucketsBT_sound (by decide) gp_10 W_10_ok P_10_ok autos_10_ok bk_10_0_ok chk_10_1
def nodes_10_2 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_10_2 : checkNodesBT W_10 G_10 fmask_10 P_10 autos_10 bk_10_1 2 nodes_10_2 = true := by decide +kernel
def bk_10_2 : BT (List (List Nat)) := buildBucketsBT W_10 nodes_10_2
set_option maxRecDepth 500000 in
lemma bk_10_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 2 xs.toFinset) bk_10_2 :=
  buildBucketsBT_sound (by decide) gp_10 W_10_ok P_10_ok autos_10_ok bk_10_1_ok chk_10_2
def nodes_10_3 : List NodeSpec := [([4,6,8,3],[0,1],[]),([9,0,1,2],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_10_3 : checkNodesBT W_10 G_10 fmask_10 P_10 autos_10 bk_10_2 3 nodes_10_3 = true := by decide +kernel
def bk_10_3 : BT (List (List Nat)) := buildBucketsBT W_10 nodes_10_3
set_option maxRecDepth 500000 in
lemma bk_10_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 3 xs.toFinset) bk_10_3 :=
  buildBucketsBT_sound (by decide) gp_10 W_10_ok P_10_ok autos_10_ok bk_10_2_ok chk_10_3
def nodes_10_4 : List NodeSpec := [([5,0,1,2,3],[],[]),([4,6,1,2,3],[0,2],[0]),([7,0,1,2,3],[3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_10_4 : checkNodesBT W_10 G_10 fmask_10 P_10 autos_10 bk_10_3 4 nodes_10_4 = true := by decide +kernel
def bk_10_4 : BT (List (List Nat)) := buildBucketsBT W_10 nodes_10_4
set_option maxRecDepth 500000 in
lemma bk_10_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 4 xs.toFinset) bk_10_4 :=
  buildBucketsBT_sound (by decide) gp_10 W_10_ok P_10_ok autos_10_ok bk_10_3_ok chk_10_4
def nodes_10_5 : List NodeSpec := [([4,0,1,2,3],[2,1,0,3],[0,1,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_10_5 : checkNodesBT W_10 G_10 fmask_10 P_10 autos_10 bk_10_4 5 nodes_10_5 = true := by decide +kernel
def bk_10_5 : BT (List (List Nat)) := buildBucketsBT W_10 nodes_10_5
set_option maxRecDepth 500000 in
lemma bk_10_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 5 xs.toFinset) bk_10_5 :=
  buildBucketsBT_sound (by decide) gp_10 W_10_ok P_10_ok autos_10_ok bk_10_4_ok chk_10_5
def nodes_10_6 : List NodeSpec := [([0,1,2,3],[1,2,0,3],[0,4,5,6,7,8])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_10_6 : checkNodesBT W_10 G_10 fmask_10 P_10 autos_10 bk_10_5 6 nodes_10_6 = true := by decide +kernel
def bk_10_6 : BT (List (List Nat)) := buildBucketsBT W_10 nodes_10_6
set_option maxRecDepth 500000 in
lemma bk_10_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_10 6 xs.toFinset) bk_10_6 :=
  buildBucketsBT_sound (by decide) gp_10 W_10_ok P_10_ok autos_10_ok bk_10_5_ok chk_10_6
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_10_ok : forestRootCheck R_10 G_10 [(VAR 1,22,20),(VAR 2,22,18),(VAR 4,22,6),(VAR 5,38,6)] = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_10_in : bucketContainsBT bk_10_6 R_10 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_10 : Lower R_10 G_10 7 := lower_of_forestBT root_10_ok bk_10_6_ok root_10_in

end Cofactor12058
def h23R : List Nat := varsOf 53
def h23G : Nat := 0xfafaa0a0a0a00000fafaa0a0a0a00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h23Bound : Lower h23R h23G 7 := carry_of (swaps := [(0,1)]) (roots2 := Cofactor12058.R_10) (T2 := Cofactor12058.G_10) (by decide +kernel) Cofactor12058.low_10
def h24R : List Nat := varsOf 57
def h24G : Nat := 0xffaaaaaaaaaa0000ffaaaaaaaaaa0000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h24Bound : Lower h24R h24G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,48,56)]) (by decide +kernel) h22Bound
def h26R : List Nat := varsOf 52
def h26G : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000
def h26Pos : List Nat := [36,48,20,20,48,36]
def h26Neg : List Nat := [32,32,4,16,16,4]
def h26Mask : Nat := fullMask 6
def h26Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xffff0000ffff0000ffff0000ffff0000,30,24),(0xffffffff00000000ffffffff00000000,51,3)]
def h26Steps : List (Nat × Nat × Nat) := []
def h26W : BT Decor := buildWiresBT 2 h26Base h26Steps
def h26AutoList : List (List (Nat × Nat)) := [[]]
def h26Autos : BT (List (Nat × Nat)) := btOfList 1 h26AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26Pairs : goodPairs h26G h26Pos h26Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26BaseOk : ∀ x ∈ h26Base, faithful h26Pos h26Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26WOk : btAll (fun x => faithful h26Pos h26Neg x ∧ x.1 < 2^128) h26W := buildWiresBT_faithful h26BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h26G = h26G) h26Autos := btAll_ofList (autos_of (by decide +kernel))
def h26SliceList : List (Option (Nat × Nat)) := []
def h26Slices : BT (Option (Nat × Nat)) := btOfList 1 h26SliceList
def h26Specs : List PoolSpec := []
def h26Pools : BT (Option BoundPool) := buildPoolsBT 1 h26W h26R h26Slices h26Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h26R h26G p.1 p.2) h26Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h26R h26G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h26R h26G c) h26Pools := buildPoolsBT_sound h26SlicesOk
def h26Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h26G (3 - 1) xs.toFinset) h26Empty := trivial
def h26Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26Test3_0 : checkNodesBT h26W h26G h26Mask h26Pools h26Autos h26Empty 3 h26Block3_0 = true := by decide +kernel
def h26Nodes3 : List NodeSpec := h26Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26Check3 : checkNodesBT h26W h26G h26Mask h26Pools h26Autos h26Empty 3 h26Nodes3 = true := h26Test3_0
def h26Bucket3 : BT (List (List Nat)) := buildBucketsBT h26W h26Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h26G 3 xs.toFinset) h26Bucket3 := buildBucketsBT_sound (by decide) h26Pairs h26WOk h26PoolsOk h26AutosOk h26EmptyOk h26Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h26Bound : Lower h26R h26G 4 := lower_of_forestBT (essPairs := [(VAR 2,16,20),(VAR 4,4,20),(VAR 5,4,36)]) (by decide +kernel) h26Bucket3Ok (by decide +kernel)
def h25R : List Nat := varsOf 60
def h25G : Nat := 0xfff0f0f0f0f00000fff0f0f0f0f00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h25Bound : Lower h25R h25G 5 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,48,56)]) (by decide +kernel) h26Bound
def h27R : List Nat := varsOf 61
def h27G : Nat := 0xfaa0a0a0a0a00000faa0a0a0a0a00000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h27Bound : Lower h27R h27G 8 := lift_of (z := 0) (o := 8) (essPairs := [(VAR 3,49,57)]) (by decide +kernel) h23Bound
def h28R : List Nat := varsOf 26
def h28G : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00
def h28Pos : List Nat := [18,24,10,10,24,18]
def h28Neg : List Nat := [16,16,2,8,8,2]
def h28Mask : Nat := fullMask 6
def h28Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000,51,3)]
def h28Steps : List (Nat × Nat × Nat) := []
def h28W : BT Decor := buildWiresBT 2 h28Base h28Steps
def h28AutoList : List (List (Nat × Nat)) := [[]]
def h28Autos : BT (List (Nat × Nat)) := btOfList 1 h28AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28Pairs : goodPairs h28G h28Pos h28Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28BaseOk : ∀ x ∈ h28Base, faithful h28Pos h28Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28WOk : btAll (fun x => faithful h28Pos h28Neg x ∧ x.1 < 2^128) h28W := buildWiresBT_faithful h28BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h28G = h28G) h28Autos := btAll_ofList (autos_of (by decide +kernel))
def h28SliceList : List (Option (Nat × Nat)) := []
def h28Slices : BT (Option (Nat × Nat)) := btOfList 1 h28SliceList
def h28Specs : List PoolSpec := []
def h28Pools : BT (Option BoundPool) := buildPoolsBT 1 h28W h28R h28Slices h28Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h28R h28G p.1 p.2) h28Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h28R h28G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h28R h28G c) h28Pools := buildPoolsBT_sound h28SlicesOk
def h28Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h28G (3 - 1) xs.toFinset) h28Empty := trivial
def h28Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28Test3_0 : checkNodesBT h28W h28G h28Mask h28Pools h28Autos h28Empty 3 h28Block3_0 = true := by decide +kernel
def h28Nodes3 : List NodeSpec := h28Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28Check3 : checkNodesBT h28W h28G h28Mask h28Pools h28Autos h28Empty 3 h28Nodes3 = true := h28Test3_0
def h28Bucket3 : BT (List (List Nat)) := buildBucketsBT h28W h28Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h28G 3 xs.toFinset) h28Bucket3 := buildBucketsBT_sound (by decide) h28Pairs h28WOk h28PoolsOk h28AutosOk h28EmptyOk h28Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h28Bound : Lower h28R h28G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) h28Bucket3Ok (by decide +kernel)
def h29R : List Nat := varsOf 28
def h29G : Nat := 0xfff0f000fff0f000fff0f000fff0f000
def h29Pos : List Nat := [20,24,12,12,24,20]
def h29Neg : List Nat := [16,16,4,8,8,4]
def h29Mask : Nat := fullMask 6
def h29Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffff0000ffff0000ffff0000ffff0000,51,3)]
def h29Steps : List (Nat × Nat × Nat) := []
def h29W : BT Decor := buildWiresBT 2 h29Base h29Steps
def h29AutoList : List (List (Nat × Nat)) := [[]]
def h29Autos : BT (List (Nat × Nat)) := btOfList 1 h29AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29Pairs : goodPairs h29G h29Pos h29Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29BaseOk : ∀ x ∈ h29Base, faithful h29Pos h29Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29WOk : btAll (fun x => faithful h29Pos h29Neg x ∧ x.1 < 2^128) h29W := buildWiresBT_faithful h29BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h29G = h29G) h29Autos := btAll_ofList (autos_of (by decide +kernel))
def h29SliceList : List (Option (Nat × Nat)) := []
def h29Slices : BT (Option (Nat × Nat)) := btOfList 1 h29SliceList
def h29Specs : List PoolSpec := []
def h29Pools : BT (Option BoundPool) := buildPoolsBT 1 h29W h29R h29Slices h29Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h29R h29G p.1 p.2) h29Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h29R h29G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h29R h29G c) h29Pools := buildPoolsBT_sound h29SlicesOk
def h29Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h29G (3 - 1) xs.toFinset) h29Empty := trivial
def h29Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29Test3_0 : checkNodesBT h29W h29G h29Mask h29Pools h29Autos h29Empty 3 h29Block3_0 = true := by decide +kernel
def h29Nodes3 : List NodeSpec := h29Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29Check3 : checkNodesBT h29W h29G h29Mask h29Pools h29Autos h29Empty 3 h29Nodes3 = true := h29Test3_0
def h29Bucket3 : BT (List (List Nat)) := buildBucketsBT h29W h29Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h29G 3 xs.toFinset) h29Bucket3 := buildBucketsBT_sound (by decide) h29Pairs h29WOk h29PoolsOk h29AutosOk h29EmptyOk h29Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h29Bound : Lower h29R h29G 4 := lower_of_forestBT (essPairs := [(VAR 2,8,12),(VAR 3,4,12),(VAR 4,4,20)]) (by decide +kernel) h29Bucket3Ok (by decide +kernel)
def h30R : List Nat := varsOf 30
def h30G : Nat := 0xfcc0c000fcc0c000fcc0c000fcc0c000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h30Bound : Lower h30R h30G 7 := carry_of (swaps := [(3,4),(4,5)]) (roots2 := Cofactor12058.R_10) (T2 := Cofactor12058.G_10) (by decide +kernel) Cofactor12058.low_10
def h31R : List Nat := varsOf 42
def h31G : Nat := 0xffccffcccc00cc00ffccffcccc00cc00
def h31Pos : List Nat := [34,40,10,10,40,34]
def h31Neg : List Nat := [32,32,2,8,8,2]
def h31Mask : Nat := fullMask 6
def h31Base : List Decor := [(0xcccccccccccccccccccccccccccccccc,45,36),(0xff00ff00ff00ff00ff00ff00ff00ff00,30,24),(0xffffffff00000000ffffffff00000000,51,3)]
def h31Steps : List (Nat × Nat × Nat) := []
def h31W : BT Decor := buildWiresBT 2 h31Base h31Steps
def h31AutoList : List (List (Nat × Nat)) := [[]]
def h31Autos : BT (List (Nat × Nat)) := btOfList 1 h31AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31Pairs : goodPairs h31G h31Pos h31Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31BaseOk : ∀ x ∈ h31Base, faithful h31Pos h31Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31WOk : btAll (fun x => faithful h31Pos h31Neg x ∧ x.1 < 2^128) h31W := buildWiresBT_faithful h31BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h31G = h31G) h31Autos := btAll_ofList (autos_of (by decide +kernel))
def h31SliceList : List (Option (Nat × Nat)) := []
def h31Slices : BT (Option (Nat × Nat)) := btOfList 1 h31SliceList
def h31Specs : List PoolSpec := []
def h31Pools : BT (Option BoundPool) := buildPoolsBT 1 h31W h31R h31Slices h31Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h31R h31G p.1 p.2) h31Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h31R h31G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h31R h31G c) h31Pools := buildPoolsBT_sound h31SlicesOk
def h31Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h31G (3 - 1) xs.toFinset) h31Empty := trivial
def h31Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31Test3_0 : checkNodesBT h31W h31G h31Mask h31Pools h31Autos h31Empty 3 h31Block3_0 = true := by decide +kernel
def h31Nodes3 : List NodeSpec := h31Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31Check3 : checkNodesBT h31W h31G h31Mask h31Pools h31Autos h31Empty 3 h31Nodes3 = true := h31Test3_0
def h31Bucket3 : BT (List (List Nat)) := buildBucketsBT h31W h31Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h31G 3 xs.toFinset) h31Bucket3 := buildBucketsBT_sound (by decide) h31Pairs h31WOk h31PoolsOk h31AutosOk h31EmptyOk h31Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h31Bound : Lower h31R h31G 4 := lower_of_forestBT (essPairs := [(VAR 1,8,10),(VAR 3,2,10),(VAR 5,2,34)]) (by decide +kernel) h31Bucket3Ok (by decide +kernel)
def h34R : List Nat := varsOf 58
def h34G : Nat := 0xffcccc00cc00cc00ffcccc00cc00cc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h34Bound : Lower h34R h34G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,34,50)]) (by decide +kernel) h31Bound
namespace Cofactor12116
def G_0 : Nat := 0xfff0fff0f000f000fff0fff0f000f000
def R_0 : List Nat := varsOf 44
def pos_0 : List Nat := [12,12,36,36,40,40,12,36,40]
def neg_0 : List Nat := [8,4,32,4,32,8,32,8,4]
def fmask_0 : Nat := fullMask 9
def base_0 : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcf,0x10a),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x173,0xa1),(0xffffffff00000000ffffffff00000000,0x1bc,0x54)]
def steps_0 : List (Nat × Nat × Nat) := []
def W_0 : BT Decor := buildWiresBT 2 base_0 steps_0
def autosL_0 : List (List (Nat × Nat)) := []
def autos_0 : BT (List (Nat × Nat)) := btOfList 1 autosL_0
def slicesL_0 : List (Option (Nat × Nat)) := []
def slices_0 : BT (Option (Nat × Nat)) := btOfList 1 slicesL_0
def ps_0 : List PoolSpec := []
def P_0 : BT (Option BoundPool) := buildPoolsBT 1 W_0 R_0 slices_0 ps_0
lemma gp_0 : goodPairs G_0 pos_0 neg_0 := goodPairs_of (by decide +kernel)
lemma base_0_ok : ∀ x ∈ base_0, faithful pos_0 neg_0 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_0_ok : btAll (fun x => faithful pos_0 neg_0 x ∧ x.1 < 2^128) W_0 := buildWiresBT_faithful base_0_ok
set_option maxRecDepth 500000 in
lemma autos_0_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_0 = G_0) autos_0 := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 500000 in
lemma slices_0_ok : btAll (fun o => ∀ p, o = some p → Slice R_0 G_0 p.1 p.2) slices_0 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_0 G_0 p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 500000 in
lemma P_0_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_0 G_0 c) P_0 := buildPoolsBT_sound slices_0_ok
def bk_0_init : BT (List (List Nat)) := BT.empty
lemma bk_0_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 (0 - 1) xs.toFinset) bk_0_init := trivial
def nodes_0_0 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_0 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_init 0 nodes_0_0 = true := by decide +kernel
def bk_0_0 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_0
set_option maxRecDepth 500000 in
lemma bk_0_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 0 xs.toFinset) bk_0_0 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_init_ok chk_0_0
def nodes_0_1 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_1 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_0 1 nodes_0_1 = true := by decide +kernel
def bk_0_1 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_1
set_option maxRecDepth 500000 in
lemma bk_0_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 1 xs.toFinset) bk_0_1 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_0_ok chk_0_1
def nodes_0_2 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_2 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_1 2 nodes_0_2 = true := by decide +kernel
def bk_0_2 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_2
set_option maxRecDepth 500000 in
lemma bk_0_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 2 xs.toFinset) bk_0_2 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_1_ok chk_0_2
def nodes_0_3 : List NodeSpec := [([0,1,2],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_0_3 : checkNodesBT W_0 G_0 fmask_0 P_0 autos_0 bk_0_2 3 nodes_0_3 = true := by decide +kernel
def bk_0_3 : BT (List (List Nat)) := buildBucketsBT W_0 nodes_0_3
set_option maxRecDepth 500000 in
lemma bk_0_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_0 3 xs.toFinset) bk_0_3 :=
  buildBucketsBT_sound (by decide) gp_0 W_0_ok P_0_ok autos_0_ok bk_0_2_ok chk_0_3
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_0_ok : forestRootCheck R_0 G_0 [(VAR 2,12,8),(VAR 3,12,4),(VAR 5,36,4)] = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_0_in : bucketContainsBT bk_0_3 R_0 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_0 : Lower R_0 G_0 4 := lower_of_forestBT root_0_ok bk_0_3_ok root_0_in

def G_8 : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def R_8 : List Nat := varsOf 14
lemma low_8_ok : carryOK [(1,4),(1,5),(1,3),(1,2)] R_8 G_8 R_0 G_0 = true := by decide +kernel
lemma low_8 : Lower R_8 G_8 4 := carry_of low_8_ok low_0

def G_10 : Nat := 0xfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0
def R_10 : List Nat := varsOf 38
lemma low_10_ok : carryOK [(1,3),(1,2)] R_10 G_10 R_0 G_0 = true := by decide +kernel
lemma low_10 : Lower R_10 G_10 4 := carry_of low_10_ok low_0

def G_14 : Nat := 0xffccffcccc00cc00ffccffcccc00cc00
def R_14 : List Nat := varsOf 42
lemma low_14_ok : carryOK [(1,2)] R_14 G_14 R_0 G_0 = true := by decide +kernel
lemma low_14 : Lower R_14 G_14 4 := carry_of low_14_ok low_0

def G_20 : Nat := 0xfcc0fcc0c000c000fcc0fcc0c000c000
def R_20 : List Nat := varsOf 46
def pos_20 : List Nat := [14,14,14,38,38,38,42,42,42,44,44,44,14,14,14,38,38,38,42,42,42,44,44,44]
def neg_20 : List Nat := [12,10,6,36,34,6,40,34,10,40,36,12,34,36,40,10,12,40,6,12,36,6,10,34]
def fmask_20 : Nat := fullMask 24
def base_20 : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x1ff1ff,0xe491b6),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xe3fe3f,0x3d2c2d),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xfc7fc7,0x4bcb43),(0xffffffff00000000ffffffff00000000,0xff8ff8,0x9276d8)]
def steps_20 : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(3,4,2),(0,4,2),(0,1,2),(3,7,3)]
def W_20 : BT Decor := buildWiresBT 4 base_20 steps_20
def autosL_20 : List (List (Nat × Nat)) := [[],[(3,5)],[(1,2)],[(3,5),(1,2)],[(2,3)],[(2,5),(2,3)],[(1,2),(1,3)],[(2,5),(1,2),(1,3)],[(2,5),(1,3)]]
def autos_20 : BT (List (Nat × Nat)) := btOfList 4 autosL_20
def slicesL_20 : List (Option (Nat × Nat)) := [some (subcubeFast 0 8,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 32,4)]
def slices_20 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_20
def ps_20 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def P_20 : BT (Option BoundPool) := buildPoolsBT 2 W_20 R_20 slices_20 ps_20
lemma gp_20 : goodPairs G_20 pos_20 neg_20 := goodPairs_of (by decide +kernel)
lemma base_20_ok : ∀ x ∈ base_20, faithful pos_20 neg_20 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_20_ok : btAll (fun x => faithful pos_20 neg_20 x ∧ x.1 < 2^128) W_20 := buildWiresBT_faithful base_20_ok
set_option maxRecDepth 500000 in
lemma autos_20_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_20 = G_20) autos_20 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_20_0_ok : sliceDirectCheck 0 8 0 R_20 G_20 R_10 G_10 = true := by decide +kernel
lemma sl_20_0 : Slice R_20 G_20 (subcubeFast 0 8) 4 := slice_fast_direct sl_20_0_ok low_10
lemma sl_20_1_ok : sliceDirectCheck 0 2 0 R_20 G_20 R_0 G_0 = true := by decide +kernel
lemma sl_20_1 : Slice R_20 G_20 (subcubeFast 0 2) 4 := slice_fast_direct sl_20_1_ok low_0
lemma sl_20_2_ok : sliceDirectCheck 0 4 0 R_20 G_20 R_14 G_14 = true := by decide +kernel
lemma sl_20_2 : Slice R_20 G_20 (subcubeFast 0 4) 4 := slice_fast_direct sl_20_2_ok low_14
lemma sl_20_3_ok : sliceDirectCheck 0 32 0 R_20 G_20 R_8 G_8 = true := by decide +kernel
lemma sl_20_3 : Slice R_20 G_20 (subcubeFast 0 32) 4 := slice_fast_direct sl_20_3_ok low_8
set_option maxRecDepth 500000 in
lemma slices_20_ok : btAll (fun o => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) slices_20 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_20 G_20 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_20_0) (forall_cons (fun _ h => by cases h; exact sl_20_1) (forall_cons (fun _ h => by cases h; exact sl_20_2) (forall_cons (fun _ h => by cases h; exact sl_20_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_20_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_20 G_20 c) P_20 := buildPoolsBT_sound slices_20_ok
def bk_20_init : BT (List (List Nat)) := BT.empty
lemma bk_20_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 (0 - 1) xs.toFinset) bk_20_init := trivial
def nodes_20_0 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_20_0 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_init 0 nodes_20_0 = true := by decide +kernel
def bk_20_0 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_0
set_option maxRecDepth 500000 in
lemma bk_20_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 0 xs.toFinset) bk_20_0 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_init_ok chk_20_0
def nodes_20_1 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_20_1 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_0 1 nodes_20_1 = true := by decide +kernel
def bk_20_1 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_1
set_option maxRecDepth 500000 in
lemma bk_20_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 1 xs.toFinset) bk_20_1 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_0_ok chk_20_1
def nodes_20_2 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_20_2 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_1 2 nodes_20_2 = true := by decide +kernel
def bk_20_2 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_2
set_option maxRecDepth 500000 in
lemma bk_20_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 2 xs.toFinset) bk_20_2 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_1_ok chk_20_2
def nodes_20_3 : List NodeSpec := [([4,5,8,3],[0,1],[]),([9,0,1,2],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_20_3 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_2 3 nodes_20_3 = true := by decide +kernel
def bk_20_3 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_3
set_option maxRecDepth 500000 in
lemma bk_20_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 3 xs.toFinset) bk_20_3 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_2_ok chk_20_3
def nodes_20_4 : List NodeSpec := [([4,5,1,2,3],[0,2],[0]),([6,0,1,2,3],[],[]),([7,0,1,2,3],[3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_20_4 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_3 4 nodes_20_4 = true := by decide +kernel
def bk_20_4 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_4
set_option maxRecDepth 500000 in
lemma bk_20_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 4 xs.toFinset) bk_20_4 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_3_ok chk_20_4
def nodes_20_5 : List NodeSpec := [([4,0,1,2,3],[2,1,0,3],[0,1,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_20_5 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_4 5 nodes_20_5 = true := by decide +kernel
def bk_20_5 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_5
set_option maxRecDepth 500000 in
lemma bk_20_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 5 xs.toFinset) bk_20_5 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_4_ok chk_20_5
def nodes_20_6 : List NodeSpec := [([0,1,2,3],[1,2,0,3],[0,4,5,6,7,8])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_20_6 : checkNodesBT W_20 G_20 fmask_20 P_20 autos_20 bk_20_5 6 nodes_20_6 = true := by decide +kernel
def bk_20_6 : BT (List (List Nat)) := buildBucketsBT W_20 nodes_20_6
set_option maxRecDepth 500000 in
lemma bk_20_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_20 6 xs.toFinset) bk_20_6 :=
  buildBucketsBT_sound (by decide) gp_20 W_20_ok P_20_ok autos_20_ok bk_20_5_ok chk_20_6
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_20_ok : forestRootCheck R_20 G_20 [(VAR 1,14,12),(VAR 2,14,10),(VAR 3,14,6),(VAR 5,38,6)] = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_20_in : bucketContainsBT bk_20_6 R_20 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_20 : Lower R_20 G_20 7 := lower_of_forestBT root_20_ok bk_20_6_ok root_20_in

def G_23 : Nat := 0xfffcfffcfcc0fcc0fffcfffcfcc0fcc0
def R_23 : List Nat := varsOf 46
def pos_23 : List Nat := [6,6,10,10,12,12,34,34,36,36,40,40,6,6,10,10,12,12,34,34,36,36,40,40]
def neg_23 : List Nat := [4,2,8,2,8,4,32,2,32,4,32,8,8,32,4,32,2,32,4,8,2,8,2,4]
def fmask_23 : Nat := fullMask 24
def base_23 : List Decor := [(0xcccccccccccccccccccccccccccccccc,0xcf0cf,0x51008a),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x333333,0x844221),(0xff00ff00ff00ff00ff00ff00ff00ff00,0xc3cc3c,0x281814),(0xffffffff00000000ffffffff00000000,0xfc0fc0,0x2a540)]
def steps_23 : List (Nat × Nat × Nat) := [(1,0,1),(2,4,2),(1,4,2),(1,0,2),(2,6,3),(1,1,2)]
def W_23 : BT Decor := buildWiresBT 4 base_23 steps_23
def autosL_23 : List (List (Nat × Nat)) := [[],[(3,5)],[(1,2)],[(3,5),(1,2)],[(2,3)],[(2,5),(2,3)],[(1,2),(1,3)],[(2,5),(1,2),(1,3)],[(2,5),(1,3)]]
def autos_23 : BT (List (Nat × Nat)) := btOfList 4 autosL_23
def slicesL_23 : List (Option (Nat × Nat)) := [some (subcubeFast 4 0,4),some (subcubeFast 2 0,4),some (subcubeFast 32 0,4),some (subcubeFast 8 0,4)]
def slices_23 : BT (Option (Nat × Nat)) := btOfList 2 slicesL_23
def ps_23 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def P_23 : BT (Option BoundPool) := buildPoolsBT 2 W_23 R_23 slices_23 ps_23
lemma gp_23 : goodPairs G_23 pos_23 neg_23 := goodPairs_of (by decide +kernel)
lemma base_23_ok : ∀ x ∈ base_23, faithful pos_23 neg_23 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_23_ok : btAll (fun x => faithful pos_23 neg_23 x ∧ x.1 < 2^128) W_23 := buildWiresBT_faithful base_23_ok
set_option maxRecDepth 500000 in
lemma autos_23_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_23 = G_23) autos_23 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_23_0_ok : sliceDirectCheck 4 0 0 R_23 G_23 R_14 G_14 = true := by decide +kernel
lemma sl_23_0 : Slice R_23 G_23 (subcubeFast 4 0) 4 := slice_fast_direct sl_23_0_ok low_14
lemma sl_23_1_ok : sliceDirectCheck 2 0 0 R_23 G_23 R_0 G_0 = true := by decide +kernel
lemma sl_23_1 : Slice R_23 G_23 (subcubeFast 2 0) 4 := slice_fast_direct sl_23_1_ok low_0
lemma sl_23_2_ok : sliceDirectCheck 32 0 0 R_23 G_23 R_8 G_8 = true := by decide +kernel
lemma sl_23_2 : Slice R_23 G_23 (subcubeFast 32 0) 4 := slice_fast_direct sl_23_2_ok low_8
lemma sl_23_3_ok : sliceDirectCheck 8 0 0 R_23 G_23 R_10 G_10 = true := by decide +kernel
lemma sl_23_3 : Slice R_23 G_23 (subcubeFast 8 0) 4 := slice_fast_direct sl_23_3_ok low_10
set_option maxRecDepth 500000 in
lemma slices_23_ok : btAll (fun o => ∀ p, o = some p → Slice R_23 G_23 p.1 p.2) slices_23 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_23 G_23 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_23_0) (forall_cons (fun _ h => by cases h; exact sl_23_1) (forall_cons (fun _ h => by cases h; exact sl_23_2) (forall_cons (fun _ h => by cases h; exact sl_23_3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 500000 in
lemma P_23_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_23 G_23 c) P_23 := buildPoolsBT_sound slices_23_ok
def bk_23_init : BT (List (List Nat)) := BT.empty
lemma bk_23_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 (0 - 1) xs.toFinset) bk_23_init := trivial
def nodes_23_0 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_23_0 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_init 0 nodes_23_0 = true := by decide +kernel
def bk_23_0 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_0
set_option maxRecDepth 500000 in
lemma bk_23_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 0 xs.toFinset) bk_23_0 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_init_ok chk_23_0
def nodes_23_1 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_23_1 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_0 1 nodes_23_1 = true := by decide +kernel
def bk_23_1 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_1
set_option maxRecDepth 500000 in
lemma bk_23_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 1 xs.toFinset) bk_23_1 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_0_ok chk_23_1
def nodes_23_2 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_23_2 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_1 2 nodes_23_2 = true := by decide +kernel
def bk_23_2 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_2
set_option maxRecDepth 500000 in
lemma bk_23_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 2 xs.toFinset) bk_23_2 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_1_ok chk_23_2
def nodes_23_3 : List NodeSpec := [([8,0,1,2],[],[]),([4,7,9,3],[0,1],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_23_3 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_2 3 nodes_23_3 = true := by decide +kernel
def bk_23_3 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_3
set_option maxRecDepth 500000 in
lemma bk_23_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 3 xs.toFinset) bk_23_3 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_2_ok chk_23_3
def nodes_23_4 : List NodeSpec := [([5,0,1,2,3],[],[]),([0,1,2,6,3],[2],[0]),([1,4,2,7,3],[0,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_23_4 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_3 4 nodes_23_4 = true := by decide +kernel
def bk_23_4 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_4
set_option maxRecDepth 500000 in
lemma bk_23_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 4 xs.toFinset) bk_23_4 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_3_ok chk_23_4
def nodes_23_5 : List NodeSpec := [([0,1,4,2,3],[0,1,3,2],[0,1,2,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_23_5 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_4 5 nodes_23_5 = true := by decide +kernel
def bk_23_5 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_5
set_option maxRecDepth 500000 in
lemma bk_23_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 5 xs.toFinset) bk_23_5 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_4_ok chk_23_5
def nodes_23_6 : List NodeSpec := [([0,1,2,3],[0,1,3,2],[0,4,5,6,7,8])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_23_6 : checkNodesBT W_23 G_23 fmask_23 P_23 autos_23 bk_23_5 6 nodes_23_6 = true := by decide +kernel
def bk_23_6 : BT (List (List Nat)) := buildBucketsBT W_23 nodes_23_6
set_option maxRecDepth 500000 in
lemma bk_23_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_23 6 xs.toFinset) bk_23_6 :=
  buildBucketsBT_sound (by decide) gp_23 W_23_ok P_23_ok autos_23_ok bk_23_5_ok chk_23_6
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_23_ok : forestRootCheck R_23 G_23 [(VAR 1,6,4),(VAR 2,6,2),(VAR 3,10,2),(VAR 5,34,2)] = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_23_in : bucketContainsBT bk_23_6 R_23 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_23 : Lower R_23 G_23 7 := lower_of_forestBT root_23_ok bk_23_6_ok root_23_in

end Cofactor12116
def h37R : List Nat := varsOf 15
def h37G : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h37Bound : Lower h37R h37G 7 := carry_of (swaps := [(4,5),(0,1),(1,2),(2,3),(3,4)]) (roots2 := Cofactor12116.R_23) (T2 := Cofactor12116.G_23) (by decide +kernel) Cofactor12116.low_23
def h38R : List Nat := varsOf 23
def h38G : Nat := 0xfefee8e8fefee8e8fefee8e8fefee8e8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h38Bound : Lower h38R h38G 7 := carry_of (swaps := [(4,5),(0,1),(1,2),(2,3)]) (roots2 := Cofactor12116.R_23) (T2 := Cofactor12116.G_23) (by decide +kernel) Cofactor12116.low_23
def h39R : List Nat := varsOf 27
def h39G : Nat := 0xffeeeeaaffeeeeaaffeeeeaaffeeeeaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h39Bound : Lower h39R h39G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) h28Bound
def h40R : List Nat := varsOf 29
def h40G : Nat := 0xfffafaaafffafaaafffafaaafffafaaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h40Bound : Lower h40R h40G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) h29Bound
namespace Cofactor12116
def G_9 : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
def R_9 : List Nat := varsOf 22
lemma low_9_ok : carryOK [(4,5),(1,3),(1,2)] R_9 G_9 R_0 G_0 = true := by decide +kernel
lemma low_9 : Lower R_9 G_9 4 := carry_of low_9_ok low_0

def G_13 : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00
def R_13 : List Nat := varsOf 26
lemma low_13_ok : carryOK [(4,5),(1,2)] R_13 G_13 R_0 G_0 = true := by decide +kernel
lemma low_13 : Lower R_13 G_13 4 := carry_of low_13_ok low_0

def G_15 : Nat := 0xfff0f000fff0f000fff0f000fff0f000
def R_15 : List Nat := varsOf 28
lemma low_15_ok : carryOK [(4,5)] R_15 G_15 R_0 G_0 = true := by decide +kernel
lemma low_15 : Lower R_15 G_15 4 := carry_of low_15_ok low_0

def G_17 : Nat := 0xffffcccccccc0000ffffcccccccc0000
def R_17 : List Nat := varsOf 50
lemma low_17_ok : carryOK [(3,4),(1,2)] R_17 G_17 R_0 G_0 = true := by decide +kernel
lemma low_17 : Lower R_17 G_17 4 := carry_of low_17_ok low_0

def G_18 : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000
def R_18 : List Nat := varsOf 52
lemma low_18_ok : carryOK [(3,4)] R_18 G_18 R_0 G_0 = true := by decide +kernel
lemma low_18 : Lower R_18 G_18 4 := carry_of low_18_ok low_0

def G_21 : Nat := 0xfcc0fcc0fc00fc00fcc0fcc0fc00fc00
def R_21 : List Nat := varsOf 46
lemma low_21_ok : liftCheck 0 32 R_21 G_21 R_8 G_8 [(VAR 5,38,6)] = true := by decide +kernel
lemma low_21 : Lower R_21 G_21 5 := lift_of low_21_ok low_8

def G_22 : Nat := 0xfff0f000f000f000fff0f000f000f000
def R_22 : List Nat := varsOf 60
lemma low_22_ok : liftCheck 0 16 R_22 G_22 R_0 G_0 [(VAR 4,52,36)] = true := by decide +kernel
lemma low_22 : Lower R_22 G_22 5 := lift_of low_22_ok low_0

def G_24 : Nat := 0xfffffff0fff0ff00fffffff0fff0ff00
def R_24 : List Nat := varsOf 60
lemma low_24_ok : liftCheck 8 0 R_24 G_24 R_18 G_18 [(VAR 3,8,0)] = true := by decide +kernel
lemma low_24 : Lower R_24 G_24 5 := lift_of low_24_ok low_18

def G_41 : Nat := 0xfcc0fc00fcc0fc00fcc0fc00fcc0fc00
def R_41 : List Nat := varsOf 30
lemma low_41_ok : carryOK [(4,5)] R_41 G_41 R_21 G_21 = true := by decide +kernel
lemma low_41 : Lower R_41 G_41 5 := carry_of low_41_ok low_21

def G_42 : Nat := 0xfcfcc0c0c0c00000fcfcc0c0c0c00000
def R_42 : List Nat := varsOf 54
lemma low_42_ok : carryOK [(3,4)] R_42 G_42 R_20 G_20 = true := by decide +kernel
lemma low_42 : Lower R_42 G_42 7 := carry_of low_42_ok low_20

def G_48 : Nat := 0xffcccc00cc00cc00ffcccc00cc00cc00
def R_48 : List Nat := varsOf 58
lemma low_48_ok : carryOK [(1,2)] R_48 G_48 R_22 G_22 = true := by decide +kernel
lemma low_48 : Lower R_48 G_48 5 := carry_of low_48_ok low_22

def G_53 : Nat := 0xfffcfcc0fffcfcc0fffcfcc0fffcfcc0
def R_53 : List Nat := varsOf 30
lemma low_53_ok : carryOK [(4,5)] R_53 G_53 R_23 G_23 = true := by decide +kernel
lemma low_53 : Lower R_53 G_53 7 := carry_of low_53_ok low_23

def G_54 : Nat := 0xffffffccffccff00ffffffccffccff00
def R_54 : List Nat := varsOf 58
lemma low_54_ok : carryOK [(1,2)] R_54 G_54 R_24 G_24 = true := by decide +kernel
lemma low_54 : Lower R_54 G_54 5 := carry_of low_54_ok low_24

def G_60 : Nat := 0xfffcfcc0fcc0fc00fffcfcc0fcc0fc00
def R_60 : List Nat := varsOf 62
def pos_60 : List Nat := [10,10,12,12,14,22,22,22,26,26,28,28,38,38,38,42,42,44,44,50,50,50,52,52,52,56,56,56,10,10,10,10,10,10,10,10,12,12,12,12,12,12,12,12,22,22,22,22,22,38,38,38,38,38,50,50,50,50,50,52,52,52,52,52,56,56,56,56,56]
def neg_60 : List Nat := [8,2,8,4,6,20,18,6,24,18,24,20,36,34,6,40,34,40,36,48,34,18,48,36,20,48,40,24,6,18,20,24,34,36,40,48,6,18,20,24,34,36,40,48,24,34,36,40,48,18,20,24,40,48,6,20,24,36,40,6,18,24,34,40,6,18,20,34,36]
def fmask_60 : Nat := fullMask 69
def base_60 : List Decor := [(0xcccccccccccccccccccccccccccccccc,0x7fff00ff039f3f3,0xb58422131303162d2),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xf83ffff001c67cfc,0x150ac44252518458b8),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x1f00000ffffe078f1f,0xa51894848c028505),(0xffff0000ffff0000ffff0000ffff0000,0x1fffc1f0000ff80fe0,0x631af18e8eb680f60),(0xffffffff00000000ffffffff00000000,0x1ffffe00000ffff000,0x18c631ef0f06dfb000)]
def steps_60 : List (Nat × Nat × Nat) := [(0,3,4),(3,0,3),(0,0,3),(2,0,2),(1,0,2),(0,0,1),(1,0,1),(3,2,3),(2,0,1),(1,0,5),(3,12,4),(3,12,0),(1,12,0),(3,1,4),(3,6,4),(0,6,4),(1,6,2),(3,6,1),(0,12,4),(0,1,4),(1,2,5),(3,7,1),(1,7,1),(0,8,3),(3,8,1),(3,2,4),(0,9,3),(0,1,9),(0,7,4),(0,1,3),(3,0,1),(2,13,2),(1,13,2),(3,1,3),(2,0,5),(1,7,2),(3,9,3),(3,13,3),(0,13,3),(2,10,2),(1,6,1),(3,7,4),(3,11,3),(0,11,3),(2,11,2),(1,10,2),(3,1,9),(3,8,3),(3,10,3),(1,11,2),(1,8,1),(0,10,3),(3,0,25),(2,0,25),(1,0,25),(0,0,25),(1,39,2),(1,39,1),(3,2,14),(1,1,5),(1,30,1),(1,18,2),(1,7,24),(1,33,2),(3,1,40),(0,40,4),(0,1,40),(1,26,2),(2,27,2),(2,1,5),(3,38,4),(3,34,4),(1,0,34),(2,9,5),(1,33,1),(0,9,4),(3,31,4),(0,31,4),(3,33,1),(2,1,31),(3,38,9),(3,40,4),(3,34,9),(1,34,2),(3,51,3),(3,1,14),(1,22,2),(0,32,3),(0,11,4),(3,10,11),(0,54,3),(2,11,5),(0,50,3),(1,13,34),(3,13,9),(1,34,9),(1,48,2),(3,48,4),(1,8,34),(3,50,3),(1,13,5),(0,34,4),(0,48,4),(3,56,4),(1,56,2),(2,0,34),(1,8,5),(1,10,5),(2,1,40),(3,32,3),(1,1,40),(1,11,5),(3,60,1),(1,60,1),(3,7,65),(2,67,2),(2,1,68),(0,1,68),(1,24,2),(0,115,4),(1,106,2),(3,39,9),(2,55,5),(2,1,82),(3,92,4),(0,0,88),(1,24,40),(3,71,4),(3,110,9),(3,23,11),(3,0,88),(2,49,5),(3,2,105),(1,23,13),(0,94,3),(3,24,40),(1,37,5),(0,1,59),(3,2,116),(3,39,11),(3,10,25),(1,107,2),(1,1,68),(2,54,5),(2,94,2),(3,13,25),(0,11,25),(3,1,59),(3,1,68),(2,50,5),(1,23,10),(1,51,34),(3,94,3),(1,94,2),(1,51,5),(3,44,11),(1,96,2),(3,74,9),(3,106,9),(3,2,112),(1,50,5),(3,60,59),(3,39,54),(3,157,4),(3,139,4),(1,94,5),(1,10,107),(3,71,115),(1,157,2),(3,12,94),(2,94,5),(1,12,94),(0,149,3),(1,139,2),(0,158,3),(0,157,4),(0,139,4),(3,158,3),(3,149,3),(3,174,4),(1,181,2),(0,11,165)]
def W_60 : BT Decor := buildWiresBT 8 base_60 steps_60
def autosL_60 : List (List (Nat × Nat)) := [[],[(4,5)],[(1,2)],[(4,5),(1,2)]]
def autos_60 : BT (List (Nat × Nat)) := btOfList 2 autosL_60
def slicesL_60 : List (Option (Nat × Nat)) := [some (subcubeFast 0 16,7),some (subcubeFast 0 32,7),some (subcubeFast 2 32,4),some (subcubeFast 4 32,4),some (subcubeFast 4 0,5),some (subcubeFast 0 2,5),some (subcubeFast 4 16,4),some (subcubeFast 8 2,4),some (subcubeFast 2 0,5),some (subcubeFast 8 0,7),some (subcubeFast 16 0,5),some (subcubeFast 32 0,5),some (subcubeFast 0 4,5),some (subcubeFast 8 32,4),some (subcubeFast 32 16,4),some (subcubeFast 16 32,4),some (subcubeFast 8 4,4),some (subcubeFast 2 16,4),some (subcubeFast 8 16,4)]
def slices_60 : BT (Option (Nat × Nat)) := btOfList 5 slicesL_60
def ps_60 : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(9,[(0,0,3),(0,7,4)]),(10,[]),(11,[]),(12,[]),(1,[(1,0,2),(1,0,5),(1,2,5)]),(13,[]),(14,[]),(15,[]),(16,[]),(1,[(1,0,1),(1,11,5),(3,2,116)]),(1,[(1,0,1),(1,0,5),(1,1,5)]),(1,[(1,0,1),(1,11,2),(2,54,5)]),(1,[(1,0,2),(1,9,5),(3,1,59)]),(1,[(1,2,5),(3,0,25)]),(9,[(0,3,4),(2,0,5)]),(1,[(1,0,5),(3,2,14)]),(1,[(1,0,5),(1,2,5)]),(1,[(1,0,5),(1,1,5)]),(17,[]),(9,[(0,0,3),(3,7,1)]),(9,[(0,3,4),(2,1,5)]),(9,[(0,1,3),(0,3,4)]),(9,[(0,1,3),(3,34,4)]),(1,[(1,0,2),(2,9,5)]),(0,[(1,0,2),(2,9,5)]),(9,[(0,3,4),(2,9,5)]),(1,[(1,0,2),(1,9,5)]),(0,[(1,0,2),(1,2,5)]),(1,[(1,0,2),(1,2,5)]),(1,[(1,0,2),(1,0,5)]),(18,[]),(1,[(1,0,1),(1,0,5)]),(0,[(1,0,2),(3,34,9)]),(0,[(1,0,2),(1,34,2)]),(0,[(1,0,2),(3,1,9)]),(1,[(1,0,2),(3,1,9)]),(1,[(1,0,5),(3,1,14)]),(1,[(1,0,1),(2,11,5)]),(9,[(0,0,3),(0,3,4)]),(1,[(1,0,1),(1,11,2)]),(9,[(0,1,3),(0,34,4)]),(9,[(0,1,3),(2,0,34)]),(1,[(1,0,1),(2,11,2)]),(0,[(1,0,1),(2,11,2)]),(1,[(1,0,1),(1,0,2)]),(1,[(1,0,1),(1,11,5)]),(1,[(1,0,5)]),(9,[(0,12,4)]),(9,[(0,3,4)]),(9,[(0,8,3)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(9,[(0,1,9)]),(9,[(0,1,3)]),(9,[(0,0,3)]),(9,[(0,0,1)]),(0,[(1,0,1)]),(9,[(0,0,3),(3,7,4)]),(0,[(1,7,2)]),(1,[(1,2,5)]),(9,[(0,9,3)]),(0,[(1,0,1),(1,11,2)]),(1,[(1,0,1)]),(0,[(1,0,1),(1,0,2)])]
def P_60 : BT (Option BoundPool) := buildPoolsBT 7 W_60 R_60 slices_60 ps_60
lemma gp_60 : goodPairs G_60 pos_60 neg_60 := goodPairs_of (by decide +kernel)
lemma base_60_ok : ∀ x ∈ base_60, faithful pos_60 neg_60 x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 500000 in
lemma W_60_ok : btAll (fun x => faithful pos_60 neg_60 x ∧ x.1 < 2^128) W_60 := buildWiresBT_faithful base_60_ok
set_option maxRecDepth 500000 in
lemma autos_60_ok : btAll (fun sw => swapsValid sw = true ∧ permWord sw G_60 = G_60) autos_60 := btAll_ofList (autos_of (by decide +kernel))
lemma sl_60_0_ok : sliceDirectCheck 0 16 0 R_60 G_60 R_23 G_23 = true := by decide +kernel
lemma sl_60_0 : Slice R_60 G_60 (subcubeFast 0 16) 7 := slice_fast_direct sl_60_0_ok low_23
lemma sl_60_1_ok : sliceDirectCheck 0 32 0 R_60 G_60 R_53 G_53 = true := by decide +kernel
lemma sl_60_1 : Slice R_60 G_60 (subcubeFast 0 32) 7 := slice_fast_direct sl_60_1_ok low_53
lemma sl_60_2_ok : sliceDirectCheck 2 32 0 R_60 G_60 R_15 G_15 = true := by decide +kernel
lemma sl_60_2 : Slice R_60 G_60 (subcubeFast 2 32) 4 := slice_fast_direct sl_60_2_ok low_15
lemma sl_60_3_ok : sliceDirectCheck 4 32 0 R_60 G_60 R_13 G_13 = true := by decide +kernel
lemma sl_60_3 : Slice R_60 G_60 (subcubeFast 4 32) 4 := slice_fast_direct sl_60_3_ok low_13
lemma sl_60_4_ok : sliceDirectCheck 4 0 0 R_60 G_60 R_48 G_48 = true := by decide +kernel
lemma sl_60_4 : Slice R_60 G_60 (subcubeFast 4 0) 5 := slice_fast_direct sl_60_4_ok low_48
lemma sl_60_5_ok : sliceDirectCheck 0 2 0 R_60 G_60 R_24 G_24 = true := by decide +kernel
lemma sl_60_5 : Slice R_60 G_60 (subcubeFast 0 2) 5 := slice_fast_direct sl_60_5_ok low_24
lemma sl_60_6_ok : sliceDirectCheck 4 16 0 R_60 G_60 R_14 G_14 = true := by decide +kernel
lemma sl_60_6 : Slice R_60 G_60 (subcubeFast 4 16) 4 := slice_fast_direct sl_60_6_ok low_14
lemma sl_60_7_ok : sliceDirectCheck 8 2 0 R_60 G_60 R_18 G_18 = true := by decide +kernel
lemma sl_60_7 : Slice R_60 G_60 (subcubeFast 8 2) 4 := slice_fast_direct sl_60_7_ok low_18
lemma sl_60_8_ok : sliceDirectCheck 2 0 0 R_60 G_60 R_22 G_22 = true := by decide +kernel
lemma sl_60_8 : Slice R_60 G_60 (subcubeFast 2 0) 5 := slice_fast_direct sl_60_8_ok low_22
lemma sl_60_9_ok : sliceDirectCheck 8 0 0 R_60 G_60 R_42 G_42 = true := by decide +kernel
lemma sl_60_9 : Slice R_60 G_60 (subcubeFast 8 0) 7 := slice_fast_direct sl_60_9_ok low_42
lemma sl_60_10_ok : sliceDirectCheck 16 0 0 R_60 G_60 R_21 G_21 = true := by decide +kernel
lemma sl_60_10 : Slice R_60 G_60 (subcubeFast 16 0) 5 := slice_fast_direct sl_60_10_ok low_21
lemma sl_60_11_ok : sliceDirectCheck 32 0 0 R_60 G_60 R_41 G_41 = true := by decide +kernel
lemma sl_60_11 : Slice R_60 G_60 (subcubeFast 32 0) 5 := slice_fast_direct sl_60_11_ok low_41
lemma sl_60_12_ok : sliceDirectCheck 0 4 0 R_60 G_60 R_54 G_54 = true := by decide +kernel
lemma sl_60_12 : Slice R_60 G_60 (subcubeFast 0 4) 5 := slice_fast_direct sl_60_12_ok low_54
lemma sl_60_13_ok : sliceDirectCheck 8 32 0 R_60 G_60 R_9 G_9 = true := by decide +kernel
lemma sl_60_13 : Slice R_60 G_60 (subcubeFast 8 32) 4 := slice_fast_direct sl_60_13_ok low_9
lemma sl_60_14_ok : sliceDirectCheck 32 16 0 R_60 G_60 R_8 G_8 = true := by decide +kernel
lemma sl_60_14 : Slice R_60 G_60 (subcubeFast 32 16) 4 := slice_fast_direct sl_60_14_ok low_8
lemma sl_60_15_ok : sliceDirectCheck 16 32 0 R_60 G_60 R_8 G_8 = true := by decide +kernel
lemma sl_60_15 : Slice R_60 G_60 (subcubeFast 16 32) 4 := slice_fast_direct sl_60_15_ok low_8
lemma sl_60_16_ok : sliceDirectCheck 8 4 0 R_60 G_60 R_17 G_17 = true := by decide +kernel
lemma sl_60_16 : Slice R_60 G_60 (subcubeFast 8 4) 4 := slice_fast_direct sl_60_16_ok low_17
lemma sl_60_17_ok : sliceDirectCheck 2 16 0 R_60 G_60 R_0 G_0 = true := by decide +kernel
lemma sl_60_17 : Slice R_60 G_60 (subcubeFast 2 16) 4 := slice_fast_direct sl_60_17_ok low_0
lemma sl_60_18_ok : sliceDirectCheck 8 16 0 R_60 G_60 R_10 G_10 = true := by decide +kernel
lemma sl_60_18 : Slice R_60 G_60 (subcubeFast 8 16) 4 := slice_fast_direct sl_60_18_ok low_10
set_option maxRecDepth 500000 in
lemma slices_60_ok : btAll (fun o => ∀ p, o = some p → Slice R_60 G_60 p.1 p.2) slices_60 :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice R_60 G_60 p.1 p.2) (forall_cons (fun _ h => by cases h; exact sl_60_0) (forall_cons (fun _ h => by cases h; exact sl_60_1) (forall_cons (fun _ h => by cases h; exact sl_60_2) (forall_cons (fun _ h => by cases h; exact sl_60_3) (forall_cons (fun _ h => by cases h; exact sl_60_4) (forall_cons (fun _ h => by cases h; exact sl_60_5) (forall_cons (fun _ h => by cases h; exact sl_60_6) (forall_cons (fun _ h => by cases h; exact sl_60_7) (forall_cons (fun _ h => by cases h; exact sl_60_8) (forall_cons (fun _ h => by cases h; exact sl_60_9) (forall_cons (fun _ h => by cases h; exact sl_60_10) (forall_cons (fun _ h => by cases h; exact sl_60_11) (forall_cons (fun _ h => by cases h; exact sl_60_12) (forall_cons (fun _ h => by cases h; exact sl_60_13) (forall_cons (fun _ h => by cases h; exact sl_60_14) (forall_cons (fun _ h => by cases h; exact sl_60_15) (forall_cons (fun _ h => by cases h; exact sl_60_16) (forall_cons (fun _ h => by cases h; exact sl_60_17) (forall_cons (fun _ h => by cases h; exact sl_60_18) (fun _ h => (List.not_mem_nil h).elim))))))))))))))))))))
set_option maxRecDepth 500000 in
lemma P_60_ok : btAll (fun o => ∀ c, o = some c → ValidPool R_60 G_60 c) P_60 := buildPoolsBT_sound slices_60_ok
def bk_60_init : BT (List (List Nat)) := BT.empty
lemma bk_60_init_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 (0 - 1) xs.toFinset) bk_60_init := trivial
def nodes_60_0 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_0 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_init 0 nodes_60_0 = true := by decide +kernel
def bk_60_0 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_0
set_option maxRecDepth 500000 in
lemma bk_60_0_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 0 xs.toFinset) bk_60_0 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_init_ok chk_60_0
def nodes_60_1 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_1 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_0 1 nodes_60_1 = true := by decide +kernel
def bk_60_1 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_1
set_option maxRecDepth 500000 in
lemma bk_60_1_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 1 xs.toFinset) bk_60_1 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_0_ok chk_60_1
def nodes_60_2 : List NodeSpec := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_2 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_1 2 nodes_60_2 = true := by decide +kernel
def bk_60_2 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_2
set_option maxRecDepth 500000 in
lemma bk_60_2_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 2 xs.toFinset) bk_60_2 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_1_ok chk_60_2
def nodes_60_3 : List NodeSpec := [([48,2,170,4],[],[]),([94,146,3,4],[],[]),([174,157,2,4],[],[]),([94,184,2,3],[],[]),([175,157,2,4],[],[]),([94,185,3,4],[],[]),([186,2,3,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_3 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_2 3 nodes_60_3 = true := by decide +kernel
def bk_60_3 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_3
set_option maxRecDepth 500000 in
lemma bk_60_3_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 3 xs.toFinset) bk_60_3 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_2_ok chk_60_3
def nodes_60_4 : List NodeSpec := [([60,142,2,3,4],[],[0]),([166,1,2,3,4],[],[]),([120,0,1,2,5],[],[]),([121,153,0,3,4],[],[]),([0,1,2,131,5],[0,1],[]),([0,1,40,123,5],[2,3],[]),([0,71,2,124,3],[],[]),([48,11,2,112,4],[3],[]),([51,0,125,3,4],[],[]),([1,2,167,3,4],[],[]),([102,94,2,3,4],[],[]),([1,151,9,3,4],[],[]),([118,2,3,59,4],[],[0]),([94,168,2,3,4],[],[]),([10,151,2,3,4],[],[0]),([94,169,2,3,4],[],[]),([164,11,2,3,4],[],[]),([11,2,3,170,4],[4],[0,1]),([155,11,2,3,4],[],[]),([10,11,146,3,4],[],[0]),([171,11,2,3,4],[],[]),([96,94,2,3,4],[],[]),([94,48,2,5,4],[5,3],[0]),([172,0,2,3,4],[],[]),([94,157,48,2,4],[6],[]),([94,2,3,25,4],[],[]),([94,107,2,3,4],[4,7],[0]),([94,2,3,170,4],[],[]),([94,2,173,3,4],[],[]),([12,94,2,5,4],[3,7],[]),([23,94,2,3,4],[],[]),([174,94,2,3,4],[7,3],[0]),([118,9,3,25,4],[],[]),([94,158,50,3,4],[7],[]),([154,11,2,3,4],[],[]),([94,157,2,5,4],[3],[0]),([12,94,157,2,4],[7],[0]),([175,11,2,3,4],[],[]),([94,176,2,3,4],[],[]),([78,0,1,88,4],[],[]),([175,94,2,3,4],[3,6],[0,1]),([94,2,15,3,4],[],[]),([177,94,2,3,4],[],[]),([94,2,178,3,4],[],[]),([94,2,179,3,4],[],[]),([94,180,2,3,4],[],[]),([181,94,2,3,4],[7],[0]),([149,94,158,3,4],[7],[]),([139,94,157,2,4],[6],[]),([182,94,2,3,4],[],[]),([0,1,31,80,25],[],[]),([12,11,2,112,4],[3],[]),([94,2,183,3,4],[],[]),([11,2,3,165,4],[],[0]),([11,50,3,25,4],[],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_4 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_3 4 nodes_60_4 = true := by decide +kernel
def bk_60_4 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_4
set_option maxRecDepth 500000 in
lemma bk_60_4_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 4 xs.toFinset) bk_60_4 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_3_ok chk_60_4
def nodes_60_5 : List NodeSpec := [([58,57,1,2,3,4],[],[0]),([60,1,2,3,59,4],[],[0]),([117,0,2,3,25,4],[],[]),([0,118,2,3,25,4],[8],[0]),([63,0,1,3,25,4],[9,5],[]),([119,0,1,2,3,4],[],[]),([120,0,1,2,3,4],[],[0]),([121,0,1,68,3,4],[],[0]),([0,122,1,68,3,4],[10,8,11,12],[]),([0,1,40,123,3,4],[8,4],[0]),([113,69,0,2,3,4],[],[0]),([0,1,2,40,124,3],[13],[0]),([0,1,66,40,3,4],[13],[]),([0,1,72,40,3,4],[8],[]),([8,0,1,125,3,4],[11,5],[]),([74,0,55,2,3,4],[],[]),([57,1,9,3,25,4],[],[]),([69,26,0,2,3,4],[],[]),([60,1,9,3,25,4],[],[0]),([1,2,126,9,3,4],[8],[]),([127,0,1,2,3,4],[],[]),([1,9,3,14,25,4],[11,12,14],[]),([0,1,2,31,80,5],[15,5],[0]),([78,0,1,2,3,4],[],[]),([128,0,2,9,3,4],[],[]),([78,0,34,1,2,4],[13],[0]),([0,1,9,125,3,4],[4,11,16,17],[0]),([129,0,1,2,9,3],[],[]),([130,1,9,88,3,4],[18],[]),([86,0,1,2,40,5],[17],[]),([0,1,2,131,3,4],[0,1,11,13],[0]),([0,1,50,3,25,4],[11,12],[0]),([12,0,1,2,112,4],[3,0],[0]),([110,1,9,88,3,4],[4],[]),([132,0,1,2,40,3],[],[]),([1,133,2,9,3,4],[8],[]),([74,0,62,2,3,4],[],[]),([0,1,134,2,3,4],[],[]),([84,51,0,2,3,4],[],[]),([51,0,34,2,31,4],[5],[]),([51,0,9,88,3,4],[4],[]),([135,1,9,88,3,4],[],[]),([51,0,1,3,25,4],[],[]),([96,1,2,9,3,4],[9],[]),([39,51,1,2,3,4],[],[]),([51,0,34,2,5,4],[13],[]),([136,0,1,2,3,4],[],[]),([51,76,0,2,3,4],[],[]),([51,0,106,2,3,4],[5],[2,0]),([87,0,1,2,3,4],[],[]),([137,0,1,2,3,4],[],[]),([0,1,54,3,25,4],[11,12],[]),([138,0,1,2,3,4],[],[]),([0,1,61,3,25,4],[11,12],[]),([139,94,11,2,3,4],[6],[]),([0,32,34,2,31,4],[5],[]),([12,10,11,2,5,4],[3,7],[0]),([1,2,9,3,105,4],[],[]),([0,1,9,88,5,4],[3,18],[0]),([51,26,0,2,3,4],[],[]),([1,77,9,88,3,4],[4,11],[]),([13,35,2,15,3,4],[],[0]),([13,1,9,3,25,4],[],[]),([140,0,1,2,3,4],[],[]),([23,13,35,2,3,4],[],[0]),([39,1,2,54,3,4],[11,12],[0]),([96,8,1,2,3,4],[],[]),([0,1,2,3,141,4],[5],[]),([0,142,2,3,25,4],[5],[0]),([143,0,1,5,3,4],[19],[]),([1,144,11,2,3,4],[4,8],[]),([74,11,2,3,14,4],[4,11,12],[]),([11,2,3,14,64,4],[11,20,3],[]),([74,90,0,2,3,4],[],[]),([0,1,48,93,2,5],[5,13,3],[]),([145,0,1,2,3,4],[],[]),([0,1,11,146,3,4],[],[0]),([0,1,68,147,3,4],[8,11,16,17],[2]),([0,32,9,88,3,4],[6],[]),([0,1,31,9,88,4],[],[]),([96,0,1,2,3,4],[],[]),([87,0,1,2,5,4],[1],[]),([49,12,0,1,5,4],[7,18],[]),([10,11,2,15,3,4],[],[0]),([49,0,1,15,3,4],[],[]),([96,10,11,2,3,4],[4],[0]),([49,23,0,1,3,4],[5,13],[]),([39,49,1,2,3,4],[],[]),([74,8,11,2,3,4],[4],[]),([1,11,9,3,25,4],[],[0]),([148,0,1,2,3,4],[0,1,21],[]),([149,94,10,2,3,4],[7],[]),([0,1,150,2,3,4],[4],[]),([0,1,151,2,3,4],[5,13,11,9],[0,2]),([152,0,2,5,3,4],[22],[]),([78,1,11,2,3,4],[4],[]),([74,11,2,9,3,4],[4],[]),([78,13,1,2,3,4],[],[]),([153,0,1,68,3,4],[],[0]),([10,11,2,3,25,4],[4,5],[0]),([154,0,1,2,3,4],[],[0]),([155,0,1,2,3,4],[],[0]),([39,1,9,3,25,4],[11,12],[]),([0,1,31,9,25,4],[17],[0]),([0,34,2,156,3,4],[13],[]),([11,2,3,112,4],[6,3],[0,1]),([23,10,11,2,3,4],[4],[0]),([10,48,11,2,5,4],[5,3],[0]),([0,71,2,115,3,4],[],[0]),([102,10,11,2,3,4],[],[0]),([152,0,2,3,25,4],[],[]),([94,11,2,5,3,4],[5,6,3],[0,1]),([94,48,2,3,4],[6,7,3],[0]),([1,11,2,61,3,4],[4],[]),([94,157,2,3,4],[6,7,3],[0]),([1,99,2,31,3,4],[],[]),([11,2,50,5,3,4],[7,6,3],[0]),([94,10,2,158,3,4],[7],[0]),([11,2,5,3,112,4],[3,6],[]),([39,57,1,2,3,4],[],[]),([0,24,1,2,40,5],[3],[0]),([12,94,2,3,4],[6,7,3],[0]),([10,107,11,2,3,4],[4,7],[0]),([11,2,97,50,3,4],[4,7,6],[]),([139,94,2,3,4],[6,7,3],[0]),([0,1,67,2,5],[0,17],[0]),([73,0,1,40,3,4],[9,13],[]),([94,157,11,2,3,4],[6],[0]),([0,1,2,3,159,4],[5],[]),([94,2,5,3,4],[6,3,7],[0,1]),([160,2,3,4],[7,6,3],[]),([0,1,2,161,3,4],[0,1],[]),([0,1,2,162,3,4],[11],[]),([163,0,1,2,3,4],[11],[]),([12,0,1,2,105,4],[],[]),([164,0,1,2,3,4],[],[0]),([149,94,2,3,4],[7,6,3],[0,1]),([0,1,2,3,165,4],[13,5,1,0],[0]),([13,35,2,3,25,4],[],[0]),([12,13,35,2,5,4],[3,7],[0]),([104,11,2,50,3,4],[6],[]),([94,2,50,3,4],[7,4,6,3],[0]),([39,74,11,2,3,4],[4],[]),([94,2,158,3,4],[7,6,3],[0,1]),([0,1,37,3,25,4],[13],[]),([94,2,3,4],[7,6,3],[])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_5 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_4 5 nodes_60_5 = true := by decide +kernel
def bk_60_5 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_5
set_option maxRecDepth 500000 in
lemma bk_60_5_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 5 xs.toFinset) bk_60_5 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_4_ok chk_60_5
def nd_60_6_0 : List NodeSpec := [([57,0,1,2,5,3,4],[11,15,12,5,23],[0]),([58,0,1,2,3,25,4],[5,8],[0]),([0,1,2,3,25,59,4],[5,11,16,8,17],[0]),([60,0,1,2,3,25,4],[11,15,5,12,8],[0]),([0,1,2,61,5,3,4],[24,5,11,0,12,1,2],[0]),([0,1,62,2,5,3,4],[13,11,0,12,1,2],[0]),([0,1,2,61,3,4],[8,4,13,11,0,12,1],[0]),([63,0,1,2,5,3,4],[11,2,12,7,25],[0]),([0,1,2,3,14,25,4],[11,2,5,12,15,7,26],[0]),([0,1,2,3,14,64,4],[11,2,5,12,3,13,27],[0]),([6,0,1,65,2,3,4],[11,13,28,16],[]),([7,0,1,2,66,3,4],[15,11,3,18,12],[0]),([7,0,24,1,2,5],[17,2,16,3],[0,3]),([0,1,67,2,3,4],[0,5,2,17,16,9],[0]),([0,1,2,68,3,4],[8,10,4,13,11,12],[2]),([6,16,1,2,4],[11,8,7,17],[]),([69,7,0,1,2,3,4],[11,7,13],[0]),([0,1,2,70,40,3,4],[11,17,12],[]),([18,0,1,2,40,3,4],[7,13,3,17,12],[0]),([0,71,1,2,40,3,4],[7,8,13,11,17,4],[0,2]),([7,0,1,2,72,3,4],[29,13,8,5,11,0],[0]),([0,1,2,72,3,4],[8,5,4,11,0,12,1,3],[]),([73,7,0,1,2,3,4],[11,18,4],[0]),([0,1,27,2,40,3,4],[6,13,7],[2,0]),([74,8,0,1,2,3,4],[4,7,8,30],[0]),([8,0,1,75,2,3,4],[8,17,12,18],[]),([8,0,34,1,2,5,4],[11,2,16,17,31,18],[]),([8,76,0,1,2,3,4],[8,17,12,32],[]),([8,34,1,77,2,3,4],[11,8],[]),([0,1,55,2,5,3,4],[7,8,13,11,0,12,1,2],[0]),([78,0,1,2,5,3,4],[5,1,0,33],[]),([0,79,2,3,4],[13,8,11,12],[]),([78,0,1,2,9,3,4],[8,9,11],[]),([0,1,68,3,4],[8,11,12],[0]),([78,0,1,2,3,4],[11,9,4,13,8,0,1,34,33,35],[0,1]),([0,1,2,5,3,59,4],[3,0,36],[0]),([74,0,1,2,3,14,4],[5,2,11,12,4],[0]),([0,1,9,3,25,4],[15,8,11,37,12,38],[0,1]),([7,0,1,65,2,3,4],[13,3,11,12],[0]),([74,0,1,2,9,3,4],[5,8,4,11,16,17],[0,2]),([39,1,2,9,3,4],[18,8,11,12],[0]),([0,1,2,31,9,5,4],[5,0,15,17],[0]),([1,2,9,5,3,14,4],[7,11,12,8,39],[0]),([0,1,2,31,80,3,4],[11,15,0,12,40],[0]),([81,0,1,2,9,3,4],[0,1,5,17,12],[]),([39,74,0,1,2,3,4],[4,13,8],[0,2]),([0,1,2,82,9,3,4],[9,8,18],[0]),([83,0,2,3,4],[4,8,11,12],[]),([84,0,1,2,9,3,4],[5,8,0,40,4],[0]),([1,11,2,5,3,14,4],[3,11,12,8,41],[0]),([0,85,1,2,9,3,4],[11],[]),([86,0,1,2,40,3,4],[17,12],[0]),([0,34,1,2,9,5,4],[2,11,3,18,16],[0]),([87,0,1,2,3,4],[11,9,0,5,8,12,1,42],[0]),([76,0,1,2,9,3,4],[12,5,17,4,16],[0]),([0,34,1,9,88,3,4],[11,9,18,4],[0]),([39,0,1,2,3,25,4],[15,5,8],[0]),([0,1,9,88,3,4],[18,8,4,11,43,17],[0]),([0,1,89,2,9,3,4],[5,8,28,9,11,44],[0]),([51,0,1,2,5,3,4],[11,13,0,1,12,5,7,45],[0,1]),([0,32,1,2,31,3,4],[5,11,18,0,40,4],[0]),([90,0,1,2,5,3,4],[11,2,12,13,46],[0]),([0,1,9,5,3,25,4],[11,12,9,38],[0]),([38,0,32,2,9,3,4],[5,13],[]),([10,0,1,2,3,25,4],[15,4,8,5,13],[0]),([0,34,1,2,31,9,4],[5,0],[0]),([39,1,2,9,5,3,4],[5,24,11,12,2],[0]),([0,32,34,2,9,3,4],[5,13,6],[0]),([0,1,2,91,3,4],[7,4,6,12,1],[]),([13,35,2,5,3,4],[2,3,7,6],[0,1]),([13,1,2,5,3,14,4],[11,12,8,2],[]),([12,10,11,2,3,4],[4,6,7,3],[0]),([0,92,1,2,9,3,4],[9,8,15],[0]),([0,1,48,93,2,3,4],[11,3,0,12,6],[0]),([13,1,2,3,14,4],[5,7,11,2,4],[]),([7,1,2,14,4],[11,7,17],[]),([10,48,11,2,3,4],[4,6,5,7,3],[0]),([12,13,0,1,2,5,4],[40,11,3,17,16,7],[0]),([94,10,2,3,4],[5,7,6,3],[0]),([0,1,2,95,4],[5,13,11,17],[]),([96,0,1,2,5,3,4],[5,1,0,47],[]),([23,13,0,1,2,3,4],[11,13,5,8,16,17],[0]),([0,1,2,97,50,3,4],[4,7,6,11],[0]),([87,0,1,2,9,3,4],[8,9,11],[]),([0,1,2,40,5,4],[2,7,11,48,3],[2,0]),([0,1,98,2,3,4],[4,18,12,1,3],[]),([13,29,2,3,4],[8,4,7,3],[0]),([51,0,34,2,3,4],[13,0,5,18,44],[0]),([13,0,1,2,15,3,4],[13,17,12,16],[0]),([10,11,2,3,4],[4,5,7,3],[0]),([13,1,2,31,9,3,4],[5],[0]),([1,99,2,9,3,4],[9,5,18,8],[0,1]),([0,1,11,2,15,3,4],[15,12,5,17],[0]),([13,35,94,2,3,4],[13,7,6,3],[]),([87,0,34,1,2,3,4],[5,0,13],[]),([0,1,2,54,5,3,4],[5,13,7,11,0,12,1,49],[0,2]),([13,94,2,3,4],[5,13,18,6,28,3,2],[]),([0,1,2,50,3,4],[7,4,6,3],[]),([69,0,1,2,40,3,4],[7,11,4,13],[2,0]),([0,1,75,2,9,3,4],[3,13,12,5,17],[]),([12,0,1,11,2,5,4],[11,40,3,7,18,16,17],[0]),([0,1,48,11,2,5,4],[5,13,0,3,17],[0]),([0,34,1,2,100,3,4],[0,13,16,17],[0]),([18,0,1,2,21,3,4],[13,3,17],[]),([0,1,2,101,3,4],[0,5,7,13,18,11,17],[]),([96,0,1,2,3,4],[11,5,13,9,0],[0,2]),([102,0,1,11,2,3,4],[0,1,5,17,12],[0]),([0,34,1,103,2,3,4],[8],[]),([104,0,1,2,50,3,4],[6,11],[0]),([0,1,2,3,105,4],[2,11,5,28,9],[0,1]),([13,1,2,9,5,3,4],[8,7,2],[0]),([0,1,11,2,3,25,4],[5,8,13,4,15],[0,2]),([34,1,77,2,9,3,4],[8,7,11,4],[0]),([8,0,106,1,2,3,4],[11,7,8,50],[0]),([0,1,2,5,3,105,4],[13,0,1,2],[]),([94,0,2,3,4],[13,5,4,7,28,2],[]),([0,106,1,2,9,3,4],[5,8,9,11,4,16,17],[0]),([0,1,107,11,2,3,4],[5,8,4,7],[0]),([0,24,1,2,40,3,4],[7,4,13,12,1],[0]),([12,13,35,2,3,4],[13,18,5,7,6,3],[0]),([8,1,11,2,5,3,4],[3,7,8,18,2],[0]),([94,11,2,3,4],[4,7,6,3],[0,1]),([108,0,1,2,3],[8,4,12,11],[]),([10,11,2,5,3,4],[3,5,6,7],[0,1]),([32,11,2,3,4],[4,5,7,3],[]),([26,0,1,2,40,3,4],[7,13,4],[0,2]),([13,0,1,2,3,25,4],[15,16,11,13,5,8,4],[0]),([0,1,2,109,3,4],[8,4,11,17],[]),([110,34,1,2,9,3,4],[5,51,11,4],[0]),([57,0,1,2,3,25,4],[15,11,8,5],[0]),([0,1,2,5,3,111,4],[8,1,0,2],[]),([39,1,11,2,3,4],[4,8,11,12],[0,2]),([49,0,1,2,5,3,4],[11,7,0,12,1,13,52],[0,2,1]),([0,1,109,3,4],[4,8,11,17],[]),([0,1,2,5,3,112,4],[3,6],[0]),([113,0,1,2,40,3,4],[13,4],[0]),([110,1,2,9,3,4],[5,8,9,4,11,17,2],[0]),([12,10,0,1,2,5,4],[11,3,16,17,7],[0]),([0,1,11,2,5,3,4],[3,5,8,13,11,0,12],[0]),([0,1,2,3,112,4],[2,3,6,9],[0,1]),([49,12,0,1,3,4],[0,5,7,13,18,53],[0]),([96,0,1,11,2,3,4],[8,5,4,11],[0]),([10,0,1,2,15,3,4],[4,17,12],[0]),([94,0,1,2,3,4],[4,5,9,7,11,0,12,1,13,8],[]),([114,0,1,2,9,3,4],[11,0,18,6],[]),([51,0,1,2,31,3,4],[11,40,13],[0]),([0,1,2,50,5,3,4],[7,6,3,11,12],[0]),([0,1,2,40,115,3,4],[8,7,13,4,40,17],[0]),([94,10,11,2,3,4],[7,6,3],[]),([0,1,2,37,5,3,4],[7,8,11,18,0,1,12,2],[0]),([39,1,11,2,5,3,4],[3,5,11,12,2],[2]),([1,11,2,9,5,3,4],[3,18,15,5,54],[0]),([0,1,99,2,3,4],[5,8,11,0,12,1],[]),([94,2,3,4],[7,6,3],[0,1]),([30,7,0,1,2,5],[15,17,2,16,6,3,48,7],[]),([0,1,2,5,3,116,4],[15,0,55],[0]),([23,10,0,1,2,3,4],[11,4],[0]),([23,0,1,11,2,3,4],[5,8,13,4,11,15],[0]),([44,11,2,3,4],[4,7,3],[0]),([10,11,2,50,3,4],[4,7,6,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_6_0 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_5 6 nd_60_6_0 = true := by decide +kernel
def nd_60_6_1 : List NodeSpec := [([11,2,50,3,4],[7,4,6,3],[0,1]),([51,7,0,1,2,3,4],[11,40,13],[0]),([13,35,2,3,4],[13,5,7,3],[0]),([8,1,2,5,3,14,4],[11,12,8,2],[]),([51,0,34,2,9,3,4],[4,5,44],[0]),([26,0,1,2,9,3,4],[5,8,4,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_6_1 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_5 6 nd_60_6_1 = true := by decide +kernel
def nodes_60_6 : List NodeSpec := nd_60_6_0 ++ nd_60_6_1
set_option maxRecDepth 500000 in
lemma chk_60_6 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_5 6 nodes_60_6 = true := by
  unfold nodes_60_6 checkNodesBT; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨chk_60_6_0, chk_60_6_1⟩
def bk_60_6 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_6
set_option maxRecDepth 500000 in
lemma bk_60_6_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 6 xs.toFinset) bk_60_6 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_5_ok chk_60_6
def nodes_60_7 : List NodeSpec := [([0,1,2,5,3,14,4],[11,2,12,17,16,3,7,15,56],[0]),([0,1,2,15,3,4],[15,40,5,8,12,13,4],[0,2]),([16,0,1,2,3,4],[11,4,8,13,0,9,1,12,40,2],[0]),([0,17,1,2,3,4],[11,5,7,4,13,0,12,1,40,17],[3]),([18,6,0,1,2,3,4],[11,13,3,17,8,5,7,16,15],[3,0]),([0,19,1,2,3,4],[1,12,0,2,5,13,4,17,7,16],[2]),([20,0,1,2,3,4],[11,5,13,4,7,12],[]),([0,1,2,21,3,4],[7,13,4,11,40,17,12],[3,0]),([22,0,1,2,3,4],[4,0,13,9,11,1,12,5,7,6,3],[0]),([18,7,0,1,2,3,4],[11,13,3,17,8,5,7,16,15],[0]),([23,0,1,2,3,4],[11,5,8,13,4,57,12],[0,2]),([7,0,24,1,2,3,4],[17,2,16,13,4,15,7],[0,3]),([0,1,2,3,25,4],[15,58,11,16,8,5,4,13],[0,2]),([26,7,0,1,2,3,4],[13,6,11,5,0,7,17,29,8],[0,2]),([7,0,1,27,2,3,4],[11,8,6,18,17,7],[0,2]),([8,0,1,2,5,3,4],[15,3,2,58,7,11,0,12,1,18,28],[0,1]),([28,0,1,2,3,4],[11,8,13,4,59,1,12,17],[]),([0,29,1,2,3,4],[9,4,5,8,7,0,11,1,12,3],[0]),([0,1,2,9,5,3,4],[2,15,5,28,3,18,60,61,58,11,12],[0,1]),([30,6,0,1,2,3,4],[11,12,15,17,8,5,16,6,18,3,7],[0]),([7,0,1,2,5,4],[0,11,3,1,2,48],[0,2]),([0,1,2,31,9,3,4],[5,7,18,60,15,17],[0]),([0,32,1,2,9,3,4],[5,18,7,40,15,6,3],[0,1]),([0,32,1,2,3,4],[4,9,13,5,7,6,3,62],[0]),([33,0,1,2,3,4],[11,8,13,4,9,12,10],[0,2]),([8,0,1,9,3,4],[9,8,5,28,2],[]),([8,0,34,1,2,3,4],[18,11,8,7,28,4,63,17,16,15],[0]),([13,35,2,3,4],[13,18,6,28,3,2,7],[0,2,1]),([36,0,1,2,3,4],[13,8,18,0,11,1,12,2],[]),([0,1,2,37,3,4],[8,7,13,18,0,11,1,12,2,28],[0]),([38,0,1,2,9,3,4],[8,5,18,6,60,15,28,16,17],[0]),([7,0,1,2,9,3,4],[8,18,7,40,15,2,6,11],[0]),([13,0,11,2,3,4],[13,5,9,7,2],[0]),([13,35,0,1,2,3,4],[13,5,7,6,3],[0]),([39,0,1,2,3,4],[11,4,8,13,9,0,1,12,24,16,17],[0,2]),([7,0,1,2,40,3,4],[11,8,7,17,64,6],[0,2]),([41,0,1,2,3,4],[11,5,13,4,7,1,12,17],[]),([0,1,11,2,3,4],[5,4,7,13,11,0,12,1,3,6],[0]),([6,7,0,1,2,4],[9,0,11,17,7],[]),([0,1,42,2,3,4],[8,13,6,0,11,28,17],[]),([10,0,1,2,3,4],[4,13,9,0,11,1,12,5,8,7,6,3],[0]),([43,0,1,2,3,4],[11,8,13,18,1,12],[]),([44,0,1,2,3,4],[4,8,65,0,11,1,12,3],[0]),([12,0,1,11,2,3,4],[8,5,4,13,11,7,40,6,3,18,16,17,66],[0]),([0,1,45,2,3,4],[13,5,4,7,11,6,28,18,12,1],[]),([46,0,1,2,3,4],[0,8,1,12,13,4,17,2,67],[2]),([47,0,1,2,3,4],[11,5,13,7,1,12],[]),([13,10,1,2,3,4],[9,13,4,18,3],[0]),([0,1,48,2,3,4],[6,5,13,0,11,7,17],[0]),([30,7,0,1,2,3,4],[11,12,15,17,8,5,16,6,18,3,64],[0]),([8,13,1,2,3,4],[8,9,4,18,2],[0]),([49,0,1,2,3,4],[9,7,13,11,0,12,1,18,52,53],[0,1]),([13,1,2,9,3,4],[5,9,8,18,28,2],[0,1]),([10,0,1,2,50,3,4],[18,7,4,6,3,8],[0]),([8,1,11,2,3,4],[8,4,7,18,2,28],[0]),([10,0,1,2,5,3,4],[3,2,15,11,0,12,1,7,6],[0,1]),([12,6,0,1,2,4],[11,9,8,0,18,17,7],[0]),([0,1,2,40,3,4],[8,7,64,4,13,11,40,17,12,68],[2,0]),([10,0,1,2,9,3,4],[18,5,7,8,40,28,15,2,4],[]),([51,0,1,2,3,4],[13,9,4,18,0,11,1,12,5,44,45],[0,1]),([10,0,1,11,2,3,4],[4,5,7,6,3,13],[0]),([12,10,0,1,2,3,4],[11,4,40,6,8,5,7,3,18,65,17,16],[0]),([7,0,1,11,2,3,4],[8,13,4,6,7,3,2,11],[]),([0,1,2,5,3,25,4],[58,11,16,2,17,3,69],[0,2]),([12,0,1,2,5,4],[11,2,3,0,9,1,15,58,7,17,18],[0,2,1,3]),([13,0,1,2,5,3,4],[3,2,15,11,0,1,12,13,6,7,28],[0,1]),([51,0,1,2,9,3,4],[18,9,5,4,40,15,44,45],[0,1]),([10,11,2,3,4],[4,7,6,3],[0,1]),([0,1,2,52,3,4],[8,7,13,4,11,17],[]),([0,1,2,31,3,4],[28,5,7,70,11,13,4,60,17],[]),([53,0,1,2,3,4],[11,0,8,4,6,28,17],[]),([26,0,1,2,3,4],[0,4,5,9,11,1,12,8,29,6,17,3],[0,2]),([0,1,2,54,3,4],[5,13,7,11,0,12,1,49,71],[0,1]),([0,1,11,2,5,3,4],[2,3,5,28,13,6,15,11,0,66,12,1,72,7],[0,2,1]),([39,0,1,2,5,3,4],[11,3,2,15,5,0,1,12,16,24],[0,2]),([0,1,27,2,3,4],[8,13,5,18,6,11,17,2,12],[]),([0,1,55,2,3,4],[8,13,5,7,11,0,12,1,2,28],[0]),([56,0,1,2,3,4],[11,8,4,9,1,12,17],[0]),([13,0,34,1,2,3,4],[4,13,18,0,11,17,3,5,8],[0]),([8,38,0,1,2,3,4],[11,8,7,18,28,17,16,15],[0]),([0,34,1,2,9,3,4],[8,5,18,28,63,11,15,4,0,60,16,17],[0]),([0,1,2,50,3,4],[4,7,18,8,6,65,3,11,12],[0,1]),([0,1,2,3,14,4],[5,7,11,12,16,4,13,17,1,0],[0,1]),([12,13,0,1,2,3,4],[11,13,40,18,8,5,6,3,17,16,7,28],[0]),([13,35,0,2,3,4],[8,5,7,2],[0]),([1,11,2,9,3,4],[18,5,9,54,73],[0]),([10,0,11,2,3,4],[13,8,5,7,2],[0]),([13,0,1,2,3,4],[4,5,9,13,18,0,11,1,12,8,2],[0]),([13,0,1,2,9,3,4],[8,5,7,40,28,15,2,4,13],[0]),([0,1,48,11,2,3,4],[5,13,7,0,6,3,17,66],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_7 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_6 7 nodes_60_7 = true := by decide +kernel
def bk_60_7 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_7
set_option maxRecDepth 500000 in
lemma bk_60_7_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 7 xs.toFinset) bk_60_7 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_6_ok chk_60_7
def nodes_60_8 : List NodeSpec := [([0,1,2,5,3,4],[58,11,0,1],[0,2,1,3]),([6,0,1,2,3,4],[0,11,28,9,1,5,7,17],[2,0,3]),([7,0,1,2,3,4],[0,11,9,64,1,17,8,2],[0,2]),([8,0,1,2,3,4],[9,8,7,0,1,28,2],[0,1]),([0,1,2,9,3,4],[5,9,60,61],[0,1,2]),([10,0,1,2,3,4],[8,4,9,65,0,6,1,3,28,2],[0,2,1]),([0,1,11,2,3,4],[13,5,7,66,72,18,9],[0,2,1,3]),([12,0,1,2,3,4],[11,40,0,9,1,17],[0,2,1,3]),([13,0,1,2,3,4],[8,13,9,18,0,28,1,2],[0,1,2])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_8 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_7 8 nodes_60_8 = true := by decide +kernel
def bk_60_8 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_8
set_option maxRecDepth 500000 in
lemma bk_60_8_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 8 xs.toFinset) bk_60_8 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_7_ok chk_60_8
def nodes_60_9 : List NodeSpec := [([0,1,2,3,4],[9,0,1],[0,2,1,3])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma chk_60_9 : checkNodesBT W_60 G_60 fmask_60 P_60 autos_60 bk_60_8 9 nodes_60_9 = true := by decide +kernel
def bk_60_9 : BT (List (List Nat)) := buildBucketsBT W_60 nodes_60_9
set_option maxRecDepth 500000 in
lemma bk_60_9_ok : btAll (fun bk => ∀ xs ∈ bk, Impossible G_60 9 xs.toFinset) bk_60_9 :=
  buildBucketsBT_sound (by decide) gp_60 W_60_ok P_60_ok autos_60_ok bk_60_8_ok chk_60_9
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_60_ok : forestRootCheck R_60 G_60 [(VAR 1,10,8),(VAR 2,12,8),(VAR 3,10,2),(VAR 4,22,6),(VAR 5,38,6)] = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma root_60_in : bucketContainsBT bk_60_9 R_60 = true := by decide +kernel
set_option maxRecDepth 500000 in
lemma low_60 : Lower R_60 G_60 10 := lower_of_forestBT root_60_ok bk_60_9_ok root_60_in

end Cofactor12116
def h41R : List Nat := varsOf 31
def h41G : Nat := 0xfee8e8a8fee8e8a8fee8e8a8fee8e8a8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h41Bound : Lower h41R h41G 10 := carry_of (swaps := [(0,1),(1,2),(2,3),(3,4),(4,5),(1,2),(0,1)]) (roots2 := Cofactor12116.R_60) (T2 := Cofactor12116.G_60) (by decide +kernel) Cofactor12116.low_60
def h43R : List Nat := varsOf 43
def h43G : Nat := 0xffeeffeeeeaaeeaaffeeffeeeeaaeeaa
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h43Bound : Lower h43R h43G 5 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,0,1)]) (by decide +kernel) h31Bound
def h46R : List Nat := varsOf 54
def h46G : Nat := 0xfffffcfcfcfcccccfffffcfcfcfccccc
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h46Bound : Lower h46R h46G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) h26Bound
def h49R : List Nat := varsOf 27
def h49G : Nat := 0xeeaacc88eeaacc88eeaacc88eeaacc88
def h49Pos : List Nat := [10,3,3,25,26,10,25,17]
def h49Neg : List Nat := [8,1,2,24,24,2,9,1]
def h49Mask : Nat := fullMask 8
def h49Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,206,194),(0xcccccccccccccccccccccccccccccccc,55,36),(0xff00ff00ff00ff00ff00ff00ff00ff00,121,89),(0xffff0000ffff0000ffff0000ffff0000,216,24)]
def h49Steps : List (Nat × Nat × Nat) := []
def h49W : BT Decor := buildWiresBT 2 h49Base h49Steps
def h49AutoList : List (List (Nat × Nat)) := [[]]
def h49Autos : BT (List (Nat × Nat)) := btOfList 1 h49AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49Pairs : goodPairs h49G h49Pos h49Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49BaseOk : ∀ x ∈ h49Base, faithful h49Pos h49Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49WOk : btAll (fun x => faithful h49Pos h49Neg x ∧ x.1 < 2^128) h49W := buildWiresBT_faithful h49BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h49G = h49G) h49Autos := btAll_ofList (autos_of (by decide +kernel))
def h49SliceList : List (Option (Nat × Nat)) := []
def h49Slices : BT (Option (Nat × Nat)) := btOfList 1 h49SliceList
def h49Specs : List PoolSpec := []
def h49Pools : BT (Option BoundPool) := buildPoolsBT 1 h49W h49R h49Slices h49Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h49R h49G p.1 p.2) h49Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h49R h49G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h49R h49G c) h49Pools := buildPoolsBT_sound h49SlicesOk
def h49Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h49G (3 - 1) xs.toFinset) h49Empty := trivial
def h49Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49Test3_0 : checkNodesBT h49W h49G h49Mask h49Pools h49Autos h49Empty 3 h49Block3_0 = true := by decide +kernel
def h49Nodes3 : List NodeSpec := h49Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49Check3 : checkNodesBT h49W h49G h49Mask h49Pools h49Autos h49Empty 3 h49Nodes3 = true := h49Test3_0
def h49Bucket3 : BT (List (List Nat)) := buildBucketsBT h49W h49Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h49G 3 xs.toFinset) h49Bucket3 := buildBucketsBT_sound (by decide) h49Pairs h49WOk h49PoolsOk h49AutosOk h49EmptyOk h49Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h49Bound : Lower h49R h49G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,2,10),(VAR 4,1,17)]) (by decide +kernel) h49Bucket3Ok (by decide +kernel)
def h50R : List Nat := varsOf 43
def h50G : Nat := 0xeeaaeeaacc88cc88eeaaeeaacc88cc88
def h50Pos : List Nat := [10,3,3,41,42,10,41,33]
def h50Neg : List Nat := [8,1,2,40,40,2,9,1]
def h50Mask : Nat := fullMask 8
def h50Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,206,194),(0xcccccccccccccccccccccccccccccccc,55,36),(0xff00ff00ff00ff00ff00ff00ff00ff00,121,89),(0xffffffff00000000ffffffff00000000,216,24)]
def h50Steps : List (Nat × Nat × Nat) := []
def h50W : BT Decor := buildWiresBT 2 h50Base h50Steps
def h50AutoList : List (List (Nat × Nat)) := [[]]
def h50Autos : BT (List (Nat × Nat)) := btOfList 1 h50AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50Pairs : goodPairs h50G h50Pos h50Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50BaseOk : ∀ x ∈ h50Base, faithful h50Pos h50Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50WOk : btAll (fun x => faithful h50Pos h50Neg x ∧ x.1 < 2^128) h50W := buildWiresBT_faithful h50BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h50G = h50G) h50Autos := btAll_ofList (autos_of (by decide +kernel))
def h50SliceList : List (Option (Nat × Nat)) := []
def h50Slices : BT (Option (Nat × Nat)) := btOfList 1 h50SliceList
def h50Specs : List PoolSpec := []
def h50Pools : BT (Option BoundPool) := buildPoolsBT 1 h50W h50R h50Slices h50Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h50R h50G p.1 p.2) h50Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h50R h50G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h50R h50G c) h50Pools := buildPoolsBT_sound h50SlicesOk
def h50Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h50G (3 - 1) xs.toFinset) h50Empty := trivial
def h50Block3_0 : List NodeSpec := [([0,1,2,3],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50Test3_0 : checkNodesBT h50W h50G h50Mask h50Pools h50Autos h50Empty 3 h50Block3_0 = true := by decide +kernel
def h50Nodes3 : List NodeSpec := h50Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50Check3 : checkNodesBT h50W h50G h50Mask h50Pools h50Autos h50Empty 3 h50Nodes3 = true := h50Test3_0
def h50Bucket3 : BT (List (List Nat)) := buildBucketsBT h50W h50Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h50G 3 xs.toFinset) h50Bucket3 := buildBucketsBT_sound (by decide) h50Pairs h50WOk h50PoolsOk h50AutosOk h50EmptyOk h50Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h50Bound : Lower h50R h50G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,2,10),(VAR 5,1,33)]) (by decide +kernel) h50Bucket3Ok (by decide +kernel)
def h51R : List Nat := varsOf 51
def h51G : Nat := 0xffffeeeeeeeeccccffffeeeeeeeecccc
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h51Bound : Lower h51R h51G 5 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,0,2)]) (by decide +kernel) h22Bound
def h48R : List Nat := varsOf 59
def h48G : Nat := 0xffeeeeaaeeaacc88ffeeeeaaeeaacc88
def h48Pos : List Nat := [10,17,10,10,25,33,50,17,50,33,3,50,56,3,25,41,11,19,35,41,17,56,56,25,41,33,19,17,35,49,10,42,26,26,10,42,3,26,42,50,50,10,10,17,11,3,10,3,11,41,33,3,25,17,49,50,50,56]
def h48Neg : List Nat := [8,16,9,2,24,32,34,1,18,1,2,48,48,1,9,9,9,18,34,40,18,24,40,8,8,48,1,48,1,48,24,40,18,24,40,34,0,8,8,32,16,18,34,24,2,9,0,34,1,1,9,18,1,9,1,0,2,8]
def h48Mask : Nat := fullMask 58
def h48Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x7fb8103f9fe6b2,0x7720001401e284),(0xcccccccccccccccccccccccccccccccc,0x189f7ffd4072d4d,0x108960900160548),(0xff00ff00ff00ff00ff00ff00ff00ff00,0x213566fc1e9d01d,0x2242866c1e9c015),(0xffff0000ffff0000ffff0000ffff0000,0x3f009a32cf259d2,0x80b036a321912),(0xffffffff00000000ffffffff00000000,0x3c601c8b36c9b60,0x848caa4c1860)]
def h48Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(1,0,2),(2,0,2),(3,0,2),(0,0,3),(1,0,3),(2,0,3),(3,0,3),(0,0,4),(1,0,4),(2,0,4),(3,0,4),(0,1,2),(1,1,2),(2,1,2),(3,1,2),(0,1,3),(1,1,3),(2,1,3),(3,1,3),(0,1,4),(1,1,4),(2,1,4),(3,1,4),(1,2,3),(3,2,3),(1,2,4),(3,2,4),(1,2,5),(0,3,4),(1,3,4),(2,3,4),(3,3,4),(1,3,5),(2,3,5),(1,4,5),(2,4,5),(1,1,37),(0,3,6),(2,3,6),(0,3,9),(0,3,45),(0,4,6),(2,4,6),(0,4,9),(0,4,45),(0,6,9),(1,6,45),(0,9,45),(2,1,37),(3,1,37),(3,1,55),(0,9,55),(2,6,37),(0,9,37),(2,9,37),(1,1,46),(1,1,50),(2,6,11),(1,0,27),(3,1,67),(0,3,67),(1,4,27),(2,4,27),(2,6,27),(1,0,31),(3,1,73),(0,4,73),(1,3,31),(2,3,31),(2,6,31),(1,0,37),(0,3,79),(0,4,79),(3,0,37),(3,0,45),(0,2,45),(3,2,45),(1,2,37),(1,0,46),(1,0,50),(1,2,7),(1,8,11),(1,8,37),(2,1,69),(2,1,75),(1,27,37),(1,0,58),(1,0,71),(1,1,71),(2,3,71),(1,31,37),(1,0,77),(1,1,77),(2,4,77),(2,4,48),(2,3,52),(1,1,56),(1,2,48),(1,2,52),(1,0,102),(1,11,24),(2,3,109),(1,11,27),(1,11,37),(3,11,37),(2,4,110),(1,0,98),(1,11,28),(2,4,116),(1,11,31),(2,3,117),(3,11,45),(0,2,64),(1,2,64),(2,2,64),(3,2,64),(0,3,21),(0,4,21),(1,4,12),(2,4,12),(3,12,21),(2,3,22),(2,4,22),(1,12,22),(2,4,121),(2,3,20),(2,4,20),(1,1,81),(2,1,81),(1,2,81),(2,2,81),(1,3,81),(3,4,13),(0,13,21),(1,0,142),(1,0,130),(2,13,22),(0,2,136),(3,2,136),(2,13,27),(2,13,28),(2,13,31),(1,0,35),(2,3,35),(1,0,152),(2,13,35),(1,20,81),(0,3,138),(1,2,14),(3,14,21),(1,14,22),(1,1,82),(0,2,65),(1,2,65),(2,2,65),(3,2,65),(2,3,16),(3,16,21),(1,16,22),(2,3,161),(3,20,140),(1,1,80),(2,1,80),(1,2,80),(2,2,80),(3,3,17),(0,17,21),(1,0,175),(1,0,131),(2,17,22),(2,17,24),(2,17,27),(0,2,170),(3,2,170),(2,17,31),(1,0,33),(2,4,33),(1,0,185),(2,17,33),(1,20,80),(0,4,172),(1,2,18),(3,18,21),(1,18,22),(3,1,38),(2,21,37),(0,21,38),(3,37,38),(2,21,39),(2,21,40),(1,22,37),(3,22,38),(1,22,39),(1,22,40),(3,2,25),(3,2,29),(2,25,37),(2,29,37),(1,4,26),(1,27,40),(1,3,30),(1,31,39),(1,37,193),(3,37,193),(1,1,212)]
def h48W : BT Decor := buildWiresBT 8 h48Base h48Steps
def h48AutoList : List (List (Nat × Nat)) := [[]]
def h48Autos : BT (List (Nat × Nat)) := btOfList 1 h48AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Pairs : goodPairs h48G h48Pos h48Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48BaseOk : ∀ x ∈ h48Base, faithful h48Pos h48Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48WOk : btAll (fun x => faithful h48Pos h48Neg x ∧ x.1 < 2^128) h48W := buildWiresBT_faithful h48BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h48G = h48G) h48Autos := btAll_ofList (autos_of (by decide +kernel))
def h48SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 8,5),some (subcubeFast 0 16,5),some (subcubeFast 0 32,5),some (subcubeFast 1 0,5),some (subcubeFast 1 16,4),some (subcubeFast 1 32,4),some (subcubeFast 2 0,5),some (subcubeFast 2 8,4),some (subcubeFast 8 0,6),some (subcubeFast 16 0,4),some (subcubeFast 32 0,4)]
def h48Slices : BT (Option (Nat × Nat)) := btOfList 4 h48SliceList
def h48Specs : List PoolSpec := [(3,[]),(6,[]),(8,[(0,0,1)]),(4,[]),(5,[]),(8,[]),(0,[]),(8,[(0,0,1),(1,3,5)]),(1,[]),(8,[(0,0,1),(2,3,5)]),(9,[]),(8,[(0,0,1),(1,4,5)]),(2,[]),(8,[(0,0,1),(2,4,5)]),(10,[]),(8,[(1,0,1)]),(6,[(1,0,2)]),(7,[]),(0,[(1,0,1)]),(1,[(1,0,2)]),(2,[(1,0,2)]),(6,[(3,0,2)]),(1,[(3,0,2)]),(2,[(3,0,2)]),(1,[(1,0,1)]),(2,[(1,0,1)]),(8,[(1,0,1),(0,3,6)]),(8,[(1,0,1),(0,4,6)]),(8,[(2,0,1)]),(0,[(2,0,1)]),(6,[(1,2,7)]),(8,[(3,0,1)]),(1,[(1,0,27)]),(2,[(1,0,31)]),(8,[(3,1,3)]),(2,[(1,0,2),(1,0,37)]),(0,[(3,1,3)]),(8,[(3,1,4)]),(1,[(1,0,2),(1,0,37)]),(0,[(3,1,4)]),(3,[(0,3,4)]),(8,[(0,3,4)]),(8,[(0,3,9)]),(8,[(0,4,9)]),(8,[(0,1,3)]),(8,[(0,1,4)]),(8,[(0,0,3)]),(1,[(1,4,12)]),(8,[(0,0,3),(1,4,12)]),(8,[(0,0,3),(2,4,12)]),(1,[(2,4,12)]),(8,[(1,0,3)]),(2,[(1,0,37)]),(2,[(1,0,3)]),(3,[(3,4,13)]),(8,[(1,0,3),(3,4,13)]),(8,[(2,0,3)]),(8,[(3,0,3)]),(2,[(3,0,3)]),(1,[(3,0,37)]),(2,[(3,0,37)]),(8,[(0,0,4)]),(8,[(0,0,4),(2,3,16)]),(2,[(2,3,16)]),(8,[(1,0,4)]),(1,[(1,0,37)]),(1,[(1,0,4)]),(3,[(3,3,17)]),(8,[(1,0,4),(3,3,17)]),(8,[(2,0,4)]),(8,[(3,0,4)]),(1,[(3,0,4)]),(8,[(0,3,21)]),(6,[(0,3,21)]),(8,[(0,4,21)]),(6,[(0,4,21)]),(8,[(2,3,22)]),(8,[(2,4,22)]),(8,[(1,1,3)]),(8,[(1,1,4)]),(8,[(3,1,4),(2,3,31)]),(6,[(3,2,25)]),(0,[(1,1,3)]),(8,[(2,1,3)]),(8,[(2,1,3),(1,4,26)]),(8,[(3,1,3),(2,4,27)]),(3,[(3,3,4)]),(6,[(3,2,29)]),(0,[(1,1,4)]),(8,[(2,1,4)]),(8,[(2,1,4),(1,3,30)]),(3,[(2,3,4)]),(8,[(1,0,33)]),(8,[(2,4,33)]),(8,[(1,0,35)]),(8,[(2,3,35)]),(8,[(0,3,4),(1,3,4)]),(8,[(1,3,4),(0,3,4)]),(8,[(1,3,4)]),(8,[(2,3,4)]),(8,[(3,3,4)])]
def h48Pools : BT (Option BoundPool) := buildPoolsBT 7 h48W h48R h48Slices h48Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice10 : Slice h48R h48G (subcubeFast 32 0) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h49Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice9 : Slice h48R h48G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h50Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice8 : Slice h48R h48G (subcubeFast 8 0) 6 := slice_fast_direct (zDead := 0) (by decide +kernel) h6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice7 : Slice h48R h48G (subcubeFast 2 8) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice6 : Slice h48R h48G (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice5 : Slice h48R h48G (subcubeFast 1 32) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice4 : Slice h48R h48G (subcubeFast 1 16) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice3 : Slice h48R h48G (subcubeFast 1 0) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice2 : Slice h48R h48G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice1 : Slice h48R h48G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Slice0 : Slice h48R h48G (subcubeFast 0 8) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h51Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h48R h48G p.1 p.2) h48Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h48R h48G p.1 p.2) (forall_cons (fun _ h => by cases h; exact h48Slice0) (forall_cons (fun _ h => by cases h; exact h48Slice1) (forall_cons (fun _ h => by cases h; exact h48Slice2) (forall_cons (fun _ h => by cases h; exact h48Slice3) (forall_cons (fun _ h => by cases h; exact h48Slice4) (forall_cons (fun _ h => by cases h; exact h48Slice5) (forall_cons (fun _ h => by cases h; exact h48Slice6) (forall_cons (fun _ h => by cases h; exact h48Slice7) (forall_cons (fun _ h => by cases h; exact h48Slice8) (forall_cons (fun _ h => by cases h; exact h48Slice9) (forall_cons (fun _ h => by cases h; exact h48Slice10) (fun _ h => (List.not_mem_nil h).elim))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h48R h48G c) h48Pools := buildPoolsBT_sound h48SlicesOk
def h48Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h48G (3 - 1) xs.toFinset) h48Empty := trivial
def h48Block3_0 : List NodeSpec := [([1,3,60,81],[],[0]),([1,4,60,80],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test3_0 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Empty 3 h48Block3_0 = true := by decide +kernel
def h48Nodes3 : List NodeSpec := h48Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Check3 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Empty 3 h48Nodes3 = true := h48Test3_0
def h48Bucket3 : BT (List (List Nat)) := buildBucketsBT h48W h48Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h48G 3 xs.toFinset) h48Bucket3 := buildBucketsBT_sound (by decide) h48Pairs h48WOk h48PoolsOk h48AutosOk h48EmptyOk h48Check3
def h48Block4_0 : List NodeSpec := [([3,4,6,9,45],[],[0]),([1,3,4,9,55],[5],[0]),([1,3,4,9,61],[],[0]),([1,4,9,27,79],[35],[0]),([1,3,4,9,95],[],[0]),([1,3,9,31,79],[38],[0]),([1,3,4,9,59],[],[0]),([1,4,9,48,79],[35],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test4_0 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Block4_0 = true := by decide +kernel
def h48Block4_1 : List NodeSpec := [([1,3,9,52,79],[38],[0]),([0,1,3,4,56],[5],[0]),([0,3,4,9,105],[],[0]),([0,1,3,11,114],[],[0]),([0,1,4,11,119],[],[0]),([0,1,3,4,120],[],[0]),([2,3,4,54,64],[],[0]),([0,2,3,64,133],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test4_1 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Block4_1 = true := by decide +kernel
def h48Block4_2 : List NodeSpec := [([0,2,3,64,135],[],[0]),([0,1,2,81,130],[],[0]),([0,2,27,81,136],[],[0]),([0,2,27,81,137],[],[0]),([2,3,4,54,68],[],[0]),([1,2,3,54,81],[],[0]),([0,1,2,81,134],[],[0]),([0,1,2,3,155],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test4_2 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Block4_2 = true := by decide +kernel
def h48Block4_3 : List NodeSpec := [([0,1,3,81,146],[],[0]),([0,1,3,81,147],[],[0]),([2,3,4,54,65],[],[0]),([0,2,4,65,168],[],[0]),([0,2,4,65,134],[],[0]),([1,2,4,54,140],[],[0]),([0,1,2,4,169],[],[0]),([0,1,2,80,131],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test4_3 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Block4_3 = true := by decide +kernel
def h48Block4_4 : List NodeSpec := [([0,2,31,80,170],[],[0]),([0,2,31,80,171],[],[0]),([2,3,4,54,74],[],[0]),([1,2,4,54,80],[],[0]),([0,1,2,80,135],[],[0]),([0,1,2,4,188],[],[0]),([0,1,4,80,181],[],[0]),([0,1,4,80,182],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test4_4 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Block4_4 = true := by decide +kernel
def h48Block4_5 : List NodeSpec := [([0,1,2,38,194],[],[0]),([0,1,2,37,200],[],[0]),([1,3,4,45,60],[],[0]),([0,1,37,38,85],[],[0]),([0,2,37,45,193],[],[0]),([0,1,2,37,212],[],[0]),([0,2,37,57,193],[],[0]),([0,1,2,37,211],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test4_5 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Block4_5 = true := by decide +kernel
def h48Block4_6 : List NodeSpec := [([0,1,2,37,213],[],[0]),([2,3,4,54,101],[],[0]),([2,3,4,54,97],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test4_6 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Block4_6 = true := by decide +kernel
def h48Nodes4 : List NodeSpec := h48Block4_0 ++ h48Block4_1 ++ h48Block4_2 ++ h48Block4_3 ++ h48Block4_4 ++ h48Block4_5 ++ h48Block4_6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Check4 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket3 4 h48Nodes4 = true := by
  unfold h48Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h48Test4_0,h48Test4_1⟩,h48Test4_2⟩,h48Test4_3⟩,h48Test4_4⟩,h48Test4_5⟩,h48Test4_6⟩
def h48Bucket4 : BT (List (List Nat)) := buildBucketsBT h48W h48Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h48G 4 xs.toFinset) h48Bucket4 := buildBucketsBT_sound (by decide) h48Pairs h48WOk h48PoolsOk h48AutosOk h48Bucket3Ok h48Check4
def h48Block5_0 : List NodeSpec := [([1,3,4,6,9,37],[3,4,16],[0]),([1,3,4,6,9,46],[0,3,16],[0]),([1,3,4,6,9,47],[3],[0]),([1,3,4,6,9,50],[0,4,16],[0]),([1,3,4,6,9,51],[4],[0]),([0,1,3,4,11,66],[15],[0]),([1,2,3,4,6,67],[5],[0]),([1,2,3,4,6,73],[5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_0 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_0 = true := by decide +kernel
def h48Block5_1 : List NodeSpec := [([1,2,3,4,6,79],[1,3,4],[0]),([0,2,3,4,6,45],[0,10,14],[0]),([0,1,2,3,4,55],[5,6,8,12],[0]),([0,1,2,3,4,61],[],[0]),([0,1,3,4,11,90],[31],[0]),([0,2,3,4,8,45],[],[0]),([0,1,2,3,4,91],[5,6],[0]),([0,1,4,9,27,37],[16,20],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_1 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_1 = true := by decide +kernel
def h48Block5_2 : List NodeSpec := [([0,1,3,4,9,58],[0],[0]),([0,1,3,4,9,71],[],[0]),([0,1,3,9,31,37],[16,19],[0]),([0,1,3,4,9,77],[],[0]),([1,3,4,9,79],[3,4,5,35,38,40],[0]),([1,3,4,9,37,79],[0,3,35,38],[0]),([0,1,3,4,9,45],[0,6],[0]),([0,1,4,9,37,48],[6,20],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_2 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_2 = true := by decide +kernel
def h48Block5_3 : List NodeSpec := [([0,1,3,9,37,52],[6,19],[0]),([0,1,3,4,9,62],[0,5,16],[0]),([0,1,3,4,9,63],[0,5],[0]),([0,1,3,4,9,103],[],[0]),([0,1,3,4,9,104],[],[0]),([1,2,3,4,9,79],[3,5],[0]),([0,1,2,3,4,63],[0],[0]),([0,1,3,4,11,102],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_3 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_3 = true := by decide +kernel
def h48Block5_4 : List NodeSpec := [([0,1,3,4,11,109],[44],[0]),([0,1,4,11,27,37],[21,23],[0]),([0,1,3,4,11,58],[],[0]),([0,1,3,4,11,71],[],[0]),([0,1,3,4,11,111],[],[0]),([0,1,3,4,11,110],[23],[0]),([0,1,3,4,11,98],[],[0]),([0,1,3,4,11,116],[45],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_4 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_4 = true := by decide +kernel
def h48Block5_5 : List NodeSpec := [([0,1,3,11,31,37],[21,22],[0]),([0,1,3,4,11,77],[],[0]),([0,1,3,4,11,118],[],[0]),([0,1,3,4,11,117],[22],[0]),([0,1,3,4,11,45],[5],[0]),([0,1,3,4,11,112],[41],[0]),([0,1,3,4,11,113],[],[0]),([0,2,3,4,21,64],[5,10,24],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_5 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_5 = true := by decide +kernel
def h48Block5_6 : List NodeSpec := [([0,1,2,3,21,127],[10,47],[0]),([0,1,2,3,21,128],[],[0]),([0,1,2,3,4,129],[0,5],[0]),([0,2,3,4,22,64],[],[0]),([0,1,2,3,22,127],[],[0]),([0,1,2,3,22,128],[],[0]),([0,1,2,3,4,132],[0,5],[0]),([0,2,3,4,64,121],[0,4,10,24],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_6 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_6 = true := by decide +kernel
def h48Block5_7 : List NodeSpec := [([0,2,3,4,64,122],[10,24],[0]),([0,2,3,4,64,123],[],[0]),([0,2,3,4,64,124],[],[0]),([0,2,3,4,20,64],[0,4,10,24],[0]),([0,2,3,4,23,64],[0],[0]),([0,1,2,3,21,81],[],[0]),([0,1,2,3,21,141],[],[0]),([0,1,2,3,4,142],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_7 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_7 = true := by decide +kernel
def h48Block5_8 : List NodeSpec := [([0,1,2,4,13,130],[],[0]),([0,1,2,3,22,81],[8],[0]),([0,1,2,3,22,141],[],[0]),([0,1,2,3,4,145],[],[0]),([0,1,2,27,81],[3,4,8,40,52],[0]),([0,1,2,4,27,81],[4,52],[0]),([0,1,2,4,27,148],[],[0]),([1,2,3,4,13,88],[1],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_8 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_8 = true := by decide +kernel
def h48Block5_9 : List NodeSpec := [([0,1,2,4,13,98],[14],[0]),([0,1,2,3,4,149],[8],[0]),([0,1,2,4,13,77],[14],[0]),([0,1,2,3,4,150],[8],[0]),([0,2,3,4,20,68],[8],[0]),([0,2,3,4,23,68],[6],[0]),([0,1,2,4,13,152],[14],[0]),([0,1,2,3,4,154],[8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_9 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_9 = true := by decide +kernel
def h48Block5_10 : List NodeSpec := [([0,1,2,3,20,81],[8,14,40],[0]),([0,1,2,3,23,81],[],[0]),([0,1,2,3,81,136],[8,14,52],[0]),([0,1,2,3,81,137],[4,8],[0]),([0,1,2,3,81,138],[],[0]),([0,1,2,3,81,139],[],[0]),([0,1,2,3,4,136],[5,6,8,14],[0]),([0,1,2,4,14,125],[6],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_10 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_10 = true := by decide +kernel
def h48Block5_11 : List NodeSpec := [([0,1,2,3,4,158],[5],[0]),([0,1,2,3,4,159],[5],[0]),([0,1,2,3,4,160],[5,6],[0]),([0,2,3,4,21,65],[5,14,25],[0]),([0,1,2,4,21,140],[14,52],[0]),([0,1,2,4,21,165],[],[0]),([0,1,2,3,4,166],[0,5],[0]),([0,2,3,4,22,65],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_11 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_11 = true := by decide +kernel
def h48Block5_12 : List NodeSpec := [([0,1,2,4,22,140],[],[0]),([0,1,2,4,22,165],[],[0]),([0,1,2,3,4,167],[0,5],[0]),([0,2,3,4,65,161],[0,3,14,25],[0]),([0,2,3,4,65,162],[14,25],[0]),([0,2,3,4,65,163],[],[0]),([0,2,3,4,65,164],[],[0]),([0,2,3,4,20,65],[0,3,14,25],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_12 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_12 = true := by decide +kernel
def h48Block5_13 : List NodeSpec := [([0,2,3,4,23,65],[0],[0]),([0,1,2,4,20,140],[0,8,14,52],[0]),([0,1,2,4,23,140],[],[0]),([0,1,2,4,21,80],[],[0]),([0,1,2,4,21,174],[],[0]),([0,1,2,3,4,175],[],[0]),([0,1,2,4,22,80],[12],[0]),([0,1,2,4,22,174],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_13 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_13 = true := by decide +kernel
def h48Block5_14 : List NodeSpec := [([0,1,2,3,17,131],[],[0]),([0,1,2,3,4,178],[],[0]),([1,2,3,4,17,87],[1],[0]),([0,1,2,3,17,102],[10],[0]),([0,1,2,3,4,179],[8],[0]),([0,1,2,3,17,71],[10],[0]),([0,1,2,3,4,180],[8],[0]),([0,1,2,31,80],[3,4,12,40,65],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_14 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_14 = true := by decide +kernel
def h48Block5_15 : List NodeSpec := [([0,1,2,3,31,80],[3,65],[0]),([0,1,2,3,31,183],[],[0]),([0,2,3,4,20,74],[12],[0]),([0,2,3,4,23,74],[6],[0]),([0,1,2,3,17,185],[10],[0]),([0,1,2,3,4,187],[8],[0]),([0,1,2,4,20,80],[10,12,40],[0]),([0,1,2,4,23,80],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_15 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_15 = true := by decide +kernel
def h48Block5_16 : List NodeSpec := [([0,1,2,4,80,170],[10,12,65],[0]),([0,1,2,4,80,171],[3,12],[0]),([0,1,2,4,80,172],[],[0]),([0,1,2,4,80,173],[],[0]),([0,1,2,3,4,170],[5,6,10,12],[0]),([0,1,2,3,18,126],[6],[0]),([0,1,2,3,4,191],[5],[0]),([0,1,2,3,4,192],[5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_16 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_16 = true := by decide +kernel
def h48Block5_17 : List NodeSpec := [([0,2,3,4,21,45],[5],[0]),([0,1,2,21,37,38],[10],[0]),([0,1,2,3,4,194],[],[0]),([0,1,2,4,38,125],[10],[0]),([0,1,2,3,38,126],[10],[0]),([0,1,2,3,4,195],[],[0]),([0,1,2,3,4,197],[],[0]),([0,1,2,3,4,198],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_17 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_17 = true := by decide +kernel
def h48Block5_18 : List NodeSpec := [([0,1,2,3,4,143],[6,12,14],[0]),([0,1,2,3,4,176],[6,8,10],[0]),([0,2,3,4,22,45],[5],[0]),([0,1,2,22,37,38],[8],[0]),([0,1,2,3,4,199],[6],[0]),([0,1,2,3,4,200],[],[0]),([0,1,2,3,39,131],[],[0]),([0,1,2,3,4,201],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_18 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_18 = true := by decide +kernel
def h48Block5_19 : List NodeSpec := [([0,1,2,4,40,130],[],[0]),([0,1,2,3,4,202],[],[0]),([0,1,2,3,4,144],[],[0]),([0,1,2,3,4,177],[],[0]),([0,1,2,3,4,108],[8],[0]),([0,1,2,25,29,37],[1,8],[0]),([0,1,2,4,25,49],[],[0]),([0,1,2,3,29,53],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_19 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_19 = true := by decide +kernel
def h48Block5_20 : List NodeSpec := [([0,1,2,3,4,45],[5,6],[0]),([0,1,2,25,31,37],[1,8],[0]),([0,1,2,4,25,77],[80],[0]),([0,1,2,4,37,205],[8],[0]),([0,1,2,27,29,37],[1,8],[0]),([0,1,2,3,29,71],[85],[0]),([0,1,2,27,31,37],[1,8],[0]),([0,1,2,4,27,79],[8,52],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_20 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_20 = true := by decide +kernel
def h48Block5_21 : List NodeSpec := [([0,1,2,4,27,208],[8],[0]),([0,1,2,3,4,95],[],[0]),([0,1,2,3,4,96],[8],[0]),([0,1,2,3,4,115],[8],[0]),([0,1,2,3,37,206],[8],[0]),([0,1,2,3,31,79],[12,65],[0]),([0,1,2,3,31,210],[12],[0]),([0,1,2,3,4,100],[8],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_21 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_21 = true := by decide +kernel
def h48Block5_22 : List NodeSpec := [([0,1,2,3,4,186],[8],[0]),([0,1,2,3,4,153],[8],[0]),([0,1,2,3,4,59],[],[0]),([0,1,2,3,4,83],[5,6],[0]),([0,1,3,4,45,84],[6],[0]),([0,1,3,4,45,85],[5],[0]),([0,1,3,4,37,85],[],[0]),([0,1,2,37,38,45],[8,10,96],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_22 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_22 = true := by decide +kernel
def h48Block5_23 : List NodeSpec := [([0,1,2,37,38,57],[8],[0]),([0,1,2,37,38,86],[97],[0]),([0,1,2,37,193],[3,8,40],[0]),([0,1,2,37,196],[3,8,40],[0]),([0,2,3,4,20,101],[10,12],[0]),([0,2,3,4,23,101],[6],[0]),([0,2,3,4,20,97],[8,14],[0]),([0,2,3,4,23,97],[6],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test5_23 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Block5_23 = true := by decide +kernel
def h48Nodes5 : List NodeSpec := h48Block5_0 ++ h48Block5_1 ++ h48Block5_2 ++ h48Block5_3 ++ h48Block5_4 ++ h48Block5_5 ++ h48Block5_6 ++ h48Block5_7 ++ h48Block5_8 ++ h48Block5_9 ++ h48Block5_10 ++ h48Block5_11 ++ h48Block5_12 ++ h48Block5_13 ++ h48Block5_14 ++ h48Block5_15 ++ h48Block5_16 ++ h48Block5_17 ++ h48Block5_18 ++ h48Block5_19 ++ h48Block5_20 ++ h48Block5_21 ++ h48Block5_22 ++ h48Block5_23
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Check5 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket4 5 h48Nodes5 = true := by
  unfold h48Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h48Test5_0,h48Test5_1⟩,h48Test5_2⟩,h48Test5_3⟩,h48Test5_4⟩,h48Test5_5⟩,h48Test5_6⟩,h48Test5_7⟩,h48Test5_8⟩,h48Test5_9⟩,h48Test5_10⟩,h48Test5_11⟩,h48Test5_12⟩,h48Test5_13⟩,h48Test5_14⟩,h48Test5_15⟩,h48Test5_16⟩,h48Test5_17⟩,h48Test5_18⟩,h48Test5_19⟩,h48Test5_20⟩,h48Test5_21⟩,h48Test5_22⟩,h48Test5_23⟩
def h48Bucket5 : BT (List (List Nat)) := buildBucketsBT h48W h48Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h48G 5 xs.toFinset) h48Bucket5 := buildBucketsBT_sound (by decide) h48Pairs h48WOk h48PoolsOk h48AutosOk h48Bucket4Ok h48Check5
def h48Block6_0 : List NodeSpec := [([0,1,3,4,36],[0,1,2,3,5,6],[0]),([0,1,2,4,41],[0,1,4,7,8],[0]),([0,1,2,4,42],[0,1,3,4,9,10],[0]),([0,1,2,3,43],[0,1,3,11,12],[0]),([0,1,2,3,44],[0,1,3,4,13,14],[0]),([1,3,4,6,9],[0,3,4,5,15,16,17,18],[0]),([0,1,3,4,6,9],[0,3,4,5,6,15,16,17,19,20],[0]),([0,1,3,4,6,11],[0,3,4,5,6,15,17,21,22,23],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_0 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_0 = true := by decide +kernel
def h48Block6_1 : List NodeSpec := [([0,1,2,3,4,6,27],[0,8,10,17,24],[0]),([0,1,2,3,4,6,31],[0,12,14,17,25],[0]),([0,1,2,3,4,6,37],[0,1,3,4,8,10,12,14],[0]),([0,1,2,3,4,46],[0,1,3,5,6,10,12,14,24,26],[0]),([0,1,2,3,4,6,46],[0,1,3,8,10],[0]),([0,1,2,3,4,47],[3,5,6,10,12,14,24],[0]),([0,1,2,3,4,6,47],[3,8,10],[0]),([0,1,2,3,4,50],[0,1,4,5,6,8,10,14,25,27],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_1 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_1 = true := by decide +kernel
def h48Block6_2 : List NodeSpec := [([0,1,2,3,4,6,50],[0,1,4,12,14],[0]),([0,1,2,3,4,51],[4,5,6,8,10,14,25],[0]),([0,1,2,3,4,6,51],[4,12,14],[0]),([1,3,4,7,9],[0,3,4,16,17,29],[0]),([0,1,2,3,4,6],[0,1,5,6,8,10,12,14,15,17,24,25],[0]),([0,1,3,4,89],[0,3,4,5,6,28,30],[0]),([0,1,3,4,8,11],[0,3,4,5,21,22,23,31],[0]),([0,1,2,3,4,8,37],[1,3,4,8,10,12,14],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_2 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_2 = true := by decide +kernel
def h48Block6_3 : List NodeSpec := [([0,1,2,3,4,69],[0,1,3,5,6,10,12,14,32],[0]),([0,1,2,3,4,75],[0,1,4,5,6,8,10,14,33],[0]),([0,1,3,4,9,27],[0,3,6,16,17,19,20,34,36],[0]),([0,1,3,4,9,31],[0,4,6,16,17,19,20,37,39],[0]),([0,1,3,4,9,37],[0,3,4,6,16,19,20,40,41],[0]),([0,1,3,4,9,48],[0,3,5,6,16,17,19,20,42],[0]),([0,1,3,4,9,52],[0,4,5,6,16,17,19,20,43],[0]),([0,1,2,3,4,9,37],[0,3,5,6,8,10,12,14,41],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_3 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_3 = true := by decide +kernel
def h48Block6_4 : List NodeSpec := [([0,1,2,3,4,48],[0,1,3,5,6,10,12,14,17,42],[0]),([0,1,2,3,4,52],[0,1,4,5,6,8,10,14,17,43],[0]),([0,1,3,4,9],[0,3,4,5,6,16,17,19,20],[0]),([0,1,3,4,11,24],[0,3,5,21,22,23,44],[0]),([0,1,3,4,11,27],[0,3,5,21,22,23,34],[0]),([0,1,3,4,11,28],[0,4,5,21,22,23,45],[0]),([0,1,3,4,11,31],[0,4,5,21,22,23,37],[0]),([0,1,3,4,11,37],[0,3,4,5,21,22,23,40,41],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_4 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_4 = true := by decide +kernel
def h48Block6_5 : List NodeSpec := [([0,1,2,3,4,12,21],[0,1,5,6,8,10],[0]),([0,1,2,3,4,12,22],[0,1,5,6],[0]),([0,2,3,4,64],[0,3,4,10,24],[0]),([0,1,2,3,4,64],[0,1,3,4,5,6,10,12,14,24],[0]),([0,2,3,4,92],[0,1,4,10,32],[0]),([0,1,3,4,106],[0,4,5,6,10,19,42],[0]),([0,1,2,3,127],[0,10,12,47,48],[0]),([0,1,2,3,128],[0,4,10,14,49,50],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_5 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_5 = true := by decide +kernel
def h48Block6_6 : List NodeSpec := [([0,1,2,3,4,13,21],[6,8],[0]),([0,1,2,3,4,13,22],[1,5,6,8],[0]),([0,1,2,4,13,27],[0,1,3,8,10,36,53],[0]),([0,1,2,3,4,13,28],[0,1,8,12,14],[0]),([0,1,2,3,4,13,31],[4,8,12,14],[0]),([0,1,2,3,4,68],[0,1,3,5,6,8,10,12,14],[0]),([0,1,2,3,4,13,35],[6,8,12,14],[0]),([0,1,2,3,81],[3,4,8,14,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_6 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_6 = true := by decide +kernel
def h48Block6_7 : List NodeSpec := [([0,1,2,3,4,81],[0,1,3,4,5,6,8,10,14,40,52],[0]),([0,1,2,3,141],[3,8,12,54,55],[0]),([0,1,2,3,4,14,21],[0,5,6,8],[0]),([0,1,2,3,4,14,22],[0,1,5,6],[0]),([0,1,2,3,4,72],[0,1,4,5,6,8,12,14],[0]),([0,1,3,4,157],[0,4,5,6,8,56],[0]),([0,1,2,3,4,15,21],[3,6,10],[0]),([0,1,2,3,4,15,22],[1,3,5,6,8,10],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_7 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_7 = true := by decide +kernel
def h48Block6_8 : List NodeSpec := [([0,1,2,4,15,27],[0,1,3,8,10,36,58],[0]),([0,1,2,3,4,15,28],[1,3,8,10],[0]),([0,1,2,3,4,15,31],[3,4,8,10,12,14],[0]),([0,1,2,3,4,15,35],[3,6,8,10],[0]),([0,1,2,3,4,82],[1,3,4,5,6,10,14,40,59,60],[0]),([0,1,2,3,4,16,21],[0,1,5,6,12,14],[0]),([0,1,2,3,4,16,22],[0,1,5,6],[0]),([0,2,3,4,65],[0,3,14,25],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_8 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_8 = true := by decide +kernel
def h48Block6_9 : List NodeSpec := [([0,1,2,3,4,65],[0,1,3,5,6,8,10,14,25],[0]),([0,2,3,4,93],[0,1,3,14,33],[0]),([0,1,3,4,107],[0,3,5,6,14,20,43],[0]),([0,1,2,4,140],[0,8,14,52],[0]),([0,1,2,4,165],[0,3,10,14,62,63],[0]),([0,1,2,3,4,17,21],[6,12],[0]),([0,1,2,3,4,17,22],[1,5,6,12],[0]),([0,1,2,3,4,17,24],[0,1,8,10,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_9 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_9 = true := by decide +kernel
def h48Block6_10 : List NodeSpec := [([0,1,2,3,4,17,27],[3,8,10,12],[0]),([0,1,2,3,17,31],[0,1,4,12,14,39,66],[0]),([0,1,2,3,4,74],[0,1,4,5,6,8,10,12,14],[0]),([0,1,2,3,4,17,33],[6,8,10,12],[0]),([0,1,2,4,80],[3,4,10,12,40],[0]),([0,1,2,3,4,80],[0,1,3,5,6,8,10,12,40,65],[0]),([0,1,2,4,174],[3,8,12,67,68],[0]),([0,1,2,3,4,18,21],[0,5,6,12],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_10 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_10 = true := by decide +kernel
def h48Block6_11 : List NodeSpec := [([0,1,2,3,4,18,22],[0,1,5,6],[0]),([0,1,2,3,4,78],[0,1,3,5,6,8,10,12],[0]),([0,1,3,4,190],[0,3,5,6,12,69],[0]),([0,1,2,3,4,19,21],[4,6,14],[0]),([0,1,2,3,4,19,22],[1,4,5,6,12,14],[0]),([0,1,2,3,4,19,24],[1,4,12,14],[0]),([0,1,2,3,4,19,27],[3,4,8,10,12,14],[0]),([0,1,2,3,19,31],[0,1,4,12,14,39,71],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_11 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_11 = true := by decide +kernel
def h48Block6_12 : List NodeSpec := [([0,1,2,3,4,19,33],[4,6,12,14],[0]),([0,1,2,3,4,90],[0,1,5,6,8,10,12,14,17,21,31],[0]),([0,1,2,3,4,21,37],[1,5,6,10],[0]),([0,1,2,3,4,21,38],[6,8,12],[0]),([0,1,2,3,4,21,39],[6,8,10,12],[0]),([0,1,2,3,4,21,40],[6,8,12,14],[0]),([0,1,2,3,4,125],[0,1,5,6,10,12,14,17,72,73],[0]),([0,1,2,3,4,126],[0,1,5,6,8,10,14,17,74,75],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_12 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_12 = true := by decide +kernel
def h48Block6_13 : List NodeSpec := [([0,1,2,3,4,66],[0,1,5,6,8,10,12,14,15],[0]),([0,1,2,3,4,22,37],[1,5,6,8,10,12,14],[0]),([0,1,2,3,4,22,38],[1,5,6,8],[0]),([0,1,2,3,4,22,39],[1,5,6,12],[0]),([0,1,2,3,4,22,40],[1,5,6,8],[0]),([0,1,2,3,4,130],[0,1,5,6,10,12,14,76],[0]),([0,1,2,3,4,131],[0,1,5,6,8,10,14,77],[0]),([0,1,2,3,4,87],[0,1,3,5,6,10,12,14,17,24],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_13 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_13 = true := by decide +kernel
def h48Block6_14 : List NodeSpec := [([0,1,2,3,4,27],[0,1,3,5,6,8,10,12,14,34],[0]),([0,1,2,3,4,102],[0,1,5,6,8,10,14,17],[0]),([0,1,2,3,4,25,29],[1,8,12,17,78,79],[0]),([0,1,2,3,4,25,31],[8,10,12,14,17,37],[0]),([0,1,3,4,203],[3,6,8,17,78,81],[0]),([0,1,2,4,25,37],[1,3,8,10,12,40,82],[0]),([0,1,2,3,4,53],[0,1,3,5,6,8,10,14],[0]),([0,1,2,3,207],[1,3,8,12,84],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_14 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_14 = true := by decide +kernel
def h48Block6_15 : List NodeSpec := [([0,1,2,3,99],[1,3,8,14,17],[0]),([0,1,2,3,4,99],[0,1,3,5,6,8,14,17],[0]),([0,1,2,3,4,67],[0,1,3,5,6,8,10,12,14,32],[0]),([0,1,2,3,4,27,67],[0,1,8,10,32],[0]),([0,1,2,3,4,27,29],[8,10,12,17,34],[0]),([0,1,2,3,4,27,31],[8,10,12,14],[0]),([0,1,2,4,27,37],[1,3,8,10,12,36,40],[0]),([0,1,2,4,27,40],[1,3,8,10,12,36,86],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_15 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_15 = true := by decide +kernel
def h48Block6_16 : List NodeSpec := [([0,1,2,3,4,58],[0,5,6,10,14],[0]),([0,1,2,3,4,27,70],[1,8,10,12,14],[0]),([0,1,2,3,4,71],[0,1,5,6,8,10,14,85],[0]),([0,1,2,3,4,27,71],[1,8,10,12],[0]),([0,1,2,3,4,88],[0,1,4,5,6,8,10,14,17,25],[0]),([0,1,2,3,4,98],[0,1,5,6,8,10,14,17],[0]),([0,1,2,3,4,31],[0,1,4,5,6,8,10,12,14,37],[0]),([0,1,3,4,204],[4,6,12,17,79,87],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_16 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_16 = true := by decide +kernel
def h48Block6_17 : List NodeSpec := [([0,1,2,3,29,37],[1,4,8,12,14,40,88],[0]),([0,1,2,3,4,49],[0,1,4,5,6,8,10,12],[0]),([0,1,2,4,209],[1,3,8,12,90],[0]),([0,1,2,4,94],[1,4,10,12,17],[0]),([0,1,2,3,4,94],[0,1,4,5,6,8,10,12,17],[0]),([0,1,2,3,4,73],[0,1,4,5,6,8,10,12,14,33],[0]),([0,1,2,3,4,31,73],[0,1,12,14,33],[0]),([0,1,2,3,31,37],[1,4,8,12,14,39,40],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_17 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_17 = true := by decide +kernel
def h48Block6_18 : List NodeSpec := [([0,1,2,3,31,39],[1,4,8,12,14,39,91],[0]),([0,1,2,3,4,31,76],[1,8,10,12,14],[0]),([0,1,2,3,4,77],[0,1,5,6,8,10,12,14,80],[0]),([0,1,2,3,4,31,77],[1,8,10,12,14],[0]),([0,1,2,3,4,189],[0,1,3,5,6,8,14,17],[0]),([0,1,2,3,4,184],[0,1,3,5,6,10,12,14,17,92],[0]),([0,1,2,3,4,185],[0,1,5,6,8,10,14,17,93],[0]),([0,1,2,3,4,156],[0,1,4,5,6,8,10,12,17],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_18 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_18 = true := by decide +kernel
def h48Block6_19 : List NodeSpec := [([0,1,2,3,4,151],[0,1,4,5,6,8,10,14,17,94],[0]),([0,1,2,3,4,152],[0,1,5,6,8,10,14,17,95],[0]),([0,1,2,3,4,79],[0,1,3,4,5,6,8,10,12,14,40,52,65],[0]),([0,1,2,3,4,37,79],[0,3,8,10,12,14,40,52,65],[0]),([0,1,2,3,4,45],[0,1,5,6,8,10,12,14],[0]),([0,1,2,3,4,37,45],[1,8,10,12,14,41],[0]),([0,1,2,3,4,37,57],[1,8,10,12,14],[0]),([0,1,2,3,4,37,86],[5,6,41],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_19 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_19 = true := by decide +kernel
def h48Block6_20 : List NodeSpec := [([0,1,2,37,38],[3,8,10,40,96],[0]),([0,1,2,3,4,193],[0,1,3,5,6,8,12],[0]),([0,1,2,3,4,101],[0,1,4,5,6,8,10,12],[0]),([0,1,2,3,4,37],[0,1,3,5,6,8,10,12,14,40,41],[0]),([0,1,2,3,4,97],[0,1,3,5,6,8,10,14],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test6_20 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Block6_20 = true := by decide +kernel
def h48Nodes6 : List NodeSpec := h48Block6_0 ++ h48Block6_1 ++ h48Block6_2 ++ h48Block6_3 ++ h48Block6_4 ++ h48Block6_5 ++ h48Block6_6 ++ h48Block6_7 ++ h48Block6_8 ++ h48Block6_9 ++ h48Block6_10 ++ h48Block6_11 ++ h48Block6_12 ++ h48Block6_13 ++ h48Block6_14 ++ h48Block6_15 ++ h48Block6_16 ++ h48Block6_17 ++ h48Block6_18 ++ h48Block6_19 ++ h48Block6_20
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Check6 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket5 6 h48Nodes6 = true := by
  unfold h48Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h48Test6_0,h48Test6_1⟩,h48Test6_2⟩,h48Test6_3⟩,h48Test6_4⟩,h48Test6_5⟩,h48Test6_6⟩,h48Test6_7⟩,h48Test6_8⟩,h48Test6_9⟩,h48Test6_10⟩,h48Test6_11⟩,h48Test6_12⟩,h48Test6_13⟩,h48Test6_14⟩,h48Test6_15⟩,h48Test6_16⟩,h48Test6_17⟩,h48Test6_18⟩,h48Test6_19⟩,h48Test6_20⟩
def h48Bucket6 : BT (List (List Nat)) := buildBucketsBT h48W h48Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h48G 6 xs.toFinset) h48Bucket6 := buildBucketsBT_sound (by decide) h48Pairs h48WOk h48PoolsOk h48AutosOk h48Bucket5Ok h48Check6
def h48Block7_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3,4,5,6,8,12],[0]),([0,1,2,3,4,6],[0,1,3,4,5,6,8,12,15,17],[0]),([0,1,2,3,4,7],[0,1,3,4,5,6,8,12,17,28],[0]),([0,1,2,3,4,8],[0,1,3,4,5,6,8,12,17,31],[0]),([0,1,3,4,9],[0,3,4,5,6,17],[0]),([0,1,2,3,4,9],[0,1,3,4,5,6,8,12,17],[0]),([0,1,2,3,4,10],[0,1,3,4,5,8,12,17],[0]),([0,1,3,4,11],[0,3,4,5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test7_0 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket6 7 h48Block7_0 = true := by decide +kernel
def h48Block7_1 : List NodeSpec := [([0,1,2,3,4,12],[0,1,3,4,5,6,8,10,12,46],[0]),([0,1,2,3,4,13],[0,1,3,4,5,6,8,12,51],[0]),([0,1,2,3,4,14],[0,1,4,5,6,8,12,56],[0]),([0,1,2,3,4,15],[0,1,3,4,5,6,8,10,12,57],[0]),([0,1,2,3,4,16],[0,1,3,4,5,6,8,12,14,61],[0]),([0,1,2,3,4,17],[0,1,3,4,5,6,8,12,64],[0]),([0,1,2,3,4,18],[0,1,3,5,6,8,12,69],[0]),([0,1,2,3,4,19],[0,1,3,4,5,6,8,12,14,70],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test7_1 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket6 7 h48Block7_1 = true := by decide +kernel
def h48Block7_2 : List NodeSpec := [([0,1,2,3,4,21],[0,1,5,6,8,12,17],[0]),([0,1,2,3,4,22],[0,1,5,6,8,12],[0]),([0,1,2,3,4,24],[0,1,3,5,6,8,10,12,17,44],[0]),([0,1,2,3,4,25],[0,1,3,5,6,8,12,17,78],[0]),([0,1,2,3,4,26],[0,1,3,5,6,8,12,17,83],[0]),([0,1,2,3,4,27],[0,1,3,5,6,8,10,12,17,34],[0]),([0,1,2,3,4,28],[0,1,4,5,6,8,12,14,17,45],[0]),([0,1,2,3,4,29],[0,1,4,5,6,8,12,17,79],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test7_2 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket6 7 h48Block7_2 = true := by decide +kernel
def h48Block7_3 : List NodeSpec := [([0,1,2,3,4,30],[0,1,4,5,6,8,12,17,89],[0]),([0,1,2,3,4,31],[0,1,4,5,6,8,12,14,17,37],[0]),([0,1,2,3,4,32],[0,1,3,5,6,8,12,17],[0]),([0,1,2,3,4,33],[0,1,3,5,6,8,10,12,17],[0]),([0,1,2,3,4,34],[0,1,4,5,6,8,12,17],[0]),([0,1,2,3,4,35],[0,1,4,5,6,8,12,14,17],[0]),([0,1,2,3,4,37],[0,1,3,4,5,6,8,10,12,14,41],[0]),([0,1,2,3,4,38],[0,1,3,5,6,8,12,98],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test7_3 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket6 7 h48Block7_3 = true := by decide +kernel
def h48Block7_4 : List NodeSpec := [([0,1,2,3,4,39],[0,1,3,4,5,6,8,10,12,99],[0]),([0,1,2,3,4,40],[0,1,3,5,6,8,12,14,100],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test7_4 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket6 7 h48Block7_4 = true := by decide +kernel
def h48Nodes7 : List NodeSpec := h48Block7_0 ++ h48Block7_1 ++ h48Block7_2 ++ h48Block7_3 ++ h48Block7_4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Check7 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket6 7 h48Nodes7 = true := by
  unfold h48Nodes7 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨h48Test7_0,h48Test7_1⟩,h48Test7_2⟩,h48Test7_3⟩,h48Test7_4⟩
def h48Bucket7 : BT (List (List Nat)) := buildBucketsBT h48W h48Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h48G 7 xs.toFinset) h48Bucket7 := buildBucketsBT_sound (by decide) h48Pairs h48WOk h48PoolsOk h48AutosOk h48Bucket6Ok h48Check7
def h48Block8_0 : List NodeSpec := [([0,1,2,3,4],[5],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Test8_0 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket7 8 h48Block8_0 = true := by decide +kernel
def h48Nodes8 : List NodeSpec := h48Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Check8 : checkNodesBT h48W h48G h48Mask h48Pools h48Autos h48Bucket7 8 h48Nodes8 = true := h48Test8_0
def h48Bucket8 : BT (List (List Nat)) := buildBucketsBT h48W h48Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible h48G 8 xs.toFinset) h48Bucket8 := buildBucketsBT_sound (by decide) h48Pairs h48WOk h48PoolsOk h48AutosOk h48Bucket7Ok h48Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h48Bound : Lower h48R h48G 9 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,2,10),(VAR 4,1,17),(VAR 5,1,33)]) (by decide +kernel) h48Bucket8Ok (by decide +kernel)
def h53R : List Nat := varsOf 62
def h53G : Nat := 0xfffcfcfcfcfcccccfffcfcfcfcfccccc
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h53Bound : Lower h53R h53G 6 := lift_of (z := 2) (o := 8) (essPairs := [(VAR 1,0,2),(VAR 3,48,56)]) (by decide +kernel) h26Bound

def h0R : List Nat := varsOf 63
def h0G : Nat := 0xfee8e8a8eca8c888fee8e8a8eca8c888
def h0Pos : List Nat :=
  [
    14,14,14,57,21,14,57,37,54,21,54,37,58,54,57,57,37,7,11,19,35,7,35,60,60,60,29,60,29,7,54,23,
    58,30,29,46,45,53,51,7,45,3,58,15,30,53,3,14,45,26,26,27,43,43,3,3,3,7,11,11,14,14,19,19,
    19,19,19,21,21,21,21,21,26,30,30,35,37,37,37,37,45,51,54,54,54,57,60
  ]
def h0Neg : List Nat :=
  [
    12,13,10,56,17,6,49,36,38,5,22,5,56,52,41,25,33,6,10,18,34,5,33,52,44,28,25,56,28,1,50,22,
    42,22,13,38,13,52,49,4,41,6,50,13,28,49,5,22,44,18,10,25,42,41,17,18,34,22,1,2,2,28,2,16,
    22,25,49,1,4,25,28,49,28,6,10,2,1,13,49,52,40,17,6,18,36,17,42
  ]
def h0Mask : Nat := fullMask 87
def mapTable {α β : Type} (f : α → β) : BT α → BT β
  | .empty => .empty
  | .leaf a => .leaf (f a)
  | .node l r => .node (mapTable f l) (mapTable f r)
theorem mapTable_sound {α β : Type} (f : α → β) (P : β → Prop) (h : ∀ a, P (f a))
    (table : BT α) : btAll P (mapTable f table) := by
  induction table with
  | empty => exact trivial
  | leaf a => exact h a
  | node l r il ir => exact ⟨il, ir⟩
def h0Base : List Decor :=
  [
    (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x23f8ffcff96bf4b47fcad8,0x2270ae046869542461ca52),
    (0xcccccccccccccccccccccccccccccccc,0x1e0f07fffedecbe07e3527,0x4c0e015b96860bc01e0524),
    (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x5df6f83201b9beffa32fb7,0x14a3512201dabe93a22fa3),
    (0xff00ff00ff00ff00ff00ff00ff00ff00,0x6107003c3f9d1f1f84d06f,0x412562203d19151f04d00f),
    (0xffff0000ffff0000ffff0000ffff0000,0x7e07ffc00e3467df88f758,0x2ac1e7a2cab462de88b458),
    (0xffffffff00000000ffffffff00000000,0x7ff800003125794bd1fdc8,0x51c0840131256949d171c8)
  ]
def h0Steps : List (Nat × Nat × Nat) :=
  [
    (0,0,1),(3,6,0),(3,6,1),(3,6,2),(0,9,0),(2,9,0),(3,9,0),(0,9,1),(2,9,1),(3,9,1),
    (0,9,4),(3,16,9),(1,16,0),(2,16,0),(1,16,1),(2,16,1),(3,16,4),(1,9,4),(1,0,1),(0,0,3),
    (1,0,3),(2,0,3),(3,0,3),(0,0,4),(1,0,4),(2,0,4),(3,0,4),(0,1,3),(1,1,3),(2,1,3),
    (3,1,3),(0,1,4),(1,1,4),(2,1,4),(3,1,4),(0,3,4),(1,3,4),(2,3,4),(3,3,4),(0,3,23),
    (0,23,5),(1,17,0),(2,17,0),(1,17,1),(2,17,1),(3,16,2),(0,0,2),(0,1,2),(0,2,3),(2,2,3),
    (0,2,4),(2,2,4),(0,0,56),(2,0,56),(0,1,56),(2,1,56),(0,56,3),(1,56,3),(2,56,3),(3,56,3),
    (1,6,3),(3,6,3),(1,6,4),(3,6,4),(0,69,0),(3,69,0),(0,69,1),(3,69,1),(3,51,0),(3,51,1),
    (3,6,5),(1,6,56),(1,57,6),(1,11,1),(2,79,24),(0,79,2),(0,79,4),(3,79,4),(0,24,2),(0,24,3),
    (3,24,3),(0,24,4),(1,24,4),(2,24,4),(3,24,4),(0,11,3),(1,11,3),(2,11,3),(3,11,3),(1,11,4),
    (3,11,4),(1,96,1),(3,96,2),(1,0,84),(1,1,84),(0,84,3),(3,84,3),(0,84,4),(1,84,4),(2,84,4),
    (3,84,4),(2,11,87),(1,0,87),(1,1,87),(3,87,2),(0,87,3),(3,87,3),(1,28,1),(3,0,113),(0,113,2),
    (3,113,2),(0,113,4),(3,113,4),(1,24,56),(2,24,56),(3,24,56),(1,57,113),(1,57,24),(3,57,24),(3,28,24),
    (3,28,2),(1,126,0),(0,126,24),(3,126,3),(0,126,4),(1,130,0),(3,130,24),(1,132,1),(3,130,2),(3,130,3),
    (0,28,4),(3,28,4),(1,0,137),(3,0,137),(1,137,1),(0,137,24),(3,137,24),(1,142,1),(1,134,0),(2,134,0),
    (1,134,1),(2,134,1),(1,28,87),(0,3,148),(1,57,28),(1,57,87),(1,28,56),(2,150,1),(3,150,24),(0,124,3),
    (3,124,3),(3,1,30),(1,157,0),(0,157,2),(3,157,2),(1,110,0),(1,110,1),(2,110,1),(0,2,30),(1,1,164),
    (0,30,5),(1,90,1),(3,90,2),(0,24,164),(3,0,167),(0,167,2),(3,167,2),(0,167,4),(3,32,24),(3,32,2),
    (1,175,1),(0,175,24),(3,175,4),(1,32,3),(3,32,3),(2,32,84),(1,14,0),(0,182,2),(0,182,4),(3,182,4),
    (0,14,3),(3,14,3),(1,14,4),(3,14,4),(1,0,189),(0,189,24),(3,189,2),(0,170,2),(3,170,2),(0,2,38),
    (1,0,195),(0,3,38),(1,1,197),(3,1,197),(3,3,38),(0,24,195),(0,24,197),(1,24,197),(0,158,2),(3,158,2),
    (0,158,4),(3,40,2),(1,0,207),(0,207,24),(3,207,4),(3,40,3),(2,40,84),(3,80,4),(0,80,5),(1,0,103),
    (1,1,103),(1,106,0),(1,106,1),(1,0,54),(1,1,219),(3,1,219),(0,84,219),(1,84,219),(0,219,4),(2,219,4),
    (3,219,4),(1,1,54),(3,54,4),(1,84,56),(1,0,41),(1,84,41),(1,1,231),(3,1,231),(0,2,231),(0,3,231),
    (0,231,5),(2,84,41),(2,2,41),(3,101,24),(3,102,2),(0,216,4),(1,0,85),(1,1,85),(1,86,103),(3,86,4),
    (2,24,41),(1,43,0),(1,43,1),(1,43,24),(3,43,24),(3,43,2),(3,103,104),(0,252,2),(3,252,2),(0,104,5),
    (3,105,2),(1,0,256),(3,0,256),(1,1,256),(3,1,256),(1,89,106),(0,245,2),(3,245,2),(1,43,84),(3,43,84),
    (3,0,251),(3,1,251),(1,228,0),(1,228,1),(2,228,1),(3,228,24),(1,43,56),(3,237,2),(3,265,2),(1,121,0),
    (1,121,1),(1,80,41),(1,86,87),(1,57,86),(3,1,230),(0,87,230),(1,87,230),(0,2,230),(2,2,230),(2,238,1),
    (2,261,87),(0,3,88),(0,88,5),(3,239,4),(1,89,239),(0,2,219),(3,0,220),(0,220,4),(0,220,5),(3,228,2),
    (3,0,20),(0,20,3),(2,275,1),(0,275,56),(0,119,5),(1,1,300),(3,1,300),(1,0,62),(1,1,303),(3,1,303),
    (0,56,303),(1,1,62),(3,0,307),(0,56,307),(0,2,307),(0,307,4),(0,304,5),(3,238,4),(0,230,4),(3,0,203),
    (0,203,5),(3,0,123),(3,1,123),(3,0,249),(3,1,249),(0,81,4),(3,81,4),(3,321,2),(3,322,2),(1,7,54),
    (1,7,56),(0,326,5),(0,327,3),(1,1,328),(3,327,3),(0,329,3),(1,330,1),(1,7,41),(1,57,7),(1,43,7),
    (3,183,4),(0,183,5),(3,299,1),(3,299,2),(3,336,2),(1,8,56),(1,57,8),(0,100,3),(2,100,4),(3,39,100),
    (3,39,2),(3,39,5),(3,343,4),(1,348,0),(2,348,0),(2,100,41),(3,43,100),(1,52,3),(3,129,38),(0,354,2),
    (3,354,2),(2,178,33),(3,33,2),(3,33,4),(3,33,5),(2,360,178),(1,361,4),(2,361,4),(0,360,0),(1,360,0),
    (2,360,0),(3,360,0),(0,360,2),(3,360,2),(0,360,4),(3,360,4),(0,2,362),(1,52,33),(3,373,2),(0,373,4),
    (3,375,373),(0,375,2),(3,375,2),(1,375,3),(3,375,5),(2,380,373),(1,373,4),(3,375,382),(0,382,5),(3,376,2),
    (0,359,2),(3,359,2),(3,381,2),(3,381,362),(3,363,2),(0,370,2),(3,52,362),(1,363,52),(1,52,371),(3,371,2),
    (3,52,34),(0,396,2),(3,396,2),(0,114,4),(3,114,4),(0,2,34),(3,401,4),(0,34,4),(1,52,403),(0,404,5),
    (0,2,405),(2,2,405),(2,0,403),(2,2,403),(1,35,52),(3,410,2),(1,410,41),(3,35,2),(3,35,4),(1,0,414),
    (3,0,414),(0,2,414),(2,2,414),(1,52,41),(1,52,37),(3,52,38),(1,52,197),(1,200,52),(1,39,52),(1,40,52),
    (0,232,5),(3,52,42),(2,427,0),(0,427,2),(3,427,2),(0,2,42),(1,0,431),(1,43,52),(0,433,2),(1,44,52),
    (0,435,2),(3,13,79),(3,15,5),(3,91,92),(0,2,92),(3,291,4),(3,94,2),(0,18,5),(0,1,443),(2,1,443),
    (0,443,3),(3,443,3),(0,443,4),(3,443,4),(3,19,5),(3,19,95),(3,1,95),(0,2,95),(0,3,95),(3,3,95),
    (1,452,11),(1,11,454),(1,455,11),(3,48,5),(2,360,96),(2,2,314),(3,12,4),(1,14,41),(1,11,33),(3,464,5),
    (3,465,2),(3,11,362),(1,363,11),(1,11,371),(3,11,34),(1,11,403),(1,35,11),(1,411,0),(3,413,4),(1,11,37),
    (3,11,38),(1,39,11),(0,456,2),(3,11,42),(1,43,11),(0,248,2),(0,243,2),(3,482,2),(0,482,4),(3,482,4),
    (3,484,2),(0,243,4),(2,243,4),(3,243,4),(3,486,243),(1,489,1),(0,442,4),(3,492,2),(3,25,4),(1,14,25),
    (3,25,38),(1,40,25),(1,25,56),(1,57,25),(3,314,30),(3,441,2),(3,56,26),(3,57,26),(0,440,4),(3,504,2),
    (3,504,4),(3,27,4),(1,27,56),(1,57,27),(3,116,3),(3,137,30),(1,511,3),(0,140,2),(1,147,137),(0,514,5),
    (1,14,28),(1,21,28),(3,56,34),(3,57,34),(3,28,38),(1,40,28),(0,521,3),(1,28,207),(3,28,20),(3,202,2),
    (2,109,54),(2,98,33),(2,360,98),(1,14,32),(1,32,54),(1,29,53),(0,531,4),(1,14,29),(3,29,463),(1,29,33),
    (0,535,2),(3,536,4),(3,536,5),(2,538,535),(3,539,4),(1,368,29),(1,0,541),(3,368,0),(3,368,4),(3,29,34),
    (1,35,29),(1,29,54),(3,53,30),(3,14,30),(2,242,4),(3,33,30),(0,551,5),(3,360,30),(0,34,30),(3,35,30),
    (3,40,30),(1,40,54),(3,54,30),(2,227,4),(0,227,30),(1,31,53),(2,561,4),(1,31,14),(1,31,33),(3,31,34),
    (1,31,35),(2,566,4),(1,31,54),(3,72,167),(3,73,5),(1,175,33),(3,571,5),(3,175,198),(3,136,2),(3,136,179),
    (1,32,53),(2,529,0),(1,32,33),(3,578,5),(3,579,4),(1,368,32),(3,32,34),(1,35,32),(3,32,38),(3,54,38),
    (3,10,182),(3,21,188),(0,188,5),(3,50,3),(1,43,14),(3,377,242),(3,377,5),(3,378,242),(0,349,5),(0,542,2),
    (1,364,391),(1,364,56),(2,360,56),(1,366,56),(1,368,367),(3,367,2),(1,368,371),(1,33,56),(3,33,18),(1,33,443),
    (1,59,33),(1,57,33),(0,223,5),(0,608,4),(3,609,4),(0,282,5),(1,128,41),(0,612,5),(2,125,56),(1,35,56),
    (1,57,35),(0,219,38),(0,196,5),(0,257,5),(3,70,158),(3,199,2),(1,40,443),(3,40,443),(0,127,4),(1,0,313),
    (3,58,5),(3,58,18),(2,301,3),(1,1,448),(1,449,1),(1,443,41),(2,443,41),(2,18,41),(3,21,18),(0,634,5),
    (3,62,18),(0,636,5),(3,444,3),(2,133,41),(3,60,20),(3,61,5),(3,62,63),(0,432,5)
  ]
def h0W : BT Decor := buildWiresBT 10 h0Base h0Steps
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0BaseOk : ∀ x ∈ h0Base, faithful h0Pos h0Neg x ∧ x.1 < 2^128 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0WOk : btAll (fun x => faithful h0Pos h0Neg x ∧ x.1 < 2^128) h0W := by
  exact buildWiresBT_faithful h0BaseOk
def h0Autos : BT (List (Nat × Nat)) := btOfList 1 [[]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Pairs : goodPairs h0G h0Pos h0Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw h0G = h0G) h0Autos := btAll_ofList (autos_of (by decide +kernel))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice0 : Slice h0R h0G (subcubeFast 0 1) 6 := slice_fast_direct (zDead := 0) (by decide +kernel) h53Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice2 : Slice h0R h0G (subcubeFast 0 4) 9 := slice_fast_direct (zDead := 0) (by decide +kernel) h48Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice4 : Slice h0R h0G (subcubeFast 0 9) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h46Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice7 : Slice h0R h0G (subcubeFast 0 20) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h43Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice9 : Slice h0R h0G (subcubeFast 0 32) 10 := slice_fast_direct (zDead := 0) (by decide +kernel) h41Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice10 : Slice h0R h0G (subcubeFast 0 34) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h40Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice11 : Slice h0R h0G (subcubeFast 0 36) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h39Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice12 : Slice h0R h0G (subcubeFast 0 40) 7 := slice_fast_direct (zDead := 0) (by decide +kernel) h38Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice13 : Slice h0R h0G (subcubeFast 0 48) 7 := slice_fast_direct (zDead := 0) (by decide +kernel) h37Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice16 : Slice h0R h0G (subcubeFast 1 4) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h34Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice19 : Slice h0R h0G (subcubeFast 1 20) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h31Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice20 : Slice h0R h0G (subcubeFast 1 32) 7 := slice_fast_direct (zDead := 0) (by decide +kernel) h30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice21 : Slice h0R h0G (subcubeFast 1 34) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice22 : Slice h0R h0G (subcubeFast 1 36) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice23 : Slice h0R h0G (subcubeFast 2 0) 8 := slice_fast_direct (zDead := 0) (by decide +kernel) h27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice24 : Slice h0R h0G (subcubeFast 2 1) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice25 : Slice h0R h0G (subcubeFast 2 4) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice26 : Slice h0R h0G (subcubeFast 2 8) 7 := slice_fast_direct (zDead := 0) (by decide +kernel) h23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice27 : Slice h0R h0G (subcubeFast 2 12) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h22Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice28 : Slice h0R h0G (subcubeFast 2 16) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice29 : Slice h0R h0G (subcubeFast 2 32) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice30 : Slice h0R h0G (subcubeFast 2 48) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice35 : Slice h0R h0G (subcubeFast 4 32) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice36 : Slice h0R h0G (subcubeFast 4 40) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice37 : Slice h0R h0G (subcubeFast 4 48) 4 := slice_fast_direct (zDead := 0) (by decide +kernel) h10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice38 : Slice h0R h0G (subcubeFast 8 0) 8 := slice_fast_direct (zDead := 0) (by decide +kernel) h7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice39 : Slice h0R h0G (subcubeFast 8 4) 6 := slice_fast_direct (zDead := 0) (by decide +kernel) h6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice40 : Slice h0R h0G (subcubeFast 16 0) 6 := slice_fast_direct (zDead := 0) (by decide +kernel) h5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0Slice41 : Slice h0R h0G (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (by decide +kernel) h4Bound
def h0SliceList : List (Option (Nat × Nat)) :=
  [
    some (subcubeFast 0 1,6),none,some (subcubeFast 0 4,9),none,
    some (subcubeFast 0 9,5),none,none,some (subcubeFast 0 20,5),
    none,some (subcubeFast 0 32,10),some (subcubeFast 0 34,5),some (subcubeFast 0 36,5),
    some (subcubeFast 0 40,7),some (subcubeFast 0 48,7),none,none,
    some (subcubeFast 1 4,5),none,none,some (subcubeFast 1 20,4),
    some (subcubeFast 1 32,7),some (subcubeFast 1 34,4),some (subcubeFast 1 36,4),some (subcubeFast 2 0,8),
    some (subcubeFast 2 1,5),some (subcubeFast 2 4,5),some (subcubeFast 2 8,7),some (subcubeFast 2 12,4),
    some (subcubeFast 2 16,5),some (subcubeFast 2 32,5),some (subcubeFast 2 48,4),none,
    none,none,none,some (subcubeFast 4 32,5),
    some (subcubeFast 4 40,4),some (subcubeFast 4 48,4),some (subcubeFast 8 0,8),some (subcubeFast 8 4,6),
    some (subcubeFast 16 0,6),some (subcubeFast 16 8,5),none,none
  ]
def h0Slices : BT (Option (Nat × Nat)) := btOfList 6 h0SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma h0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice h0R h0G p.1 p.2) h0Slices :=
  btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice h0R h0G p.1 p.2) (
    forall_cons (fun _ h => by cases h; exact h0Slice0) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h; exact h0Slice2) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h; exact h0Slice4) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h; exact h0Slice7) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h; exact h0Slice9) (
    forall_cons (fun _ h => by cases h; exact h0Slice10) (
    forall_cons (fun _ h => by cases h; exact h0Slice11) (
    forall_cons (fun _ h => by cases h; exact h0Slice12) (
    forall_cons (fun _ h => by cases h; exact h0Slice13) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h; exact h0Slice16) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h; exact h0Slice19) (
    forall_cons (fun _ h => by cases h; exact h0Slice20) (
    forall_cons (fun _ h => by cases h; exact h0Slice21) (
    forall_cons (fun _ h => by cases h; exact h0Slice22) (
    forall_cons (fun _ h => by cases h; exact h0Slice23) (
    forall_cons (fun _ h => by cases h; exact h0Slice24) (
    forall_cons (fun _ h => by cases h; exact h0Slice25) (
    forall_cons (fun _ h => by cases h; exact h0Slice26) (
    forall_cons (fun _ h => by cases h; exact h0Slice27) (
    forall_cons (fun _ h => by cases h; exact h0Slice28) (
    forall_cons (fun _ h => by cases h; exact h0Slice29) (
    forall_cons (fun _ h => by cases h; exact h0Slice30) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h; exact h0Slice35) (
    forall_cons (fun _ h => by cases h; exact h0Slice36) (
    forall_cons (fun _ h => by cases h; exact h0Slice37) (
    forall_cons (fun _ h => by cases h; exact h0Slice38) (
    forall_cons (fun _ h => by cases h; exact h0Slice39) (
    forall_cons (fun _ h => by cases h; exact h0Slice40) (
    forall_cons (fun _ h => by cases h; exact h0Slice41) (
    forall_cons (fun _ h => by cases h) (
    forall_cons (fun _ h => by cases h) (
      (fun _ h => by cases h))))))))))))))))))))))))))))))))))))))))))))))
def unpackIDs (fuel : Nat) (w : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | n + 1 => if w == 0 then [] else ((w &&& 1023) - 1) :: unpackIDs n (w >>> 10)
def nd (w p : Nat) : NodeSpec := (unpackIDs 12 w, unpackIDs 100 p, [0])
def poolAt (spec : PoolSpec) : Option BoundPool :=
  match btGet none h0Slices spec.1 with
  | none => none
  | some (dom, lb) =>
    materialize h0R (spec.2.map fun (d,a,b) => (d,(btGet (0,0,0) h0W a).1,(btGet (0,0,0) h0W b).1)) dom lb
def certPoolSpecs : BT PoolSpec :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (23,[])) 
  (.leaf (2,[(2,0,4),(1,1,3),(3,31,34)]))) (.node 
  (.leaf (20,[(0,3,4)])) .empty)) (.node (.node 
  (.leaf (20,[(0,2,24),(2,4,84)])) 
  (.leaf (2,[(1,1,3),(0,34,4),(1,0,403)]))) (.node 
  (.leaf (13,[(3,0,3),(1,28,1)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(3,0,1),(1,1,11)])) 
  (.leaf (9,[(0,1,2),(1,0,53),(0,99,4)]))) (.node 
  (.leaf (20,[(0,1,3),(3,360,4)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,2),(0,24,4),(0,2,4)])) 
  (.leaf (2,[(1,1,54),(3,0,227)]))) (.node 
  (.leaf (20,[(0,1,3),(3,33,2)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(2,2,24),(1,0,80)])) 
  (.leaf (9,[(3,0,4),(0,1,2)]))) (.node 
  (.leaf (9,[(2,0,1),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,3),(3,28,4)])) 
  (.leaf (9,[(0,1,4)]))) (.node 
  (.leaf (9,[(3,0,3),(1,1,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,2),(3,1,2)])) 
  (.leaf (9,[(0,1,3),(3,33,4)]))) (.node 
  (.leaf (9,[(3,0,2),(3,1,4)])) .empty)) (.node (.node 
  (.leaf (13,[(1,0,1),(3,87,3)])) 
  (.leaf (2,[(1,57,1)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3),(3,33,5),(3,360,30)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (2,[(1,0,1),(1,1,11)])) 
  (.leaf (9,[(3,0,4),(3,32,1)]))) (.node 
  (.leaf (9,[(2,0,1),(3,7,4),(0,2,3)])) .empty)) (.node (.node 
  (.leaf (12,[])) 
  (.leaf (2,[(2,1,3)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,4),(3,137,2)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(0,5,183)])) 
  (.leaf (2,[(0,1,3),(1,0,33)]))) (.node 
  (.leaf (20,[(3,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(0,2,3)])) 
  (.leaf (9,[(0,2,4),(1,0,56),(0,3,4)]))) (.node 
  (.leaf (9,[(0,0,4),(0,3,4),(1,0,41)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(2,2,24)])) 
  (.leaf (9,[(3,0,4),(2,1,3),(3,35,32)]))) (.node 
  (.leaf (9,[(0,0,2),(3,52,3),(0,1,4)])) .empty)) (.node (.node 
  (.leaf (2,[(3,1,4)])) 
  (.leaf (9,[(3,1,4),(3,40,2)]))) (.node 
  (.leaf (9,[(0,0,4),(1,29,1),(0,1,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,2),(0,4,11),(0,4,450)])) 
  (.leaf (26,[(0,360,4),(1,360,4)]))) (.node 
  (.leaf (9,[(1,0,3),(1,0,4),(0,26,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,4)])) 
  (.leaf (2,[(3,3,4)]))) (.node 
  (.leaf (2,[(1,0,4),(3,1,4)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (2,[(0,0,1),(2,3,6)])) 
  (.leaf (9,[(3,0,4),(0,32,1),(3,32,2)]))) (.node 
  (.leaf (9,[(1,0,1),(0,3,4),(2,24,41)])) .empty)) (.node (.node 
  (.leaf (38,[(0,2,4)])) 
  (.leaf (23,[(0,34,4),(2,2,403)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,4),(1,0,4),(3,137,30)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(0,4,183)])) 
  (.leaf (9,[(3,1,2),(3,14,4)]))) (.node 
  (.leaf (13,[(3,1,3)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(2,24,4)])) 
  (.leaf (9,[(0,2,4),(1,0,56)]))) (.node 
  (.leaf (9,[(0,0,4),(0,1,4),(1,0,37)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(3,1,2)])) 
  (.leaf (9,[(3,0,4),(0,1,3)]))) (.node 
  (.leaf (38,[(0,0,2),(1,52,1),(0,100,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(1,0,4),(0,24,4),(0,2,30)])) 
  (.leaf (9,[(2,1,4),(3,39,2),(1,0,346)]))) (.node 
  (.leaf (38,[(0,2,4),(1,1,56)])) .empty))) (.node (.node (.node 
  (.leaf (19,[])) 
  (.leaf (2,[(0,1,3),(3,33,5),(1,360,0)]))) (.node 
  (.leaf (39,[])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,24,4)])) 
  (.leaf (9,[(0,3,4),(1,1,41)]))) (.node 
  (.leaf (9,[(1,0,4),(1,1,3),(0,34,30)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (20,[(0,2,24)])) 
  (.leaf (9,[(3,0,4),(0,32,3),(1,136,0)]))) (.node 
  (.leaf (9,[(2,0,1),(0,2,4)])) .empty)) (.node (.node 
  (.leaf (26,[(2,2,4)])) 
  (.leaf (9,[(3,1,3),(2,2,4),(1,57,0)]))) (.node 
  (.leaf (9,[(3,0,3),(3,1,2)])) .empty))) (.node (.node (.node 
  (.leaf (29,[])) 
  (.leaf (2,[(0,1,3),(1,0,33),(2,242,4)]))) (.node 
  (.leaf (2,[(3,11,4)])) .empty)) (.node (.node 
  (.leaf (2,[(1,0,1),(0,24,4),(0,3,4)])) 
  (.leaf (2,[(1,1,56)]))) (.node 
  (.leaf (38,[(1,0,4),(3,1,30)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(2,0,1),(3,1,2)])) 
  (.leaf (2,[(3,0,4),(3,1,4)]))) (.node 
  (.leaf (9,[(0,0,2),(0,1,3),(3,33,4)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(0,24,2),(0,84,4)])) 
  (.leaf (2,[(3,1,4),(0,3,4)]))) (.node 
  (.leaf (2,[(0,0,4)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(0,4,5)])) 
  (.leaf (38,[(0,2,4),(1,0,56),(3,1,18)]))) (.node 
  (.leaf (9,[(1,0,3),(0,26,4),(1,0,314)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,4),(2,3,4)])) .empty) (.node 
  (.leaf (2,[(2,0,4),(3,31,3)])) .empty))))))) (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (9,[(0,0,1),(2,2,6)])) 
  (.leaf (2,[(2,0,4),(2,1,3)]))) (.node 
  (.leaf (13,[(1,0,1),(1,24,41)])) .empty)) (.node (.node 
  (.leaf (9,[(0,1,2),(2,4,53)])) 
  (.leaf (40,[(0,282,5)]))) (.node 
  (.leaf (20,[(3,28,2)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(1,0,2)])) 
  (.leaf (38,[(3,1,2),(1,14,0)]))) (.node 
  (.leaf (38,[(0,34,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,3),(0,24,4)])) 
  (.leaf (2,[(3,54,4)]))) (.node 
  (.leaf (2,[(0,0,4),(2,1,3),(1,35,29)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (23,[(0,2,24)])) 
  (.leaf (9,[(3,0,4),(3,1,2)]))) (.node 
  (.leaf (9,[(3,0,1),(3,8,2)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,3),(0,24,4)])) 
  (.leaf (2,[(1,1,4)]))) (.node 
  (.leaf (38,[(3,1,4),(3,40,2)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(0,0,1),(2,2,6),(0,1,9)])) 
  (.leaf (26,[(0,360,0),(3,364,4)]))) (.node 
  (.leaf (9,[(0,0,3),(1,25,1),(0,243,4)])) .empty)) (.node (.node 
  (.leaf (26,[(2,24,4),(0,2,4)])) 
  (.leaf (9,[(0,3,4),(1,0,41),(0,2,230)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (0,[])) 
  (.leaf (38,[(3,0,4),(3,32,2)]))) (.node 
  (.leaf (9,[(2,0,1),(0,2,3),(1,0,54)])) .empty)) (.node (.node 
  (.leaf (9,[(3,1,2),(1,0,1),(2,2,24)])) 
  (.leaf (9,[(3,1,3)]))) (.node 
  (.leaf (9,[(3,0,3),(3,1,2),(1,14,28)])) .empty))) (.node (.node (.node 
  (.leaf (28,[])) 
  (.leaf (20,[(0,1,3),(0,242,4)]))) (.node 
  (.leaf (2,[(0,11,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(2,2,4),(1,57,87)])) 
  (.leaf (23,[(0,2,4),(2,0,56)]))) (.node 
  (.leaf (2,[(1,0,4)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (13,[(1,0,1),(0,2,24)])) 
  (.leaf (9,[(3,0,4),(2,1,3)]))) (.node 
  (.leaf (23,[(0,0,2),(3,52,4)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,2),(0,2,4)])) 
  (.leaf (9,[(3,1,4),(0,2,3),(1,0,54)]))) (.node 
  (.leaf (13,[(1,29,1)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(2,2,24),(0,5,80)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(2,360,4)]))) (.node 
  (.leaf (2,[(1,0,3),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (23,[(0,2,4),(2,24,56),(0,3,4)])) .empty) (.node 
  (.leaf (2,[(2,0,4),(1,31,1)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (2,[(0,0,1),(2,5,6)])) 
  (.leaf (9,[(3,0,4),(1,32,1),(0,3,4)]))) (.node 
  (.leaf (9,[(1,0,1),(2,3,4),(3,43,24)])) .empty)) (.node (.node 
  (.leaf (2,[(0,3,4)])) 
  (.leaf (9,[(2,1,3),(1,35,0),(0,125,4)]))) (.node 
  (.leaf (13,[(3,0,3),(1,137,1)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(2,4,183)])) 
  (.leaf (26,[(1,0,41)]))) (.node 
  (.leaf (2,[(0,3,4),(1,52,41)])) .empty)) (.node (.node 
  (.leaf (20,[(0,24,4)])) 
  (.leaf (2,[(1,0,56),(0,18,5),(1,1,443),(0,301,3)]))) (.node 
  (.leaf (9,[(0,0,4),(2,2,3)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (7,[])) 
  (.leaf (9,[(3,0,4),(1,1,3),(0,32,34)]))) (.node 
  (.leaf (9,[(0,0,2),(1,52,1),(0,3,4),(2,100,41)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,4),(3,32,2),(0,24,4)])) 
  (.leaf (9,[(3,1,4),(1,40,0),(0,2,3)]))) (.node 
  (.leaf (9,[(3,0,3),(2,2,4),(1,57,28)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(2,2,24),(0,4,80)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(3,360,0)]))) (.node 
  (.leaf (9,[(0,0,3),(0,2,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,3)])) 
  (.leaf (2,[(2,3,4),(1,43,1)]))) (.node 
  (.leaf (9,[(1,0,4),(3,1,3)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1)])) 
  (.leaf (9,[(3,0,4),(3,32,3)]))) (.node 
  (.leaf (9,[(2,0,1),(2,2,4)])) .empty)) (.node (.node 
  (.leaf (13,[(1,0,1)])) 
  (.leaf (9,[(0,1,4),(1,0,37)]))) (.node 
  (.leaf (38,[(2,2,4),(0,34,4)])) .empty))) (.node (.node (.node 
  (.leaf (20,[(0,3,100)])) 
  (.leaf (9,[(0,1,3),(1,0,33),(0,2,4)]))) (.node 
  (.leaf (9,[(3,0,2),(0,1,3)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(0,3,4),(2,2,41)])) 
  (.leaf (9,[(0,2,4),(0,3,4)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3),(3,33,30),(0,551,5)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (25,[])) 
  (.leaf (9,[(3,0,4),(0,2,3),(2,32,54)]))) (.node 
  (.leaf (12,[(1,360,4)])) .empty)) (.node (.node 
  (.leaf (13,[(1,0,1),(3,24,3)])) 
  (.leaf (9,[(0,2,3),(1,0,54),(0,219,4)]))) (.node 
  (.leaf (38,[(0,0,4),(3,29,2)])) .empty))) (.node (.node (.node 
  (.leaf (30,[])) 
  (.leaf (2,[(1,1,3)]))) (.node 
  (.leaf (2,[(3,0,3),(1,28,1),(0,113,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(2,2,4)])) .empty) (.node 
  (.leaf (12,[(2,0,4),(1,31,33)])) .empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (9,[(0,0,1)])) 
  (.leaf (2,[(2,0,4),(1,1,3),(0,34,4)]))) (.node 
  (.leaf (9,[(1,0,1),(0,3,4),(1,0,41)])) .empty)) (.node (.node 
  (.leaf (26,[(0,5,99)])) 
  (.leaf (9,[(1,1,3),(0,34,4),(1,0,403)]))) (.node 
  (.leaf (26,[(3,28,2),(0,126,4)])) .empty))) (.node (.node (.node 
  (.leaf (38,[(3,0,1)])) 
  (.leaf (2,[(3,53,4)]))) (.node 
  (.leaf (38,[(3,360,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,2),(0,2,3)])) 
  (.leaf (9,[(0,2,3),(1,1,54)]))) (.node 
  (.leaf (20,[(0,1,3),(0,360,2)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (20,[(0,2,24),(2,2,24)])) 
  (.leaf (9,[(3,0,4),(3,1,2),(1,14,32)]))) (.node 
  (.leaf (9,[(2,0,1),(0,3,4),(2,2,41)])) .empty)) (.node (.node 
  (.leaf (20,[(0,24,4),(1,28,87)])) 
  (.leaf (9,[(0,1,4),(3,37,2)]))) (.node 
  (.leaf (2,[(3,0,3),(3,1,4),(1,40,28)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(3,0,2),(2,0,9)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(0,360,0)]))) (.node 
  (.leaf (2,[(0,0,3),(1,25,1)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(2,24,4)])) 
  (.leaf (2,[(0,3,4),(1,0,41),(3,1,230)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3),(3,33,5)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (20,[(1,1,11),(0,2,24)])) 
  (.leaf (9,[(3,0,4),(3,32,2)]))) (.node 
  (.leaf (9,[(2,0,1),(0,2,3),(1,7,54)])) .empty)) (.node (.node 
  (.leaf (23,[(2,0,9)])) 
  (.leaf (2,[(2,1,3),(3,35,4)]))) (.node 
  (.leaf (9,[(3,0,3)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(0,4,183),(2,2,299)])) 
  (.leaf (9,[(0,1,3),(1,0,33),(0,242,2)]))) (.node 
  (.leaf (9,[(3,0,2),(1,11,1),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(0,2,4)])) 
  (.leaf (9,[(0,2,4),(1,0,56),(1,1,443)]))) (.node 
  (.leaf (13,[(1,44,0),(3,29,138)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (2,[(1,0,1),(0,4,84)])) 
  (.leaf (9,[(3,0,4),(2,1,3),(3,35,4)]))) (.node 
  (.leaf (38,[(3,1,4)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,2),(0,84,4)])) 
  (.leaf (9,[(3,1,4)]))) (.node 
  (.leaf (9,[(0,0,4),(1,29,1),(0,2,3)])) .empty))) (.node (.node (.node 
  (.leaf (41,[])) 
  (.leaf (2,[(0,1,3),(3,33,5),(1,360,4)]))) (.node 
  (.leaf (9,[(1,0,3),(3,0,4),(0,26,4)])) .empty)) (.node (.node 
  (.leaf (23,[(0,2,4),(2,24,56)])) .empty) (.node 
  (.leaf (26,[(1,0,4),(0,227,30)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (2,[(0,0,1),(2,4,6)])) 
  (.leaf (9,[(3,0,4),(1,32,1),(0,2,3)]))) (.node 
  (.leaf (9,[(1,0,1),(0,3,4),(2,2,41)])) .empty)) (.node (.node 
  (.leaf (38,[(0,2,5)])) 
  (.leaf (20,[(2,1,3),(0,125,4)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,4),(3,0,4)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(0,4,183)])) 
  (.leaf (9,[(3,1,2),(0,3,4),(1,14,41)]))) (.node 
  (.leaf (9,[(0,0,2),(0,1,4)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(0,2,4),(2,24,56)])) 
  (.leaf (2,[(1,0,56),(0,18,5),(1,1,443)]))) (.node 
  (.leaf (9,[(0,0,4),(0,2,3)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,24),(2,2,24)])) 
  (.leaf (9,[(3,0,4),(0,1,3),(3,33,4)]))) (.node 
  (.leaf (9,[(0,0,2),(1,52,1),(0,100,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(1,0,4),(0,2,30)])) 
  (.leaf (2,[(2,1,4),(3,39,5)]))) (.node 
  (.leaf (26,[(2,2,4),(1,57,28)])) .empty))) (.node (.node (.node 
  (.leaf (22,[])) 
  (.leaf (26,[(2,360,0)]))) (.node 
  (.leaf (26,[(3,25,4)])) .empty)) (.node (.node 
  (.leaf (20,[(0,2,3)])) 
  (.leaf (2,[(1,3,4)]))) (.node 
  (.leaf (2,[(1,0,4),(1,1,3),(0,30,5)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (38,[(1,0,1)])) 
  (.leaf (9,[(3,0,4),(2,32,3),(1,139,0)]))) (.node 
  (.leaf (9,[(2,0,1),(0,2,4),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(0,0,1),(0,2,4),(1,6,56)])) 
  (.leaf (2,[(0,1,4),(1,0,37)]))) (.node 
  (.leaf (2,[(3,0,3),(1,1,3)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(0,2,24)])) 
  (.leaf (38,[(0,2,4),(1,0,56)]))) (.node 
  (.leaf (9,[(3,0,2),(3,0,3),(3,28,4)])) .empty)) (.node (.node 
  (.leaf (2,[(1,0,1),(0,24,4),(0,3,4),(1,0,41)])) 
  (.leaf (9,[(0,2,4),(1,1,56),(0,3,4)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3),(3,33,4)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (26,[(2,2,24),(1,0,80)])) 
  (.leaf (9,[(3,0,4),(3,1,4),(0,2,3)]))) (.node 
  (.leaf (12,[(0,360,4),(1,360,4)])) .empty)) (.node (.node 
  (.leaf (13,[(1,0,1),(0,24,3)])) 
  (.leaf (2,[(1,0,54)]))) (.node 
  (.leaf (2,[(0,0,4),(0,1,3)])) .empty))) (.node (.node (.node 
  (.leaf (38,[(0,4,5)])) 
  (.leaf (9,[(0,1,3),(0,2,4)]))) (.node 
  (.leaf (2,[(2,0,3)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(2,2,4),(3,57,24)])) .empty) (.node 
  (.leaf (38,[(2,0,4)])) .empty))))))) (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (20,[])) 
  (.leaf (9,[(3,0,4),(0,32,1),(1,72,0)]))) (.node 
  (.leaf (20,[(0,3,4),(2,24,41)])) .empty)) (.node (.node 
  (.leaf (2,[(0,0,1),(0,0,9),(2,3,10)])) 
  (.leaf (12,[(1,0,403)]))) (.node 
  (.leaf (20,[(3,28,4)])) .empty))) (.node (.node (.node 
  (.leaf (26,[])) 
  (.leaf (2,[(0,14,4)]))) (.node 
  (.leaf (38,[(3,35,4)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(2,24,4),(3,89,2)])) 
  (.leaf (2,[(1,0,56)]))) (.node 
  (.leaf (2,[(0,0,4),(2,1,3)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (10,[])) 
  (.leaf (9,[(3,0,4),(0,1,3),(2,32,33)]))) (.node 
  (.leaf (9,[(3,0,1),(3,0,4),(3,32,2)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(2,2,4),(3,57,24)])) 
  (.leaf (2,[(1,1,4),(0,3,38)]))) (.node 
  (.leaf (9,[(3,0,3),(0,2,4),(1,28,56)])) .empty))) (.node (.node (.node 
  (.leaf (20,[(2,1,9)])) 
  (.leaf (20,[(0,1,3),(3,360,2)]))) (.node 
  (.leaf (9,[(0,0,3),(1,25,1),(2,2,4),(3,57,243)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(2,24,4),(0,3,4)])) 
  (.leaf (2,[(0,3,4),(1,1,41),(3,0,198)]))) (.node 
  (.leaf (9,[(1,0,4),(1,1,3)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (23,[(3,0,2),(0,2,24)])) 
  (.leaf (9,[(3,0,4),(0,32,3)]))) (.node 
  (.leaf (26,[(0,2,4),(1,7,56),(0,326,5)])) .empty)) (.node (.node 
  (.leaf (9,[(0,0,1),(3,6,3),(0,2,4)])) 
  (.leaf (26,[(0,2,4),(1,0,56),(0,18,5)]))) (.node 
  (.leaf (38,[(3,1,2),(3,14,4)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(0,5,183),(2,2,337)])) 
  (.leaf (9,[(0,1,3),(1,0,33),(0,242,4)]))) (.node 
  (.leaf (9,[(3,0,2),(3,11,4),(0,1,3)])) .empty)) (.node (.node 
  (.leaf (26,[(0,24,4),(2,2,4)])) 
  (.leaf (26,[(0,2,4),(2,0,56)]))) (.node 
  (.leaf (26,[(1,0,4),(0,30,5)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (2,[(2,0,1)])) 
  (.leaf (2,[(3,0,4),(3,1,3)]))) (.node 
  (.leaf (38,[(0,0,2)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,2),(0,3,4),(1,84,41),(0,231,5)])) 
  (.leaf (9,[(3,1,4),(0,2,4),(1,0,56)]))) (.node 
  (.leaf (9,[(0,0,4),(1,29,1),(0,3,4),(1,0,41)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(0,1,2)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(3,360,4)]))) (.node 
  (.leaf (20,[(0,26,4)])) .empty)) (.node (.node 
  (.leaf (13,[(1,0,1),(2,24,41)])) .empty) (.node 
  (.leaf (2,[(2,0,4)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (23,[(3,0,2)])) 
  (.leaf (9,[(3,0,4),(2,32,1),(3,32,2)]))) (.node 
  (.leaf (9,[(1,0,1),(2,3,4)])) .empty)) (.node (.node 
  (.leaf (24,[(0,3,5)])) 
  (.leaf (9,[(2,1,3),(3,35,2),(1,0,413)]))) (.node 
  (.leaf (38,[(1,137,1)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(2,4,183)])) 
  (.leaf (9,[(0,3,4),(1,0,41)]))) (.node 
  (.leaf (26,[(0,0,2),(1,52,41)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,4),(3,87,2)])) 
  (.leaf (4,[(3,1,443)]))) (.node 
  (.leaf (13,[(1,0,41),(3,29,230)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (16,[])) 
  (.leaf (9,[(3,0,4),(1,1,3)]))) (.node 
  (.leaf (2,[(1,52,3)])) .empty)) (.node (.node 
  (.leaf (26,[(0,24,4),(0,2,38)])) 
  (.leaf (2,[(3,1,4),(1,40,0)]))) (.node 
  (.leaf (9,[(3,0,3),(2,2,4)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(2,2,24),(0,4,80)])) 
  (.leaf (2,[(0,1,3),(3,33,5)]))) (.node 
  (.leaf (9,[(0,0,3),(2,2,4)])) .empty)) (.node (.node 
  (.leaf (20,[(0,2,3),(2,24,54)])) 
  (.leaf (13,[(1,44,0)]))) (.node 
  (.leaf (2,[(1,0,4),(3,1,3),(0,30,5)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(3,1,2)])) 
  (.leaf (9,[(3,0,4),(0,1,2),(1,32,53)]))) (.node 
  (.leaf (9,[(2,0,1),(2,2,4),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,3),(3,28,2)])) 
  (.leaf (9,[(0,1,4),(1,0,37),(0,2,4)]))) (.node 
  (.leaf (2,[(3,0,3),(1,1,3),(0,34,4)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(2,3,52)])) 
  (.leaf (9,[(0,1,3)]))) (.node 
  (.leaf (9,[(3,0,2),(3,1,3)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(2,3,4)])) 
  (.leaf (9,[(0,2,4),(0,3,4),(1,1,41)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3),(3,33,30)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (2,[(3,0,1)])) 
  (.leaf (9,[(3,0,4),(2,2,3)]))) (.node 
  (.leaf (12,[(2,360,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,2),(0,24,4)])) 
  (.leaf (9,[(0,2,3)]))) (.node 
  (.leaf (38,[(0,0,4)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(0,4,99)])) 
  (.leaf (9,[(1,1,3),(0,2,34),(1,0,401)]))) (.node 
  (.leaf (9,[(3,0,3),(1,28,1),(0,2,4)])) .empty)) (.node (.node 
  (.leaf (26,[(2,2,4),(2,24,41)])) .empty) (.node 
  (.leaf (2,[(2,0,4),(0,1,3),(3,33,5)])) .empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (2,[(0,0,1)])) 
  (.leaf (2,[(2,0,4),(1,1,3)]))) (.node 
  (.leaf (13,[(1,0,1),(1,0,41)])) .empty)) (.node (.node 
  (.leaf (23,[(0,5,99)])) 
  (.leaf (13,[(1,1,3),(1,0,403)]))) (.node 
  (.leaf (9,[(3,0,3),(1,28,1),(2,2,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,1),(3,0,2),(1,1,11)])) 
  (.leaf (9,[(0,1,2),(1,0,53)]))) (.node 
  (.leaf (12,[(3,360,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,2),(0,24,4),(0,2,4)])) 
  (.leaf (9,[(0,2,3),(1,1,54),(0,227,4)]))) (.node 
  (.leaf (2,[(0,0,4),(0,1,3),(3,33,5),(2,360,29)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (23,[(0,2,24),(2,2,24),(1,0,80)])) 
  (.leaf (9,[(3,0,4),(0,1,2),(3,53,4)]))) (.node 
  (.leaf (9,[(2,0,1),(0,3,4),(1,0,41)])) .empty)) (.node (.node 
  (.leaf (9,[(3,0,3),(3,28,4)])) 
  (.leaf (9,[(0,1,4),(3,37,2),(1,192,0)]))) (.node 
  (.leaf (26,[(1,40,28)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(3,0,2),(2,0,9)])) 
  (.leaf (2,[(0,1,3),(3,33,4)]))) (.node 
  (.leaf (9,[(3,0,2),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(2,24,4),(3,89,2)])) 
  (.leaf (2,[(0,3,4),(1,0,41)]))) (.node 
  (.leaf (4,[(3,33,5)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,2),(1,1,11)])) 
  (.leaf (2,[(3,0,4)]))) (.node 
  (.leaf (26,[(1,40,0)])) .empty)) (.node (.node 
  (.leaf (21,[])) 
  (.leaf (2,[(2,1,3),(0,3,4)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,4),(3,1,2)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(2,5,183)])) 
  (.leaf (38,[(0,242,2)]))) (.node 
  (.leaf (38,[(3,0,2),(1,11,1)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,4),(0,2,4)])) 
  (.leaf (9,[(0,2,4),(1,0,56),(3,1,18)]))) (.node 
  (.leaf (13,[(1,0,41)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (26,[(3,0,2)])) 
  (.leaf (2,[(3,0,4),(2,1,3),(3,35,32)]))) (.node 
  (.leaf (20,[(0,1,4)])) .empty)) (.node (.node 
  (.leaf (2,[(1,0,1),(3,1,4)])) 
  (.leaf (2,[(3,1,4),(3,40,3)]))) (.node 
  (.leaf (38,[(0,0,4),(1,29,1)])) .empty))) (.node (.node (.node 
  (.leaf (13,[(3,0,2)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(0,360,4)]))) (.node 
  (.leaf (9,[(1,0,3),(1,0,4),(0,26,4),(3,314,30)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,4),(2,24,56)])) .empty) (.node 
  (.leaf (2,[(1,0,4),(3,1,30)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (9,[(0,0,1),(2,3,6)])) 
  (.leaf (9,[(3,0,4),(1,32,1)]))) (.node 
  (.leaf (23,[(0,3,4),(2,24,41)])) .empty)) (.node (.node 
  (.leaf (9,[(0,2,4)])) 
  (.leaf (2,[(2,1,3),(1,35,0)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,4),(1,0,4)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(1,0,1),(1,0,80),(0,4,183)])) 
  (.leaf (2,[(3,14,4)]))) (.node 
  (.leaf (9,[(0,0,2),(0,1,4),(1,52,37)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,3)])) 
  (.leaf (2,[(1,0,56),(0,18,5)]))) (.node 
  (.leaf (9,[(0,0,4),(0,2,3),(1,29,54)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,24)])) 
  (.leaf (2,[(3,0,4),(0,1,3)]))) (.node 
  (.leaf (38,[(0,0,2),(1,52,1),(2,100,4)])) .empty)) (.node (.node 
  (.leaf (40,[(0,30,5)])) 
  (.leaf (2,[(2,1,4)]))) (.node 
  (.leaf (2,[(3,0,3),(3,3,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(0,0,1),(2,2,6),(2,1,9)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(2,360,0)]))) (.node 
  (.leaf (2,[(0,0,3)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,24,4),(0,2,3)])) 
  (.leaf (9,[(0,3,4),(2,2,41)]))) (.node 
  (.leaf (2,[(1,0,4),(1,1,3),(0,34,30)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (38,[(3,0,2)])) 
  (.leaf (9,[(3,0,4),(1,32,3)]))) (.node 
  (.leaf (38,[(2,0,1),(0,2,4)])) .empty)) (.node (.node 
  (.leaf (20,[(0,2,4)])) 
  (.leaf (9,[(3,1,3),(2,2,4)]))) (.node 
  (.leaf (38,[(0,2,4),(0,34,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(0,0,2)])) 
  (.leaf (9,[(0,1,3),(1,0,33)]))) (.node 
  (.leaf (13,[(1,0,3)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(0,3,4),(1,0,41)])) 
  (.leaf (9,[(0,2,4),(1,1,56)]))) (.node 
  (.leaf (38,[(1,0,4),(0,30,5)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (23,[(2,2,24),(1,0,80)])) 
  (.leaf (9,[(3,0,4),(3,1,4)]))) (.node 
  (.leaf (20,[(0,1,3),(0,360,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,2),(3,84,4)])) 
  (.leaf (9,[(3,1,4),(0,3,4),(1,0,41)]))) (.node 
  (.leaf (23,[(0,0,4),(3,29,2)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(0,4,5)])) 
  (.leaf (38,[(0,2,4),(1,0,56),(0,18,5)]))) (.node 
  (.leaf (26,[(2,2,314)])) .empty)) (.node (.node 
  (.leaf (26,[(2,2,4),(3,57,24)])) .empty) (.node 
  (.leaf (12,[(2,0,4)])) .empty))))))) (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (38,[])) 
  (.leaf (2,[(2,0,4),(3,1,3)]))) (.node 
  (.leaf (2,[(1,0,1),(0,3,4),(1,24,41),(0,203,5)])) .empty)) (.node (.node 
  (.leaf (2,[(0,0,1),(0,0,9)])) 
  (.leaf (2,[(1,1,3),(0,34,4),(1,0,403),(0,282,5)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,4),(1,0,137)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(1,0,2)])) 
  (.leaf (9,[(3,1,2),(1,14,0),(0,3,4)]))) (.node 
  (.leaf (20,[(2,1,3)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(0,24,4),(3,87,2)])) 
  (.leaf (9,[(2,2,3),(1,55,0),(0,127,4)]))) (.node 
  (.leaf (9,[(0,0,4),(2,1,3)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(3,1,2),(1,0,1),(0,2,24)])) 
  (.leaf (9,[(3,0,4),(0,1,3),(1,32,33)]))) (.node 
  (.leaf (2,[(3,0,1),(3,8,4)])) .empty)) (.node (.node 
  (.leaf (13,[(3,0,3)])) 
  (.leaf (9,[(1,1,4),(0,2,38),(1,0,195)]))) (.node 
  (.leaf (9,[(3,0,3),(3,1,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,2),(1,1,11)])) 
  (.leaf (23,[(0,360,0),(0,360,2)]))) (.node 
  (.leaf (9,[(0,0,3),(1,25,1),(0,2,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(2,24,4),(0,2,4)])) 
  (.leaf (2,[(0,3,4),(1,1,41)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3),(0,30,5)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (9,[(3,0,2),(1,0,1),(0,2,24)])) 
  (.leaf (9,[(3,0,4),(3,32,2),(0,32,3)]))) (.node 
  (.leaf (9,[(2,0,1),(0,2,3),(3,54,4)])) .empty)) (.node (.node 
  (.leaf (2,[(0,0,1),(1,6,3)])) 
  (.leaf (9,[(3,1,3),(0,2,4),(1,0,56)]))) (.node 
  (.leaf (38,[(3,1,2),(0,14,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,1),(2,4,8)])) 
  (.leaf (2,[(0,1,3),(1,0,33),(0,242,4)]))) (.node 
  (.leaf (9,[(3,0,2),(3,11,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(2,2,4)])) 
  (.leaf (9,[(0,2,4),(2,0,56),(1,59,1)]))) (.node 
  (.leaf (26,[(1,0,4)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (24,[])) 
  (.leaf (2,[(3,0,4),(2,1,3)]))) (.node 
  (.leaf (41,[(3,33,5)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(0,24,2),(0,231,5)])) 
  (.leaf (9,[(3,1,4),(0,2,3),(3,54,4)]))) (.node 
  (.leaf (13,[(1,29,1),(1,0,41)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(1,0,1),(2,2,24),(1,1,214)])) 
  (.leaf (26,[(2,360,4)]))) (.node 
  (.leaf (38,[(0,2,26)])) .empty)) (.node (.node 
  (.leaf (26,[(0,2,4),(2,24,41)])) .empty) (.node 
  (.leaf (26,[(2,0,4)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (2,[(1,0,1)])) 
  (.leaf (9,[(3,0,4),(2,32,1)]))) (.node 
  (.leaf (9,[(1,0,1),(2,3,4),(3,43,2)])) .empty)) (.node (.node 
  (.leaf (9,[(0,3,4)])) 
  (.leaf (12,[(2,125,4)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,4),(1,137,1)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(1,0,1),(1,0,80),(2,4,183)])) 
  (.leaf (9,[(3,1,2),(0,3,4),(1,0,41)]))) (.node 
  (.leaf (9,[(0,0,2),(0,3,4),(1,52,41)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(1,0,87)])) 
  (.leaf (2,[(1,0,56),(0,18,5),(3,1,443)]))) (.node 
  (.leaf (9,[(0,0,4),(0,2,4),(1,0,56)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (13,[])) 
  (.leaf (2,[(3,0,4),(1,1,3),(0,32,34)]))) (.node 
  (.leaf (9,[(0,0,2),(1,52,1),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,4),(0,24,4)])) 
  (.leaf (38,[(3,1,4),(1,40,0)]))) (.node 
  (.leaf (38,[(2,2,4),(1,57,1)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(1,0,1),(0,4,80),(1,1,121)])) 
  (.leaf (12,[(3,360,0)]))) (.node 
  (.leaf (9,[(0,0,3),(2,2,4),(1,57,25)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,3),(2,24,54)])) 
  (.leaf (2,[(3,3,4),(1,44,0)]))) (.node 
  (.leaf (2,[(1,0,4),(3,1,3),(3,1,30)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (40,[])) 
  (.leaf (9,[(3,0,4)]))) (.node 
  (.leaf (38,[(2,0,1),(2,2,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,2),(0,24,4)])) 
  (.leaf (9,[(0,1,4),(1,0,37),(0,108,2)]))) (.node 
  (.leaf (13,[(3,0,3),(1,1,3)])) .empty))) (.node (.node (.node 
  (.leaf (39,[(1,0,1)])) 
  (.leaf (2,[(0,1,3)]))) (.node 
  (.leaf (9,[(3,0,2),(0,1,3),(3,33,4)])) .empty)) (.node (.node 
  (.leaf (26,[(0,24,4),(2,2,41)])) 
  (.leaf (9,[(0,2,4),(0,3,4),(1,0,41)]))) (.node 
  (.leaf (4,[(0,551,5)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (38,[(2,0,1)])) 
  (.leaf (9,[(3,0,4),(0,2,3)]))) (.node 
  (.leaf (38,[(1,360,4)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,2),(0,24,4)])) 
  (.leaf (38,[(0,219,4)]))) (.node 
  (.leaf (38,[(0,0,4),(3,29,4)])) .empty))) (.node (.node (.node 
  (.leaf (23,[(0,4,99)])) 
  (.leaf (2,[(1,1,3),(3,0,34)]))) (.node 
  (.leaf (9,[(3,0,3),(1,28,1)])) .empty)) (.node (.node 
  (.leaf (38,[(2,2,4)])) .empty) (.node 
  (.leaf (2,[(2,0,4),(0,1,3),(1,0,33)])) .empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (2,[])) 
  (.leaf (2,[(2,0,4),(2,1,3),(1,31,35)]))) (.node 
  (.leaf (9,[(1,0,1),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (2,[(1,0,1),(2,4,84),(1,0,106)])) 
  (.leaf (38,[(0,34,4),(1,0,403),(0,282,5)]))) (.node 
  (.leaf (9,[(3,0,3),(3,28,2)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,1)])) 
  (.leaf (9,[(3,1,2),(1,14,0)]))) (.node 
  (.leaf (13,[(1,1,3)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,2),(0,2,4)])) 
  (.leaf (9,[(0,2,3),(3,54,4)]))) (.node 
  (.leaf (9,[(0,0,4),(2,1,3),(1,35,29)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (4,[])) 
  (.leaf (9,[(3,0,4),(3,1,2),(3,14,32)]))) (.node 
  (.leaf (9,[(2,0,1),(2,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,3),(0,24,4),(1,28,87)])) 
  (.leaf (2,[(0,1,4),(3,37,4)]))) (.node 
  (.leaf (2,[(3,0,3),(3,1,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,2),(3,1,2),(1,1,11)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(0,360,0),(3,364,4)]))) (.node 
  (.leaf (20,[(0,243,4)])) .empty)) (.node (.node 
  (.leaf (26,[(2,24,4)])) 
  (.leaf (13,[(1,0,41),(3,1,230)]))) (.node 
  (.leaf (2,[(1,0,4),(0,1,3),(3,1,30)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (26,[(3,0,2),(0,2,24)])) 
  (.leaf (2,[(3,0,4),(0,1,3),(3,33,5)]))) (.node 
  (.leaf (9,[(2,0,1),(0,2,3)])) .empty)) (.node (.node 
  (.leaf (26,[(2,0,9)])) 
  (.leaf (2,[(3,1,3)]))) (.node 
  (.leaf (38,[(3,0,4)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(0,4,183),(2,2,299)])) 
  (.leaf (38,[(0,242,2),(0,2,4)]))) (.node 
  (.leaf (9,[(3,0,2),(0,11,4),(1,19,0)])) .empty)) (.node (.node 
  (.leaf (2,[(1,0,1),(0,24,4),(1,57,87)])) 
  (.leaf (9,[(0,2,4),(1,0,56),(3,1,443)]))) (.node 
  (.leaf (9,[(0,0,4),(3,3,4),(1,44,0)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(0,4,24)])) 
  (.leaf (2,[(3,0,4),(2,1,3),(3,35,4)]))) (.node 
  (.leaf (2,[(3,52,4)])) .empty)) (.node (.node 
  (.leaf (23,[(0,24,2),(3,84,4)])) 
  (.leaf (9,[(3,1,4),(0,2,3)]))) (.node 
  (.leaf (9,[(0,0,4),(1,29,1),(0,2,4)])) .empty))) (.node (.node (.node 
  (.leaf (20,[(0,4,11),(0,4,450)])) 
  (.leaf (26,[(1,360,4)]))) (.node 
  (.leaf (20,[(0,2,26)])) .empty)) (.node (.node 
  (.leaf (26,[(0,2,4),(2,24,56)])) .empty) (.node 
  (.leaf (2,[(1,0,4),(0,30,5)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (9,[(0,0,1),(2,4,6)])) 
  (.leaf (26,[(3,0,4)]))) (.node 
  (.leaf (26,[(2,2,41)])) .empty)) (.node (.node 
  (.leaf (24,[(0,3,4)])) 
  (.leaf (2,[(2,1,3),(1,35,0),(0,125,4)]))) (.node 
  (.leaf (2,[(3,0,3),(3,28,4),(1,137,1)])) .empty))) (.node (.node (.node 
  (.leaf (20,[(2,2,24),(0,4,183)])) 
  (.leaf (9,[(3,1,2),(0,3,4)]))) (.node 
  (.leaf (38,[(1,1,4)])) .empty)) (.node (.node 
  (.leaf (26,[(2,2,4),(1,57,86)])) 
  (.leaf (4,[(1,1,443)]))) (.node 
  (.leaf (20,[(2,2,3)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (35,[])) 
  (.leaf (2,[(3,0,4),(0,1,3),(3,33,4)]))) (.node 
  (.leaf (26,[(0,0,2),(2,100,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,4),(3,32,2)])) 
  (.leaf (9,[(3,1,4),(1,40,0)]))) (.node 
  (.leaf (2,[(3,0,3),(1,57,28)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,2),(1,0,1),(2,2,24)])) 
  (.leaf (26,[(3,360,0)]))) (.node 
  (.leaf (9,[(0,0,3),(0,2,4),(1,25,56)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,3),(1,0,54)])) 
  (.leaf (9,[(1,3,4),(0,2,42),(1,0,431)]))) (.node 
  (.leaf (2,[(1,0,4),(3,1,3)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (9,[(3,0,2)])) 
  (.leaf (9,[(3,0,4),(2,32,3)]))) (.node 
  (.leaf (9,[(2,0,1),(2,2,4),(1,57,7)])) .empty)) (.node (.node 
  (.leaf (9,[(0,0,1),(0,2,4)])) 
  (.leaf (13,[(1,0,37)]))) (.node 
  (.leaf (38,[(2,2,4),(3,57,34)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(1,0,1),(0,3,100)])) 
  (.leaf (38,[(0,2,4),(2,0,56)]))) (.node 
  (.leaf (38,[(3,0,2),(3,1,2)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(0,3,4)])) 
  (.leaf (9,[(0,2,4),(2,1,56)]))) (.node 
  (.leaf (26,[(1,0,4),(0,551,5)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (20,[(2,2,24)])) 
  (.leaf (9,[(3,0,4),(0,2,3),(1,32,54)]))) (.node 
  (.leaf (38,[(0,360,4),(1,360,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,2),(0,24,3)])) 
  (.leaf (9,[(0,2,3),(1,0,54)]))) (.node 
  (.leaf (2,[(0,0,4),(0,1,3),(3,33,5)])) .empty))) (.node (.node (.node 
  (.leaf (20,[(0,2,24),(0,4,99)])) 
  (.leaf (9,[(0,1,3),(0,2,4),(1,33,56)]))) (.node 
  (.leaf (9,[(3,0,3),(1,28,1),(0,113,4)])) .empty)) (.node (.node 
  (.leaf (2,[(1,0,1),(3,57,24),(0,3,4)])) .empty) (.node 
  (.leaf (2,[(2,0,4),(0,1,3),(1,31,33)])) .empty))))))) (.node (.node (.node (.node (.node (.node (.node 
  (.leaf (9,[])) 
  (.leaf (9,[(3,0,4),(0,32,1)]))) (.node 
  (.leaf (26,[(2,24,41)])) .empty)) (.node (.node 
  (.leaf (27,[])) 
  (.leaf (26,[(2,2,403)]))) (.node 
  (.leaf (2,[(3,0,3),(3,28,4)])) .empty))) (.node (.node (.node 
  (.leaf (37,[])) 
  (.leaf (9,[(3,1,2),(0,14,4)]))) (.node 
  (.leaf (20,[(2,1,3),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,3),(2,24,4)])) 
  (.leaf (2,[(1,0,56),(3,1,18)]))) (.node 
  (.leaf (2,[(0,0,4),(3,1,3)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (38,[(3,1,2)])) 
  (.leaf (2,[(3,0,4),(0,1,3),(2,32,33)]))) (.node 
  (.leaf (9,[(3,0,1),(0,2,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(1,0,4),(0,24,4)])) 
  (.leaf (2,[(1,1,4),(3,3,38)]))) (.node 
  (.leaf (9,[(3,0,3),(0,2,4)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(0,0,1),(1,0,1)])) 
  (.leaf (26,[(1,360,0)]))) (.node 
  (.leaf (9,[(0,0,3),(1,25,1),(2,2,4)])) .empty)) (.node (.node 
  (.leaf (26,[(2,24,4),(2,2,41)])) 
  (.leaf (13,[(1,1,41),(3,0,198)]))) (.node 
  (.leaf (2,[(1,0,4),(1,1,3)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (38,[(1,0,1),(0,2,24)])) 
  (.leaf (9,[(3,0,4),(3,32,2),(3,1,4)]))) (.node 
  (.leaf (9,[(2,0,1),(0,2,4),(1,7,56)])) .empty)) (.node (.node 
  (.leaf (26,[(3,69,2)])) 
  (.leaf (9,[(3,1,3),(0,2,4)]))) (.node 
  (.leaf (9,[(3,0,3),(3,1,2),(3,14,4)])) .empty))) (.node (.node (.node 
  (.leaf (26,[(0,5,183),(2,2,337)])) 
  (.leaf (38,[(0,242,4)]))) (.node 
  (.leaf (9,[(3,0,2),(3,11,4),(3,1,3)])) .empty)) (.node (.node 
  (.leaf (20,[(0,24,4),(0,3,4)])) 
  (.leaf (9,[(0,2,4),(2,0,56)]))) (.node 
  (.leaf (38,[(1,0,4)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(2,0,1)])) 
  (.leaf (9,[(3,0,4),(3,1,3)]))) (.node 
  (.leaf (20,[(0,1,3),(3,33,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,2),(0,84,4)])) 
  (.leaf (40,[(0,18,5)]))) (.node 
  (.leaf (9,[(0,0,4),(1,29,1),(0,3,4)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,24),(1,0,84)])) 
  (.leaf (26,[(3,360,4)]))) (.node 
  (.leaf (2,[(1,0,3),(0,26,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,4),(0,3,4)])) .empty) (.node 
  (.leaf (38,[(0,1,2)])) .empty)))))) (.node (.node (.node (.node (.node (.node 
  (.leaf (9,[(1,0,1),(3,0,2)])) 
  (.leaf (4,[(3,73,5)]))) (.node 
  (.leaf (26,[(3,7,4)])) .empty)) (.node (.node 
  (.leaf (36,[])) 
  (.leaf (38,[(3,35,2),(1,0,413)]))) (.node 
  (.leaf (26,[(3,28,4),(3,137,2)])) .empty))) (.node (.node (.node 
  (.leaf (20,[(2,2,24),(2,4,183)])) 
  (.leaf (2,[(2,3,4)]))) (.node 
  (.leaf (9,[(0,0,2),(0,3,4)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,24,4),(3,87,2)])) 
  (.leaf (9,[(0,2,4),(1,0,56),(0,3,4),(2,18,41)]))) (.node 
  (.leaf (9,[(0,0,4),(0,3,4),(1,0,41),(3,29,230)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (11,[])) 
  (.leaf (2,[(3,0,4),(1,1,3)]))) (.node 
  (.leaf (38,[(0,1,4)])) .empty)) (.node (.node 
  (.leaf (26,[(3,40,2)])) 
  (.leaf (9,[(3,1,4),(3,40,2),(1,0,207)]))) (.node 
  (.leaf (2,[(0,0,4),(1,29,1)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(3,0,2),(0,4,11)])) 
  (.leaf (2,[(0,1,3),(3,33,5),(0,360,4),(1,360,4)]))) (.node 
  (.leaf (2,[(1,0,3)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(0,2,3),(3,54,4)])) 
  (.leaf (9,[(3,3,4),(3,44,2),(1,0,295)]))) (.node 
  (.leaf (2,[(1,0,4),(3,1,4),(3,40,30)])) .empty))))) (.node (.node (.node (.node (.node 
  (.leaf (2,[(1,0,1),(1,0,80)])) 
  (.leaf (9,[(3,0,4),(0,1,2),(2,32,53)]))) (.node 
  (.leaf (9,[(2,0,1),(0,3,4),(1,7,41)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(0,24,4)])) 
  (.leaf (2,[(0,1,4)]))) (.node 
  (.leaf (9,[(3,0,3),(1,1,4),(3,28,38)])) .empty))) (.node (.node (.node 
  (.leaf (9,[(0,0,2),(2,3,52)])) 
  (.leaf (9,[(0,1,3),(3,33,2)]))) (.node 
  (.leaf (9,[(3,0,2),(0,1,4)])) .empty)) (.node (.node 
  (.leaf (13,[(1,0,1),(0,87,3)])) 
  (.leaf (2,[(1,57,0)]))) (.node 
  (.leaf (26,[(1,0,4),(3,360,30)])) .empty)))) (.node (.node (.node (.node 
  (.leaf (9,[(3,0,1),(3,0,2)])) 
  (.leaf (13,[(1,1,41)]))) (.node 
  (.leaf (38,[(2,360,4)])) .empty)) (.node (.node 
  (.leaf (38,[(1,0,1),(0,24,2),(0,24,4)])) 
  (.leaf (2,[(1,1,54)]))) (.node 
  (.leaf (2,[(0,0,4),(0,1,3),(1,29,33)])) .empty))) (.node (.node (.node 
  (.leaf (2,[(1,0,1),(2,4,84)])) 
  (.leaf (2,[(1,1,3),(0,34,4)]))) (.node 
  (.leaf (2,[(3,0,3),(1,28,1)])) .empty)) (.node (.node 
  (.leaf (9,[(1,0,1),(2,2,4),(0,3,4)])) .empty) (.node 
  (.leaf (2,[(2,0,4),(0,1,3)])) .empty))))))))))
def certPools : BT (Option BoundPool) := mapTable poolAt certPoolSpecs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma certPoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool h0R h0G c) certPools := by
  apply mapTable_sound
  intro spec c hc
  unfold poolAt at hc
  have hs := btAll_get (d := none) h0SlicesOk (fun _ h => by cases h) spec.1
  split at hc
  · cases hc
  · rename_i d lb h
    exact materialize_sound (hs (d, lb) h) hc
abbrev CertBucket (k : Nat) := { rows : List (List Nat) //
  ∀ xs ∈ rows, Impossible h0G k xs.toFinset }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def certify {k : Nat} {prev : BT (List (List Nat))}
    (hp : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G (k - 1) xs.toFinset) prev)
    (entries : List NodeSpec)
    (ok : checkNodesBT h0W h0G h0Mask certPools h0Autos prev k entries = true) : CertBucket k := by
  refine ⟨entries.map (nodeValsBT h0W), ?_⟩
  intro xs hx
  obtain ⟨ns, hn, rfl⟩ := List.mem_map.mp hx
  unfold nodeValsBT
  rw [sortNats_toFinset]
  exact checkNodeBT_sound (by decide) h0Pairs h0WOk certPoolsOk h0AutosOk hp
    (List.all_eq_true.mp ok ns hn)
def leafBank : BT (List (List Nat)) := BT.empty
lemma leafBankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G (5 - 1) xs.toFinset) leafBank := trivial
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b5h8 : CertBucket 5 :=
  certify leafBankOk [
  nd 0x166600c021f801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b5h16 : CertBucket 5 :=
  certify leafBankOk [
  nd 0x14045294800c01 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b5h28 : CertBucket 5 :=
  certify leafBankOk [
  nd 0x6040400d7800801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b5h36 : CertBucket 5 :=
  certify leafBankOk [
  nd 0x1003009d400573 0x0,nd 0x3b40400c5800801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b5h48 : CertBucket 5 :=
  certify leafBankOk [
  nd 0x180400c0200580 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b5h56 : CertBucket 5 :=
  certify leafBankOk [
  nd 0x140400d8600801 0x0
  ] (by decide +kernel)
def level5Certified : BT (CertBucket 5) :=
  (.node (.node (.node (.node (.node .empty (.node 
  (.leaf b5h16) 
  (.leaf b5h48))) (.node (.node 
  (.leaf b5h8) .empty) (.node .empty 
  (.leaf b5h56)))) (.node (.node (.node .empty 
  (.leaf b5h36)) .empty) (.node .empty (.node 
  (.leaf b5h28) .empty)))) .empty) .empty)
def level5Bank : BT (List (List Nat)) := mapTable Subtype.val level5Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma level5BankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G 5 xs.toFinset) level5Bank :=
  mapTable_sound _ _ Subtype.property level5Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h0 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x59900400c0200598 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h2 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x59e0046f00300801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h3 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5010030080191969 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h6 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x50100300a1e00569 0x3d,nd 0x6010fc1605500801 0x15,nd 0x50100300a0422801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h7 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5011bc00c029f001 0xb015,nd 0x14ed0100300801 0xb72d890,nd 0x54b94c6f00300801 0x24
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h8 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010393000234801 0x0,nd 0x50100362c0200569 0x55,nd 0x5012766f00300801 0x927a
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h10 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x60159d6900300801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h11 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x59900400c020059a 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h12 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x400c02184015a56c 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h13 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010030080159979 0x0,nd 0x6010a5160020046f 0x0,nd 0x601003160ff00801 0x15,
  nd 0x56ada40100300801 0x92,nd 0x50125e00c3900801 0x27a
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h14 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6480031606800801 0xd827
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h15 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x2646500400c020043a 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h16 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010c4160020046f 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h17 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x60140400c0200485 0x0,nd 0x63a0040e41900801 0x100e2405e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h18 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x63b0390645500801 0x2d,nd 0x5010039140200571 0x0,nd 0x531c046f00300801 0x2d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h19 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x60100316002004fe 0x0,nd 0x53b40400c1900801 0x48240b6,nd 0x6010e6160020046f 0x0,
  nd 0x60a8030088e00481 0x48
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h20 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5010030080175569 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h22 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x53a0ed0100300801 0x824048
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h23 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010033cc0286820 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h24 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x1810140400d7600801 0xb848,nd 0x501003884020056d 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h26 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5655960100300801 0x24008,nd 0x501003860020061b 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h27 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5010030080162969 0x1847,nd 0x5010035d8020057d 0x73
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h28 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5011485240300801 0x1d036,nd 0x6010030080147c6f 0x0,nd 0x16b0140400c020057e 0x136,
  nd 0x60a8030087e26c01 0x0,nd 0x60166500c021f801 0x47,nd 0x631803160020046f 0x0,
  nd 0x5531bc00c3900801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h29 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x501003008015a611 0x0,nd 0x12101003160020046f 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h30 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x50126100c0200663 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h31 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x50100374c0200573 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h32 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010e616002004fe 0x0,nd 0x54f40400c3900801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h33 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010030e40200680 0x4,nd 0x50125600c0200569 0x36,nd 0x5012619880300801 0x12015
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h34 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x601039160f100801 0x15,nd 0x63b0030646800801 0x2d,nd 0x60100306402004fd 0x0,
  nd 0xa74ec0400c02005ce 0x0,nd 0x501003008014bdc2 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h35 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x50114a6f00300801 0x8f,nd 0x6010033fc020051f 0x0,nd 0x6010030080180087 0x0,
  nd 0x5011bc00c029c001 0x369e8241d015
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h36 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6015a4010030093c 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h37 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x50100374c025d001 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h38 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x501003008016316d 0x0,nd 0x60112200c020045a 0x0,nd 0x5010030080162569 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h39 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x65fc0400d7800801 0x0,nd 0x50100300a1f5c56d 0x0,nd 0x6010e61606800801 0xd827,
  nd 0x60140400c020063e 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h40 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x645c0400c3900801 0x0,nd 0x5011c100c020052f 0x2d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h41 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x16b01003008012cd69 0x136,nd 0x16b01003008010d573 0x4f13b4d87d,nd 0x6010030080147cfe 0x0,
  nd 0x5010037580200569 0x0,nd 0x6014043d40300801 0x0,nd 0x5659940100300801 0x0,
  nd 0x50126f6f00300801 0x0,nd 0x54b9bc00c0200675 0x8f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h42 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010031600200506 0x15
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h43 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x501003008015cdd2 0x15436,nd 0x63a00400c5800801 0xd415
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h44 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x63b0031605500801 0x480b835
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h46 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5011bc00c020067e 0x0,nd 0x60103915402004f7 0x4,nd 0x50112e00c02005c2 0x2d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h47 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x16b010030080103173 0x55,nd 0x601039468df00801 0x15,nd 0x501003008015be57 0x5d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h48 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010031a0020051f 0x27,nd 0x6010393d85500801 0x3815,nd 0x50114800c020054b 0x0,
  nd 0x50112e6f0030052f 0x15
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h49 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5011346f00300801 0x0,nd 0x50113900c3900801 0x0,nd 0x121010031606800801 0xd827,
  nd 0x50100300974005d2 0x0,nd 0x60140400c0200617 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h50 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x56f0030e4020067f 0x0,nd 0x6010031f4020046b 0x0,nd 0x5010030e40200655 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h51 : CertBucket 6 :=
  certify level5BankOk [
  nd 0xa701003160020046f 0x0,nd 0x645c0400c020043a 0x15,nd 0x50125b00c0200571 0x0,
  nd 0x501003008015a5cd 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h52 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x50112e7040300801 0x0,nd 0x5011bc00d4d00801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h53 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x5011bc00c0200679 0x902d,nd 0x50100300a5900571 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h54 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x400e21008015cd71 0x55,nd 0x501003008015a56a 0x5d01847
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h55 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x501003008015a63d 0x0,nd 0x501003009d400569 0x0,nd 0x59900400d9700801 0xa16840903624815
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h56 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x6010393ec5500801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h57 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x501003008015c644 0x36
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h58 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x601039008013dcee 0x4,nd 0x5010033cc0200651 0x0,nd 0x648003160020046f 0x0,
  nd 0x5011bc00e7700801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h59 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x501003008016216d 0x36
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h60 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x154c6f00300801 0x2cc23ecd,nd 0x60a8030087e00667 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h61 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x15960100300801 0x24890,nd 0x100010031605500801 0x0
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b6h62 : CertBucket 6 :=
  certify level5BankOk [
  nd 0x50125800c0200569 0x0,nd 0x501003008015f96c 0x5d,nd 0x6010030080157559 0x0
  ] (by decide +kernel)
def level6Certified : BT (CertBucket 6) :=
  (.node (.node (.node (.node (.node (.node 
  (.leaf b6h0) 
  (.leaf b6h32)) (.node 
  (.leaf b6h16) 
  (.leaf b6h48))) (.node (.node 
  (.leaf b6h8) 
  (.leaf b6h40)) (.node 
  (.leaf b6h24) 
  (.leaf b6h56)))) (.node (.node (.node .empty 
  (.leaf b6h36)) (.node 
  (.leaf b6h20) 
  (.leaf b6h52))) (.node (.node 
  (.leaf b6h12) 
  (.leaf b6h44)) (.node 
  (.leaf b6h28) 
  (.leaf b6h60))))) (.node (.node (.node (.node 
  (.leaf b6h2) 
  (.leaf b6h34)) (.node 
  (.leaf b6h18) 
  (.leaf b6h50))) (.node (.node 
  (.leaf b6h10) 
  (.leaf b6h42)) (.node 
  (.leaf b6h26) 
  (.leaf b6h58)))) (.node (.node (.node 
  (.leaf b6h6) 
  (.leaf b6h38)) (.node 
  (.leaf b6h22) 
  (.leaf b6h54))) (.node (.node 
  (.leaf b6h14) 
  (.leaf b6h46)) (.node 
  (.leaf b6h30) 
  (.leaf b6h62)))))) (.node (.node (.node (.node (.node .empty 
  (.leaf b6h33)) (.node 
  (.leaf b6h17) 
  (.leaf b6h49))) (.node (.node .empty 
  (.leaf b6h41)) (.node .empty 
  (.leaf b6h57)))) (.node (.node (.node .empty 
  (.leaf b6h37)) (.node .empty 
  (.leaf b6h53))) (.node (.node 
  (.leaf b6h13) .empty) (.node 
  (.leaf b6h29) 
  (.leaf b6h61))))) (.node (.node (.node (.node 
  (.leaf b6h3) 
  (.leaf b6h35)) (.node 
  (.leaf b6h19) 
  (.leaf b6h51))) (.node (.node 
  (.leaf b6h11) 
  (.leaf b6h43)) (.node 
  (.leaf b6h27) 
  (.leaf b6h59)))) (.node (.node (.node 
  (.leaf b6h7) 
  (.leaf b6h39)) (.node 
  (.leaf b6h23) 
  (.leaf b6h55))) (.node (.node 
  (.leaf b6h15) 
  (.leaf b6h47)) (.node 
  (.leaf b6h31) .empty))))))
def level6Bank : BT (List (List Nat)) := mapTable Subtype.val level6Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma level6BankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G 6 xs.toFinset) level6Bank :=
  mapTable_sound _ _ Subtype.property level6Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h0 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x153d0100300801 0x1054182409c15,nd 0x18050113000c3906402 0x6c241242c0541e0d869,nd 0x180569c0300801 0x2485e12069,
  nd 0xa7014043900300801 0x2e19c2d0909275c4805407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h1 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x140400c39008015a56f 0x165361543d24036,nd 0x18040a803064020046f 0x73318483642e,nd 0x1805010033ec5500801 0x2c0100603818,
  nd 0x1869010030646800801 0x2d,nd 0x180500c026e001 0x2c090320541a,nd 0x60140400c0200606 0x2487302090078060102c09c0111c07,
  nd 0x1805010033c95800801 0x1290784811c5b0185d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h2 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5991940100300801 0x287a0e86a14920d88c05424,nd 0x14049840300801 0x12088090360b015,nd 0x60140400e5200801 0x207d0547e018040785500407,
  nd 0x180501003008013c05a 0x324940780606c2e,nd 0x18040a8030640200479 0xf432c1e,nd 0x60140400e3c00801 0x82401e11c061b8800043605404,
  nd 0x50100300a5400569 0x240551f447018270047524c251642c1485d14436,nd 0x5ac05010030080103169 0xf49015436,nd 0x6010032605800801 0x354733501e0cc8009c15
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h3 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180501003008013dcee 0x602c17804,nd 0x181f010030088a00487 0x1a415,nd 0x180501019154020046f 0x330381d,
  nd 0x18056900400c02004ea 0x2494f09c0117848,nd 0x7300400c0218401 0x241c82c0d815,nd 0x1805010030fc020052b 0x4270d806
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h4 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180400cfc0645800801 0x690542e,nd 0x5010038840200569 0x9011c061345909c014d836174550f4480b07d,nd 0x180400c19008013bc5a 0x3a0c90541e,
  nd 0x180400c3700a2d00429 0x881541e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h5 : CertBucket 7 :=
  certify level6BankOk [
  nd 0xbc05010020040a 0x481543d0bc2c,nd 0x180400c391600200457 0x270cc15,nd 0x180501003008011ac57 0x1e0d406,
  nd 0x18040a8390645500801 0x901788d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h6 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180400c39218c000801 0xb41e0b827,nd 0x5011bc00c02005c0 0x90ae06b0b42c9e83605424,nd 0x140449c0300801 0x2202409c15,
  nd 0x1805010031a00200457 0x27,nd 0x180400c19008011bc2c 0x1a4480d42e,nd 0x1805010031f4020041d 0x29c471540624001,
  nd 0x140400c02004215a571 0xf4594d85524036,nd 0x1805010030088b079b5 0x1a47f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h7 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x60140400c0226c01 0x154900207d0547e11c060101e00407,nd 0x501003008015a657 0x47018520f45509c010d85d2407d,nd 0x1805010038621900801 0x2c700736fc041747e,
  nd 0x1805010030640200508 0x1cc5e0b0330542e,nd 0x180501003064d91a001 0x1a401,nd 0x6010031600234001 0x1cc550cc1e09c15,
  nd 0x18040a8034041900801 0x9031c480b41e,nd 0x181f4ec0400c02005ce 0x5490,nd 0x29d9f0100300801 0x1f4550d824,
  nd 0x6650030e4020041d 0x2444717c90248736684b,nd 0x18050100332cca00801 0x2c0bc0411c7f0185d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h8 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805655940100300801 0x2445511c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h9 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x60140400c029ec01 0x2d02047018040782c00407,nd 0x180531c0404c0300801 0xb42705488,nd 0x140400e21008015a571 0x590f47d24055,
  nd 0x1805010030087e00667 0x1e,nd 0x29c0400c5800801 0x9d248a81a4aa090350d815,nd 0x1805010dc15402 0x240d8180542c,
  nd 0x180501003160020047f 0xa016c0617c351a42c1781e,nd 0x1859010031606800801 0xd827,nd 0x1805011010645500801 0x381d0b413,
  nd 0x5700500c0200482 0x4816c69
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h10 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5010036140200569 0x1361544701875004930966a240570f45d0b036,nd 0x180501039064020046f 0x481a41d0cc2e,nd 0x18040e419154020042c 0xb435,
  nd 0x6015160100300801 0x81202e11c180102c178270041501824,nd 0x6010391605500801 0x308c0178350383309c151a4c1
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h11 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1869010031605500801 0x541e0b82c,nd 0x1805010030640200487 0x73178550542c,nd 0x18050102a00c020052b 0x8c11c270d806
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h12 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1404a100300801 0x240d82d0b015,nd 0x1805010030fc8600801 0xb44b2340609001b5427,nd 0x180500c0200640 0x690d81e09015,
  nd 0x60a8030087e00638 0x2e1228e090901547f,nd 0x180400c391605600801 0xa01701e0902e22427,nd 0x180501003158020046b 0x470188009004,
  nd 0x18050100300a0900564 0x480b0691fc04
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h13 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18040a8030e4020052b 0x2d092792244b,nd 0x60142a7680300801 0xba9010c470c82412046,nd 0x180501003160aa00801 0x2c0f41e010070d433,
  nd 0x501003008015c171 0x8b0f42c70c7d0d859,nd 0x1805010031b4aa0081e 0x0,nd 0x180501003608f300801 0x2c03c2d0101e17445,
  nd 0x1805010031586800801 0x2e4470185d,nd 0x18050100300a4b 0x482202c09c3c
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h14 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180400c980645800801 0x5435,nd 0x14046f0030e4026f401 0x2b82402d1a42c,nd 0x6014e80100300801 0x80b847018271205e0540406090,
  nd 0x1805010034481900801 0x1782c0381b010060041301c45,nd 0x180400c393d1e800801 0x1e0bc240b827,nd 0x1805010031b8020060e 0x1782c1fc3c010471f813
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h15 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x501003009720056d 0x2630d87d1783d99c59,nd 0x18053a5a40100300801 0x1240921202753c5e,nd 0x1805010030080125c9a 0x1ab09c5e1a401,
  nd 0x18040a8031940200559 0x4b12a09c1e,nd 0x1805010031b8020060f 0x601c7e,nd 0x6014e70100300a00 0x741cf078151a42401836
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h16 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x14046f0030e40200425 0xb42c,nd 0x1805010033ccdf00820 0x557ec5e1743d,nd 0x1805010031b8ca09801 0x1e1f82f,
  nd 0x180400c580080115c3a 0x15,nd 0x180501003160ca00801 0x2c0bc040047e0cc1e,nd 0x1805010030e4220052b 0x9e42d,
  nd 0x64ec0400c02005f5 0x1e5c8155682424047,nd 0x6014048c40300801 0x807804091f3018011209205407,nd 0x192000c5800801 0x1a42409c15,
  nd 0x140400c0200629 0x779dd770551f436
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h17 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x14046f0030e4020052f 0x9ed40b42c,nd 0x1805010030089f004ef 0x2345e0542c,nd 0x180501039064f100801 0x120902241506c0403827
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h18 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5010038740200569 0x13611c060f4900047e1f45517436,nd 0x601003468020043a 0x178041f45507815,nd 0x18057400400c0200421 0x1e1a4470f415,
  nd 0x665003008010743a 0x5f150912207312c922419d,nd 0x501003008015a58c 0x9dc900b0530f47d11c0616427004361745215451,nd 0x5011bc00c0200416 0x90092c90b4740542c,
  nd 0x180539c0400c020780f 0x78696fc24,nd 0x140400c02005695c56d 0x164900f4750d85d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h19 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010030e40200535 0x780112415,nd 0x6015ca010020040f 0x40413c2f,nd 0x1805010038080222801 0x1e0b18c004041fc89,
  nd 0x18050100300a0900565 0x480b0691fc04
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h20 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5011bc00c3f00801 0xb6c90d8740542c,nd 0x60140400c0200560 0x212d0b8470182c0101800407,nd 0x50100374c0200569 0x4d85511c06248270040f1145d98c9015c360f475,
  nd 0x182a0e52400801 0x11c2f5c02e1cc5e1204b,nd 0x1805010032340200487 0x731782c010011fc27
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h21 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010033ce5200801 0x2e0045d,nd 0x180400e4c00801 0x881a42c12027,nd 0x60140400c020067a 0x2301e022d0234070b4240102c09c0111c06,
  nd 0x140400c02004355a573 0x7b1e8594e9361f45d,nd 0x18040a8030646800801 0x1ccb911c2d,nd 0x501003008015a644 0x7d154470183d240270045d20836
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h22 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18040a8030e48600801 0x4b2248d1542d,nd 0x16640100300801 0x24a87a0a85a18240d815,nd 0x1805010030063a 0x69078240d815,
  nd 0x18040e4191605500801 0xe0d4150cc271a4c1
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h23 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x14046f1bf00c3900801 0x2d1a42c,nd 0x1805010033cc020057b 0xb2561540f0102e17445,nd 0x180400c58158020043a 0x5e0b81e28024,
  nd 0x1805010033d1eb00801 0x2e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h24 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5ac0400c0200573 0x13b9c6701547d,nd 0x18040e419154020046b 0x2000e,nd 0x501003008015cd6d 0x13a1f45915436,
  nd 0x1805010031b8020046f 0x2c0cc3c010011f813,nd 0x1805010035d80200566 0x1e1cc5b1782e,nd 0x181f01003160020046f 0x5492,
  nd 0x182701003160020046f 0x9c36
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h25 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18050100316002004f7 0x6c24054060b81d11c1e,nd 0x1805010030640200518 0xcc1783311c2e,nd 0x1805010371605500801 0xc016c1822015,
  nd 0x180400cf47a0020043a 0xb824
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h26 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010393ccdf00801 0x9504801015,nd 0x18053a00400c1900801 0x7447054480180406c0e24018,nd 0x1805010031f49c00801 0x63e847,
  nd 0x180400c393cd1a00801 0x2560b815,nd 0x1805010030e40200523 0x2e0102c0782d05447,nd 0x180400c191a0020042c 0x2d,
  nd 0x1805010030650700801 0x732242d11c3300427
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h27 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010030e65f00801 0x25c0b81e0102c1242d05401,nd 0x1805010031ec0200497 0x109dab,nd 0x1805010030650a00801 0x2d,
  nd 0x18053b0030645500801 0x1205e0d42d,nd 0x140400c020040c5a573 0x55165361f436,nd 0x180400c390080115c5a 0x1202d05473,
  nd 0x140400c025d0010d569 0x900f536155435085d16541
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h28 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010030e40200519 0x11c270b41e,nd 0x50102a6f00300801 0x6b0b2b80b48c9e83605424,nd 0x18050100300a6d 0x1e1cc6924827,
  nd 0x14049b00300801 0x240d82d0b015,nd 0x1805010031f40200457 0x90,nd 0x6015950100300801 0x200711c0609c010540424890,
  nd 0x6014950100300801 0x829073090a3018040b0270041511c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h29 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x14044b9bc00c3900801 0xae0900b42c09ed3
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h30 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x40a9bc00c3900801 0x249e8900b469,nd 0x5011bc00c02005c2 0xae0309e8240b46b0d8740542c,nd 0x140400c02004355a56c 0x1404fc591785b2403d1545d,
  nd 0x501003009740056d 0x7d0d85550459,nd 0x18050113400c3906401 0x1124890b01e,nd 0x1805010eb00801 0xb01809c15
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h31 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x140400c39008015a43c 0x9017436,nd 0x1805010033cc0200650 0x1e0045d,nd 0x18040a8031605500801 0xc01207f2802e07815,
  nd 0x60102a00c7d00801 0xd4fc11c88078553e8a7
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h32 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x14049ac0300801 0x240d82d0b015,nd 0x1805010030088e00481 0x2c1568b0102e0f41e,nd 0x6010030e402004f7 0x3dcf60b85e0102d,
  nd 0x180546c0400c020059a 0x1e0b0880100724815,nd 0x501003008015a5d2 0x901553611c061483d09c01174820d875
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h33 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180539c0400c0234001 0x2d2202c1a415,nd 0x180400c393cc0200627 0x2d120152241e,nd 0x180545c0400c5800801 0x5406,
  nd 0x5010030080118d69 0x1bc2483614c3d1b447018270040f1145d16490,nd 0x18050100344802004f7 0x5e0b004,nd 0x140400c025d00103169 0xd859,
  nd 0x1805010031940200560 0x601c25
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h34 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x140404c030e40200569 0x174362407d,nd 0x501003008012c169 0x14c3d174470186d09c0124c360961416490,nd 0x60100316002004ef 0x378d9374730d41e09c15,
  nd 0x180400c39158020045a 0x324242242e,nd 0x180400c19008011ac6a 0x0,nd 0x1805010035d80200579 0x2e1205e16c1e,
  nd 0x1805010035600200559 0x4a82e16c06,nd 0x6015a400c0200424 0x11c271205e24148
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h35 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010030640200513 0x1782c06c0e0100601c45,nd 0x1805010031f45600801 0xa711c06,nd 0x197f0140400d7600801 0x1745b1783d0d81e0b848,
  nd 0x1805010033d002005e7 0x2c1a4280102e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h36 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5011bc7040300801 0x1ac249e82d0b2b80d83005474,nd 0x14044b40300801 0xb42409c15,nd 0x140400c020040c5a56c 0x683215436,
  nd 0x191b6500400c020043a 0x7d2408815492,nd 0x180400c58154020042c 0x480b81e0d473,nd 0x60140400c020067d 0x208d01c1e0102c09c0111c06
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h37 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180400cf3468020043a 0xb815,nd 0x1805010030640200497 0x2405e11c55,nd 0x1805010031f4020049d 0x29cfa01847,
  nd 0x180400c19160020046b 0x350541d,nd 0x1805010031956100801 0x6
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h38 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x60140405402004ef 0x6078541a48d,nd 0x140400c02005695c56f 0x2403d70c3617475,nd 0x18050103906402004ef 0xb41e150891a41d1782c,
  nd 0x60100316002004b0 0xad1a4240cc1e09c15,nd 0x6015170100300801 0x2024018040b0270041511c07,nd 0x18050100300a0322801 0x28827,
  nd 0x182a0e59e00801 0x471542e178731204b,nd 0x14046f0030e402005c0 0x27a0b42c
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h39 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x501003008015a588 0x2c11c0609c010d85d2407d,nd 0x18040e419160020046f 0x480cc35,nd 0x140400c39008015a657 0x7d24059
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h40 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18050113404c0300801 0x41509c4b,nd 0x501003008015cd71 0x22c4870c591f53a1543d,nd 0x601003160a900801 0x240cc1e09c15,
  nd 0x1805010031540222801 0x690382c2201e,nd 0x180400c191a0020046b 0x1a41d,nd 0x180539c0400d1c0081e 0x1e1a424,
  nd 0x1805010391605500801 0x200350542e03827,nd 0x18053300400c3900801 0x2282e0102c0b4470541e,nd 0x1805010191a0020046f 0x1a41d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h41 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010030087e26c01 0x2e,nd 0x180531c0400c02004b0 0xb42c11c27,nd 0x18050102a00cb100801 0x8d07847150060d827,
  nd 0x60140400c0222df5 0xd9d30904707815,nd 0x18050a8030087e00481 0x48090551cc1b,nd 0x18043985800801 0x1a42409c15,
  nd 0x60142a00c020059b 0x16c240b890178320600610c1b,nd 0x180501003005b6 0x360c82c0540f,nd 0x1805010030088a005b5 0xb01e0187f010071a489
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h42 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x140400c0294c01 0x550907d0d815,nd 0x1805010033cc020061a 0x48078470183d0b80417415,nd 0x1805010030e41900914 0xb0150783609c04,
  nd 0x501003008015a57e 0x901553611c060d8520f4750045d,nd 0x18e70100316002 0x36cda054240d81e,nd 0x180539c0400c02005ce 0xb01a010071a415,
  nd 0x5010032940200569 0x552404d1744911c0609c011b4930d8251647d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h43 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180501003160f100801 0x78350102c17833,nd 0x14045200300801 0x1170b436,nd 0x18040a8030647d00801 0xfa29c2e,
  nd 0x29c0400c0218401 0xb4241c8740d815,nd 0x601003008013dc3a 0x3fc2e010f717888
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h44 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18050100316002004f0 0x280350182e06c1e,nd 0x180501039064a900801 0xd41e200150740403827,nd 0x40005010030645500801 0xd42c1a42d,
  nd 0x18040e419154020045a 0x542d09c33,nd 0x180400c3906402004f7 0x5e03889,nd 0x29c0400c02004d3 0x120550b436
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h45 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x14046f0030e40208801 0x27a0b42c,nd 0x50100361c0200569 0x1344911c0609c019d4900d85d154570f47d,nd 0x140400c39008015a56d 0x592405d,
  nd 0x601003160020051f 0x1a42409c15,nd 0x1805010030650900801 0x351cc470100606c0e,nd 0x1805010030651000801 0x1e,
  nd 0x18044980300801 0x901e09c15,nd 0x180501039154020045b 0x54270cc0e2002d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h46 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5010030097400571 0x1f48b0f42c70c5516541,nd 0x6010032945800801 0xa9090921a43609c15,nd 0x5010039140200569 0x9966411c060f49009c011747d15436,
  nd 0x180400c393d81900801 0x38732245e0542e0cc27,nd 0x180400c1916002004ef 0x1cca00b415,nd 0x18040a803194f200801 0x1cd290785b0b827,
  nd 0x29d3b0100300801 0x171568692a8240d815,nd 0x5010035d40200569 0x1344911c0609c01242730d85d1545216451
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h47 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180500c0200563 0x4824069,nd 0x140400c020041e5a571 0x165c32405d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h48 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010030e40200532 0x11c070b41e,nd 0x5011bc00c0200425 0x36a5e7a0b42c05424,nd 0x1805010030e4f30083c 0x9702c07815,
  nd 0x140400c028a801 0x789e17805516436,nd 0x18050100306402004ee 0x5e,nd 0x60140400c020060d 0x20921a4060102c0780111c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h49 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5011bc00c020052f 0x2cfb3ab80927a0b42c05436,nd 0x5010037180200569 0x4d0d84911c06154270040f1145d1647d,nd 0x6010033105800801 0x2bc3609c1e1a415,
  nd 0x1805010030088a0048f 0x5447,nd 0x1869010390645500801 0x382d,nd 0x501003008015c56d 0x8b98dc3998590f436,
  nd 0x1805010035d97800801 0x78731785b2402e17425,nd 0x1805010030e4020065d 0x8a004070b449,nd 0x501003008015a61c 0x927087d1543611c060f4900045d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h50 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180400c020051f 0x906909c15,nd 0x1805010030080115c6f 0x102c0cc06,nd 0x18c600c5800801 0xa01cc27230690d47f,
  nd 0x180501058154020046f 0x1e0cc1503834,nd 0x180400c58154020046b 0x2c0781503835,nd 0x180501003194020055d 0x1e16c800b84709427,
  nd 0x180500c02005a8 0x120241a45b,nd 0x18050101915402004e5 0x220180b415,nd 0x14046f00300801 0x240d82d0b015,
  nd 0x60140400e0c00801 0x20900181e09c0411c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h51 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18050101300c393cc02 0x96c5d1242c0541e,nd 0x1805010030e4010952b 0x270b44b,nd 0x1805010030080115c79 0x73,
  nd 0x1805010030640200483 0x732240711c1e00427,nd 0x180400c653c8020042c 0xb827,nd 0x18050b8020040a 0x120550f42f,
  nd 0x18056900400c0200429 0x2e1544717890,nd 0x4840400c5800801 0x1a42409c15,nd 0x6010030088a00600 0x1890d8690901e05406,
  nd 0x1805010030088a00494 0x61fc3d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h52 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x60a8030e4021f801 0x471542d1cc891784b,nd 0x6010033985800801 0x906909c15,nd 0x501003008012cd69 0x9024847018361343d1b4270045d16536,
  nd 0x1805010030e4191c801 0x2243609c04,nd 0x1805010037a1e300801 0xb0690102e0bc1e,nd 0x1805010030080166999 0x480b0880540409007,
  nd 0x1805010031b802004ef 0x7854018691fc471f827
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h53 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010033cd7a00801 0x611c2d17401,nd 0x1805010fc0645500801 0xd41506c2d,nd 0x185901003160020046f 0x15,
  nd 0x5010030086100569 0x901b4470184d0f4270045d0d87e16536,nd 0x1805010038600200610 0x1c00b004
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h54 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1994010030080166820 0x1509009055,nd 0x60102a00c0200479 0x3d46911c2d0902e,nd 0x1805010391540200457 0x9c3505488,
  nd 0x180400c39064fb00801 0x1782e,nd 0x60160800c020041d 0x4717c0601d9c24054,nd 0x1805010033d002005e6 0x480bc1e0b804
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h55 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010392180234801 0x2d09c04,nd 0x5011bc6fc0300801 0xae02d0b08f9e8362406905424,nd 0x140400c02006205a571 0x70c590f49017436,
  nd 0x18050100315402004f7 0x2c0180403818,nd 0x180400c0271001 0x241c82c0d815,nd 0x180400c19008013dc3a 0x1e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h56 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x5011bc00c0200429 0x927a1aeb80b02d05436,nd 0x180500c0200683 0x2c0788912c73,nd 0x1805010034040200457 0xb0040b406,
  nd 0x180501003468df00801 0x2c1547f0102e0f41e0947e,nd 0x199401003008016643a 0x1509222055,nd 0x1805010038300200429 0x2e0b41e01006
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h57 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180400cf6064020043a 0x731782e0cc15,nd 0x180539c0400c3906402 0x6c24078490d869,nd 0x1805010033d85500801 0x2c038bd0782e22033,
  nd 0x180501003158020046f 0xc611c3211806,nd 0x60140400deb00801 0x21670101e0186900407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h58 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010031580200479 0xcb11c06,nd 0x180400c58008010743a 0x5e28015,nd 0x180565003008010759a 0x1cc9011c5f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h59 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x1805010031b4020046f 0x2c0cc0f010070d445,nd 0x180400c19008011ac5a 0x150b81e,nd 0x18057400400c020041e 0xf4070a088,
  nd 0x6010037a0020043a 0x178041cc6907827
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h60 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18050100300681 0x1e12c2c12469,nd 0x140400c0287c015a571 0x590f45d0d890,nd 0x18050113100c3900801 0x8a0b8890102c0b4470541e,
  nd 0x60140400c6556801 0x120270b0250d807,nd 0x5ac0501003008010d569 0x5d1553e4f459,nd 0x6014e7010031b802 0x1b76d8151cdb2018361a41e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h61 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x50112e6f00300801 0x1aeb80927ab302db2c2c05436,nd 0x1805010391585500801 0x60351782405427
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h62 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x18050100300a74 0x78730b069,nd 0x5010030080196969 0x5511c0609c0103c451747d164520d851,nd 0x1805010030e402004f7 0x3dc2e0102c078240b447,
  nd 0x60a8030087e23801 0x11c90154730907f,nd 0x1805761940100300801 0x901511c55,nd 0x6014049a80300801 0x80542c0104b078010180712036
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b7h63 : CertBucket 7 :=
  certify level6BankOk [
  nd 0x180501055008b7 0x2c09c240882308015,nd 0x1805010034045600801 0xc711c3211806,nd 0x60a8030087e0043a 0x541784b0b855,
  nd 0x1805010033d1e500801 0x2d11c06,nd 0x180501003064720043a 0x17804,nd 0x14046f0030e402005be 0xb42c,
  nd 0x1805010030e4020053c 0x1e0b415,nd 0x18050100324c0222801 0x1781e0100164027,nd 0x18050112200c1900801 0x1e2001b0b8060042701c15
  ] (by decide +kernel)
def level7Certified : BT (CertBucket 7) :=
  (.node (.node (.node (.node (.node (.node 
  (.leaf b7h0) 
  (.leaf b7h32)) (.node 
  (.leaf b7h16) 
  (.leaf b7h48))) (.node (.node 
  (.leaf b7h8) 
  (.leaf b7h40)) (.node 
  (.leaf b7h24) 
  (.leaf b7h56)))) (.node (.node (.node 
  (.leaf b7h4) 
  (.leaf b7h36)) (.node 
  (.leaf b7h20) 
  (.leaf b7h52))) (.node (.node 
  (.leaf b7h12) 
  (.leaf b7h44)) (.node 
  (.leaf b7h28) 
  (.leaf b7h60))))) (.node (.node (.node (.node 
  (.leaf b7h2) 
  (.leaf b7h34)) (.node 
  (.leaf b7h18) 
  (.leaf b7h50))) (.node (.node 
  (.leaf b7h10) 
  (.leaf b7h42)) (.node 
  (.leaf b7h26) 
  (.leaf b7h58)))) (.node (.node (.node 
  (.leaf b7h6) 
  (.leaf b7h38)) (.node 
  (.leaf b7h22) 
  (.leaf b7h54))) (.node (.node 
  (.leaf b7h14) 
  (.leaf b7h46)) (.node 
  (.leaf b7h30) 
  (.leaf b7h62)))))) (.node (.node (.node (.node (.node 
  (.leaf b7h1) 
  (.leaf b7h33)) (.node 
  (.leaf b7h17) 
  (.leaf b7h49))) (.node (.node 
  (.leaf b7h9) 
  (.leaf b7h41)) (.node 
  (.leaf b7h25) 
  (.leaf b7h57)))) (.node (.node (.node 
  (.leaf b7h5) 
  (.leaf b7h37)) (.node 
  (.leaf b7h21) 
  (.leaf b7h53))) (.node (.node 
  (.leaf b7h13) 
  (.leaf b7h45)) (.node 
  (.leaf b7h29) 
  (.leaf b7h61))))) (.node (.node (.node (.node 
  (.leaf b7h3) 
  (.leaf b7h35)) (.node 
  (.leaf b7h19) 
  (.leaf b7h51))) (.node (.node 
  (.leaf b7h11) 
  (.leaf b7h43)) (.node 
  (.leaf b7h27) 
  (.leaf b7h59)))) (.node (.node (.node 
  (.leaf b7h7) 
  (.leaf b7h39)) (.node 
  (.leaf b7h23) 
  (.leaf b7h55))) (.node (.node 
  (.leaf b7h15) 
  (.leaf b7h47)) (.node 
  (.leaf b7h31) 
  (.leaf b7h63)))))))
def level7Bank : BT (List (List Nat)) := mapTable Subtype.val level7Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma level7BankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G 7 xs.toFinset) level7Bank :=
  mapTable_sound _ _ Subtype.property level7Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h0 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180501003008d00044b 0xbc671541901c2d240540782714c692002c,nd 0x60140400cd100801 0x15448022b00cc470182c0903609c0420015,nd 0x180501003008f80040f 0x290f0471f8040b0011202e1cc280182d0f42705436,
  nd 0x60140400c0257801 0x55090360207d01c060102c0b80107815,nd 0x6014040a803008010d429 0x2482e4cc471205e0945b1541e,nd 0x601003008010a4e5 0x2b6220480b04f0d8060041e,
  nd 0x60140400ca300801 0x481a408078470183c0b02f0100709c13,nd 0x601404154020040f 0xb036004261205b06004020230382705425,nd 0x60140400c022dc51 0x9c240e821054410800e0fc08,
  nd 0x601404718020040f 0x12090154040b8010b02d0f007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h1 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030e4020052b 0x240544c1a48ab482e12c890102c0d80101c271242d0088007837,nd 0x1805010030e4021f801 0x910f44d11c1b15401228900b85f224040b02d078370384b248151cc49,nd 0x60140400c0200648 0x551cc361a40801c470182c0108009c2e09001,
  nd 0x1805010031540200421 0x2e078240d86701c2a0641816c2c038480b4012002709415,nd 0x180501003008010f041 0x912249411ad711c2cb54921a4070782d,nd 0x60140400c020044f 0x1ac991a47d0205411c060100b14c011542e0bc07,
  nd 0x60140400c02005cb 0x1202f0202e01801090040c807,nd 0x5010030080108569 0x4d87e11c060f401155e2832141f45d16436,nd 0x60140400c020051d 0xd8080b847068060b02700415,
  nd 0x60140400c02005e1 0xb4081c42e1c87001c270bc010900406806,nd 0x66500400c0200420 0x80dfa0547d2442411c92240271541e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h2 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030088a0040f 0x290102c004360f0471f8a2648280185e1fc3d09c1e05469,nd 0x60140400c02005ac 0x200711c48018240540116c2e0b404,nd 0x18050102a00c5500801 0x2a178900388e0b81e0b048018320945b064150602411c8d,
  nd 0x6014040540300409 0x5512c070f41e1a42c12427,nd 0x60140400c0200590 0x8b892090368b4080782c0100600415,nd 0x18056500400c020040c 0x708d0102c0680f01c8824091155440bc1e0545b0c84709046,
  nd 0x18040a803064020043a 0x39002401e2345526469150470d4881784b2742e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h3 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c02004c3 0x2402d12036020070904701827200010542e0b004,nd 0x667c0400c0200421 0x2341f42e0da3301c472400107824,nd 0x60140400c0222c21 0x6986c240d81e0200705447,
  nd 0x601003008012cc29 0x73248690b82c120070041e,nd 0x1805010031940200559 0x2e4b0351542d1a45b1780e0b03309c4809407,nd 0x60140300801031c8 0xb42e1c85b090460c847,
  nd 0x1805010031600200457 0x185e11c270d01e0d4331fc15,nd 0x60140400c02005f1 0x24869020060b004078270042e09007,nd 0x180506c2a00c020040c 0x1c89012007178911cc690682f0185b0c84709046,
  nd 0xa70140400c020040c 0x2d1c82e0903605407,nd 0xa70140400c0200438 0xb42e1203675c1509007,nd 0x60140400c02005fe 0x1ac900200711c73078040b027150011a42e0bc06,
  nd 0x607c0400c0222801 0x198a1a4360901501c1e,nd 0x180508c030e4020041d 0x5f2445e13c69240470bc9209073018492244b,nd 0x501003008015a43a 0x2405e0f45411c0612453004361747d16455
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h4 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010031921500801 0x7c1e24120047038550b87f0cc150047e,nd 0x180501003294020041d 0x2f01c4717c901a42e0902c16c2d250060d815,nd 0x60140400c39008010943c 0x1cc2d0782412c89,
  nd 0x60140400c191606800801 0x1e0cc351a40e1f827,nd 0x18050102a00c5000801 0x198370b08e54c2e0795209c360185b03c481a41504c3e234470c824,nd 0x501003008015a573 0x9c85911c7b0183d1e4010d87d17455,
  nd 0x18050102a00c022dc01 0x212203f0b04523a460b81e9149201843234470543c120460c824,nd 0x60140400c02005d9 0x690bc080b81e11c3201807038370900403c01,nd 0x60140400c02005de 0x20710b8721c0470c8060bc07038370b40403c01,
  nd 0x60140400c02005ae 0x1c8081c47011c0616c3200415,nd 0x60140400c02005f7 0x1a473020040b84b004060b407,nd 0x1805010031b8ca00801 0x352401e1fdb20f067010270bc7e01c19,
  nd 0x60140400c020062f 0x22069020070b82d0104709c010901512006
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h5 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c0227c47 0x730d82707855,nd 0x667c0400c020043a 0x2e23404220901f43d150470784914c0109055,nd 0x60140400d1a00801 0x20060b0041f6571fe56056550780101c7e,
  nd 0x60140400c320040f 0x2d12090220692482c020040b827,nd 0x6014040a803008010840f 0xf03611c280b994090481a41e,nd 0x60140400de300801 0x202e0b01e0902816c060100101c19,
  nd 0x6010031600200421 0x921a436078ae090070d00809c15,nd 0x18050100300801020ef 0x4302d078062346906c540e12311c370f82700415178360b007,nd 0x60140400ca800449 0x690901e0d815,
  nd 0x60140400c02005af 0xb4480200711c060042c0542e16c04,nd 0x1805010033ccdf00801 0x2510b048176531565211c0603c0416c150f49300425,nd 0x60159400c020041d 0x5f0180724891678735159f09047,
  nd 0x60140400ca800429 0x1cc361a427020010541e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h6 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010033440200429 0x2e11d3324c4509c011207d090920b01e0b4041f8071548005436,nd 0x60140400c0104051 0x2c0c868094450540f,nd 0x67f00400c3900801 0xb88d010471d0690bc1e01c4b,
  nd 0x60102a00c5800801 0x11c90370a0054d9090d80787f,nd 0x60140400c19158020043a 0x990d45e15047054bb0901b,nd 0x60140400c02005ba 0x2c1200811c4f0041507804,
  nd 0x6014040a8030080103029 0x2482e11c480d8690c80f068241541e,nd 0x60140400c02004c2 0x90361b472020711c0470182c2002700415,nd 0x1805010030080118c25 0x911503d090270040f11455240720785d0b473248070bc470b006,
  nd 0x60140400c0200634 0x480204d0b84911c060f42d010010383f0f007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h7 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180531c0400d3700801 0x480785e13c040a00611c2712c92,nd 0x1805010030e40245001 0x210730903609c8a0b84b22404004071243f0b4020b04c054692001e,nd 0x60140400c0200593 0x2c1200811c4f0101507807,
  nd 0x60140404c030e40200425 0x90248490907312c890b41e,nd 0x60140400c0200557 0x2203d248691f4081504701849128040b02e14c010548015407,nd 0x601003160020043a 0x178041f4d7358a01cc1e0cc9d2005509c6905435,
  nd 0x6014043700306402 0x3b05e220060b01b004460f815,nd 0x180501003008012c025 0x244540f47309c0124c25078360b4240542f240470b006,nd 0xa70140400c0208801 0x7987d1542e75c480b4360901517407,
  nd 0x1805010033581900801 0x1d2004706c24010480b80e0cc340040705427,nd 0x60140400c0278001 0x81c07111c0600472090040c807,nd 0x1805010036780200421 0x1cc2e0783c0b45501c482447e11c280b03d0543600424,
  nd 0x60162c0100300801 0x801c470187d154040b02e0d81500424,nd 0x180501003310020041d 0x11c5f054070b8901a42d0b0061244b
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h8 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030fc020043c 0x2d52486901c062342c0902d12c1e,nd 0x6014c600c020040f 0x2d1202e0a00611c6924827,nd 0x60140400d1c00801 0x201e01c1a1782700448090060b00405436,
  nd 0x60140400e1400801 0x154080d8800cc471fc061203c0bc040640101c7e,nd 0x6016720100300801 0x801c47018481781a0102c09c010903607815,nd 0x60140400c0200477 0x3624827020060b0041fc4707807,
  nd 0x6014cc0100300801 0x80b84701905178040b03e09c4306c15,nd 0x180400c390645800801 0xa0274d31cc1e178330382e09c151a4d2,nd 0x180501003064020046b 0x2c1201e1cc812d01d2e83311c1b0d42e01027004800540e,
  nd 0x1805010036480200421 0xb81e19c920647301c911fc3d2202c120690542711c24,nd 0xa70141b0100300801 0x2e5682d120690903605407,nd 0x1805010033d0020043a 0x1e14c54170040b05e0fc0e5a02f018891a42e09c4709007,
  nd 0x180531c0400c0200421 0x240ba400b44801c8c1cc921fc150185e09c4707855
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h9 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c0278801 0x202e00428018040b45517827150150b007,nd 0x50128200c3900801 0x4d11c59b700112c360b42c1a449,nd 0x18050101300c0200416 0x12c27124730902c0b42f0541e,
  nd 0x6014043840300801 0x80b004af47309c0109006078071a44805436,nd 0x60140400cbc008010840f 0x11c361a428120240f427,nd 0x60140400c02004b0 0x240360b42f0201e01c2411c061c027200010542e0b004,
  nd 0x1805010030646800801 0xb01e0d473074b82004706c330b469004071f0b3,nd 0x60140400c02004b6 0xd81e092200203311c0609c8001015,nd 0x180501003008b70042c 0x2e0789410c470c8211203f0b04611473090060543c,
  nd 0x60140400c0200554 0x240541a4550204a010470181e1242e14c01054800b007,nd 0x180501003064be00801 0x4f0b42c0744911c1b0f4480101e038010540709c4d,nd 0x606005010020040a 0x144811c880043d00807134550bc2c,
  nd 0x180567c0400c0200435 0x5a234040b01524455078072414711c5b0900f094010f493,nd 0x1805010031600200451 0x31200320383c03c340d4241fc331a42d09c15,nd 0x60140400c012780f 0x690b448764360542e01027,
  nd 0x180501003008012c05b 0x272020f078240b02d0d8151a43d,nd 0x1805010032c402004b0 0x78240b4150bc482400109c2c0d880
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h10 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030e48600801 0xb5c8ab582e12c890102c0544900427b54690b4070fc0e0782f,nd 0x1805010032b8020040f 0x291f8470a0040b02f0045544073064360b41e200270f007,nd 0x60140400e1800801 0x1bf1cc080d8151fc06700040b0551740101c7e,
  nd 0x5010030097400569 0x1e4470183d244011f5429e2770d85d15459,nd 0x6010030084808429 0x691f4731543601c1e,nd 0x1805010031605600801 0x17034314332803507806054471747e0907f,
  nd 0x60140400d1500801 0x730200111c06010800d81e0906e0b03800c270546d,nd 0x6014044e00300801 0xb08080b0040180109c920541e01c881204b,nd 0x181f010030dc0200429 0x2202e11c921cc690d8481541e0b42f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h11 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180501003008010a4ef 0x73ae4540188d0b42e09c011a4361202c1783d07847,nd 0x1805010030087e23801 0x7da328d2444706c900f4731542e1fc150047e,nd 0x1805010030e40200473 0x882444f10c47228900b84917c040b0732482d07815008890fc4b,
  nd 0x6014049700300801 0x12c089f047018040b8011a489054070b449,nd 0x6014b400c0200489 0x690d81e09015,nd 0x60140400c0227c01 0x55090840d8081f40700447018040b0440b8030782720015,
  nd 0x180501003008cf0040c 0x7092068040b04a01c691583211c2503c01078550b48005445,nd 0x609c0400cae00801 0x731a47e004070d82e07827,nd 0x1805010032a4020045b 0x78242000409c15,
  nd 0x60140400ca900801 0x80cc470182c0d41e090040542720036,nd 0x60140400ca800801 0x551a4080040711c060102c2001e0906e0d8380b80305427,nd 0x1805010030dc5800801 0xd0a02743534491200040cc732201e0187e090151a42d11c7f,
  nd 0x60140400c02005ea 0x24020470182c010272001507807,nd 0x601003160020042c 0x471206937c1e1cc9d1fc2405435,nd 0x61640400c5800801 0x1a42409c15,
  nd 0x18050101300c3f00801 0x62342d12c360b02f0541e,nd 0x60140400c192a001 0x69078241b81d0201500427,nd 0x180501003154020041d 0x5e240691cc0711c5f0642a0d41803888250060045b09415,
  nd 0x60140400c360049e 0x551202e758150102d0d827,nd 0x60140400c390640200416 0xb04909c3d154012002d07869,nd 0x60140400c0227c21 0x691f4240d81e09c0801c15
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h12 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x609c0400c02004e5 0x60b04b0b44f004480d81e,nd 0x1805010030087e0043a 0x5e0785f0bc040b0370385414c7d2443d11c1b124010b89205455,nd 0x601403008012d48c 0x690d81e05424,
  nd 0x1805010033d002005e9 0xb82d120270902f1a47f0780611c07,nd 0x5010030e4020044d 0x11c010d85512c0d01c69268491d02f,nd 0x501003008015a420 0x1fa7fdf60d8470183d154011f87d1645d,
  nd 0x60140400c020064f 0x730b4081204d0b8490184f01028004150f407,nd 0x1805010033d1e800801 0x78270bc690b80611c070907f,nd 0x1805010031b45800801 0x9d0ccce0d4470f41e01c341fc010547e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h13 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x5010030e40200673 0x1cc690bc070782c,nd 0x180501003008d000447 0x1fc7e0d8071cc540b02d09c8007855,nd 0x501003008015a56d 0x1f48398c59154470183d2080117436,
  nd 0x60140400c0200583 0x813447224060b0490041507807,nd 0x501003008015a56c 0x13f9da751647d11c060f4010d85d15479,nd 0x60140400c390fc1900801 0x1b220472342c0b41e2244b12469,
  nd 0x6014040080103167 0x320d85501845068040b0070040f,nd 0x6010030e40200446 0x1a40c11c740bc4b0d807224010100b1241e,nd 0x6014030080120829 0x1331805b17c2c1206901c9024806,
  nd 0x601404140010300f 0x480bc02190320100f0dc2c,nd 0x6014e70100300808 0x1221a4010783e018360541b,nd 0x60140400c0200492 0xb0080b80616c3200415,
  nd 0x18050101500c3f00801 0x623427220470b0490b41e12c69
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h14 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180501003008019080f 0x291f8270f0470a0250100f0042e090480b4370d83d0540e,nd 0x1805010030e46e00801 0x1b01cc7f0d48a6d04b224040b0800b43309c7e1a41e0d8070fc0e0b82f,nd 0x180508c03008010743a 0x19e17c2f14c542445e1cc8911c92090903f806,
  nd 0x60140400da200801 0x8134470180112c2c0541e01c49,nd 0x601404008b80040c 0x3c0b032054040040803c3f,nd 0x601404148020040f 0x2c0c8040200703c3c09c37,
  nd 0x60140400c7400801 0x202e078280180409c360b01500432,nd 0x1805010030080118c29 0x1204709c0103c450b8730b4721a4070b02f07880,nd 0x6014040a8030645500801 0xe1205b060242744706c8d06415
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h15 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c0233401 0x48154900204d01c4911c0609c01130240d880210150b004,nd 0x180501003008012c029 0x3611c27004930b8251cc240b42f0542c02c801203d07807,nd 0x180501003008012c049 0x164470049309609078240b02d0d8151a480,
  nd 0x60140400dd100801 0x69020360b81e01807038370682f090040040f,nd 0x6014040e4020040a 0x511c481542f0d80712c2e004490082c,nd 0x609c0400c02004b3 0xb09201c691cc011202d0b81e,
  nd 0x180567c0400c020040c 0x701a234040b0070f490244550bc1e054470c82503c0109045,nd 0x60140400c020c00c 0x1c8240d82c020040542e,nd 0x60140400ddc00801 0x48020360b81e11c0601c0e0dc320bc040040f,
  nd 0x1805010032940200425 0x2444d1544909c0124c250b9490d8907b02d11c2c018240542f,nd 0x60140400c02005fb 0xbc2c1200811c4f0040407807,nd 0x180501003008610041d 0x1a47311c5f01c6b1c4720902c0b4360782f1200601015,
  nd 0x1805010030088a00487 0x2c1cd901209028991018891fc5e0780405469,nd 0xa70140400c0200409 0x1a4361f4550b8241202d05407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h16 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60111100c3900801 0x41cc2e2242d07869,nd 0x60100300a4900421 0x1cc071a4360782e,nd 0x60140400c02005a1 0x8c87d078240da310207e11c060b0042002700415,
  nd 0x1805010030dc020045b 0x730d41e09c363a8910cc470b00420088054061a424,nd 0x18050102a00c5200801 0xdc8e0b81e0bc2c0185b03c320d8071a44823447,nd 0x607c0400c0218401 0x2c0b4241c82f0d81e05407,
  nd 0x6010032a00108429 0x691cc360b81e,nd 0x60140400c0200503 0x321c8081c42e1c047018250383703c0105445,nd 0x180501003008d00041a 0xbc7312c47054070782d09c531a4900902c01854,
  nd 0x6010030080108429 0x1cc360b8070041e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h17 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030e40221001 0x9111c8a0b85f0100601c891244b0b0690541e,nd 0x180501003160020040c 0x1c278800c81a010070d834078350907f054690b40f004271f833,nd 0x18050100306402004ef 0x1202d078900188d4303e10c691501d42c470381b1782c09c0105407,
  nd 0x1805010030c8020041d 0x11c4b17c90054070b8a61a42d0b1ae248550182714c54,nd 0x1805010032a40200429 0xb847004930d8251cc240b00401c271a4800541e,nd 0x67f00400c020043a 0x730b88d010901ac4707892150690bc07,
  nd 0x60140400c6500428 0x1e1205b0f43609c2c09407,nd 0x607c0400c02004d3 0x11c810b073120011542d0b83607807,nd 0x60140400c6d00821 0x1a6070d41e090361f8470200705401
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h18 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x18040a8030e4020043c 0x970691cc902248d0b82d12c1e,nd 0x5011bc00c3900801 0x92c9240360b4150b069,nd 0x6014030e40200488 0x2c078071a42f01889,
  nd 0x60140400caa00801 0x8200070cc470180f0dc0e0d47c16c150b00101025,nd 0x601404008d00040f 0x154542403614c1e0102c02027,nd 0x6010030080108568 0x22c1f62b1cc060f4360b8070041e,
  nd 0x60140400cbf00801 0x500f4081208001c3311c0603c04094240d8370380107815,nd 0x609c050100319401 0xb01e01c5b1a44809427,nd 0x60140400c02005ed 0x900811c890182c09c011c01507807,
  nd 0x15c0140400c0200435 0xb84811c5b0d80f094010b493,nd 0x60140400c020050b 0x72020710b870068060b02700415,nd 0x1805010030080107416 0x1a4271302d0b04913c472404b054071cd9607806,
  nd 0x601404370030080c 0x90080101a0182c0d815,nd 0x60154e0100300801 0x204701d201a4040b01b018010f836,nd 0x60140404c030081e 0x1dce1d073090360542d0b01e,
  nd 0x18040a8030645800801 0x3701e364472742e280150907f,nd 0x601404054030040f 0x2d0b04b02004078491a427
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h19 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400e1500801 0x9040820047018041f0151fc1e004070cc7e,nd 0x180501003008d000421 0x2419c2e06407120731505309c2c02c801542f054010782d,nd 0x60140400c020d473 0x11c902480416c1525088,
  nd 0x60140400c7d00801 0x20800d047018041f4fb3e8352740101c690cc55,nd 0x607d3b0100300801 0x1712406911c1e0903601c15,nd 0x1805010031605500801 0x2a2005b060342fc1e2747f280040b0350b80e09c15094191f8331a4be,
  nd 0x180400c19160020043a 0x1cc5e0382e1a455358a00cc9d0d48009c15,nd 0x18054ec0400c02005ce 0x2c151781209101073078905e84705469,nd 0x60140400c020059c 0x480c82c0201e0b847018250383703c0105445,
  nd 0x18050102a04c0300801 0x23ad1010060b08d0b88c0d8470541e0902d,nd 0x60140400c19154020042c 0x240d494038150601b,nd 0x1805010030088b22801 0x2880617986244901a4071fc470541e,
  nd 0x1805010030080107967 0xd847019bb004550b81e1fc7e054487043d0b007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h20 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c02005b3 0x1205e0b4730d8080b82401c1a09c01054060b004,nd 0x18050102a00c0234001 0x2d1505309c48238470b088018010b88d694730786909055,nd 0x60140400c191c801 0x178270181d0201510c1b00447,
  nd 0x6014046c00200435 0x2d12047090150b85b0b094,nd 0x6016360100300801 0x80b8470102c805fa018011f44306c7301c9209055,nd 0x180500c37008010842d 0x2e154911fc481a4730b42401847,
  nd 0x60140400c7600801 0x5f4735f0080b004018150780109c36,nd 0x180501003008011fc29 0xb8920d8320049311c250185f1205b0542f178550b01e,nd 0x60140400c8d00801 0x18d630080042e018040b01e0d89209c4701c7f,
  nd 0x1805010030095500421 0xb83c0b41e01c481f82411c360042c1380420015,nd 0x60140400c0127825 0x525ee758552483612015090470b827
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h21 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x18050100306402004b0 0x48078240b42f0d8ac0740711c1b1a4930b82c09427200010540e,nd 0x60140400cf200801 0x4ac0820047018041cc0107807248270cc69,nd 0x62f40400c0200416 0xb4881a43d0b027,
  nd 0x601404008012c00c 0x240d81e0102c02015,nd 0x6014c600c0200408 0x154690b83e018480b42706c47,nd 0x18050102a0540300801 0x2723adb010470182c2342e1241e0b42412c69,
  nd 0x6014040a8030e41900801 0x1789d0381b0b84b2248d1202d0901e11c69,nd 0x18040a81300c3900801 0x902248d0b82496c4b1a4730b41e,nd 0x60140400c02005a9 0x80b84801c4716c060d80f0dc0e0b40109404,
  nd 0x60140400cca00801 0x82003311c060f0351209009c2c0100101c19,nd 0x6014030080110841 0x4b0b06907889
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h22 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c011285b 0x1a41e0907e05436,nd 0x1805010030dc02004ab 0x2e09c360b4911fc470b0041201501802200690fc24,nd 0x601003008010d046 0x6b1a47d030470043601c54260530bc550780b,
  nd 0x60140400c5300801 0x481bc731a40811c060b004200360bc150780109c6d,nd 0x60145d00c020045c 0x480b0060c85b06815,nd 0x61800400c0200414 0x240bc720b015,
  nd 0x60140400801030c1 0xd81e11c450c8040b0070040f,nd 0x60140400d3300801 0x80042c0181e01c4b,nd 0x180539d3b0100300801 0x915e407568692405e11c06078240d815,
  nd 0x180539c0400c3900801 0x22ade0b85e0102c0b44709006124362241507869,nd 0x180501003008011cc3a 0x782f14c5f0102c0085e2643f15091220431cc4b09c47240920542e,nd 0x1805010037180200425 0x2444d0904909c0103c451cd490b8551742d11c2c0189024807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h23 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x18040a81500c3900801 0x240892342e0782d12c69,nd 0x180546d940100300801 0x2468301c882428109c470d8922301507824,nd 0x60140400c020055f 0x8a07d0903607a270207e11c060b0042002700415,
  nd 0x180501003064a900801 0x351201e0901d0cc4706c040b8012000e05427,nd 0x501003008011343a 0x6b1a4991504703453004360bc7d01c55,nd 0x6014042943700801 0x11c2e240360b4480542c09069,
  nd 0x180400c19160020042c 0x6911c2e37c9d0d4241fc15,nd 0x60140404c030080c 0x240b41e020040b015,nd 0x60140400c370645800801 0x9d0907f0cca011c8806c2d24815,
  nd 0x60140400c02004ce 0x2421036020470182c0b80105480,nd 0x60140400dec00801 0x1cc08004060102c078690b80709027,nd 0x60140400ca809801 0x691cc0109c360541e,
  nd 0x180501003008012c089 0x21701a16078240b02d0d8151a488,nd 0x18050100300801078ef 0x1cc690188d1502d1fc2e120921f8150b05e07807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h24 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030087e00481 0x2c12018244551cc9016c4706c1503c3d0109300425,nd 0x6014030080120828 0x601202c17c6901c9016c06,nd 0x180501003008010d568 0x5911c060d80f0043d24c5a4e45b0102c094154e05507807,
  nd 0x180501003154020045b 0x35078240a8330605b038801a42d09c15,nd 0x18050100300801020e5 0x182d0b06906d160e0880f83711c4f004151203607807,nd 0x60140400c020059b 0x248080b81e2404716c060900f0dc0e0f40109404,
  nd 0x601003008011183a 0x6b1a45e0107d03099150470780b14c011543601c2f,nd 0x15c0140400c020040c 0xb87211c320d82503c010b445,nd 0x6014043981900801 0x351a42e2742d0b02405427,
  nd 0x601404490020040c 0x120320b0730100811c15,nd 0x1805010033cd1a00801 0x9607d95c470183d0b87f958151545d0047e,nd 0x180501003008016ec29 0x1a42e16c0103c4511c060b0480c8071542f0901e,
  nd 0x60140400c02005a3 0x54240550200411c06078490b853004150b007,nd 0x18050102a00c6e00801 0x2f239b86c8470188d1207e6d5010d81e01c4306c2e1a47f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h25 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c02005b5 0x1200807807224060042c0544716c04,nd 0x60140400c0200525 0x27222c10c8920201e0b80116c0400c0610c440541b,nd 0x6014c70100300429 0x2724808004470181e,
  nd 0x1805010030087e00638 0x2e0b4481f4910904706c900f4361547e00415,nd 0x60140400c0261001 0x2004018490b801078541785514c150b007,nd 0x180501003008012cc25 0x912404d09c01178240f45d0b42c248071cc4707806,
  nd 0x6014e70100306402 0x40d021781e0180106c360f815,nd 0x60140400c02004de 0x220360202e0780709c0411c1506c4600c060f838,nd 0x60140400c021cc0c 0x882405b0c84701015,
  nd 0x609c0500c0200482 0x1805f0b007240061209216c69,nd 0x60140400c0200497 0x86b5ac0b8062245e0102c09dab004a6240471a407,nd 0x1805010030080115c5a 0x2e090480b4061782711cbd0547f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h26 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6014040e402004ef 0x1e1a45423406010082242c,nd 0x60140400c029c401 0x2c6020060b004224011a45e1207f0544707807,nd 0x24d0140400c020040f 0x220690b82c0b43d09c48,
  nd 0x180400c02004b008429 0x2180b8730d82f07869,nd 0x6014043100200435 0x240481a4150b8270b02d,nd 0x601404008011fc0c 0x902c0d8140545f010060201a,
  nd 0x6010030e402004e5 0xb0881a406010082241e,nd 0x601404008010283a 0x691502f01402240471543601c1e124530042c,nd 0x60140400c1914001 0x270c8240dc1d02012054110040f,
  nd 0x180501003064020047f 0x2c1200617c3e10c1d27c3501c1b178930542516c0111c0e,nd 0x1805010030086100425 0x912404d0f427004551f871560720d82d0b0241cc47078060542f,nd 0x6014040080d0300f 0x18c480f4370b03f188070083c,
  nd 0x6010030088a00421 0x6962c240d81e01c0602015,nd 0x6014042640300801 0x8018040b89069c270048911c070b469
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h27 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180501003008010840f 0x291f8470a0040b0010f02e079be090480642d01c270d83d05480,nd 0x60140400c020503c 0x1cc2c0b41e,nd 0x1805010030080105025 0x2447309c011bc70240720786d0b42c0904705406,
  nd 0x1cc0140400c020040c 0x1c82e0902c0d815,nd 0x1805010030640222801 0x288690185e0f81d2841b038550787e004430547f11c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h28 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x5010136f00300801 0xb2408090360b415,nd 0x1805010e400c0200630 0x2e1502d2206909c1e12c2c0184724848,nd 0x1805010030dc0227c01 0xab8550788409c36246ad0b4470102c220060fc48008730551220024,
  nd 0x6015a00100300801 0x200711c061f4550102c0b8010901e0d815,nd 0x60140400c0200612 0x88120690222301c4701804004020d82e0f437,nd 0x601404008012c014 0x901e054700b008,
  nd 0x180501003008012c04c 0x4814c4e11c6d004930941e240240bc150b4360b080,nd 0x6010030086100414 0x240782c1c07102015,nd 0x60140400c0200551 0x1404f1382c12008124470184d0041507804,
  nd 0x6016080100300801 0x20470b004078060047d15473054072209026454,nd 0x60140400c0200637 0x2047e8921f4080b847018040b0360900115407,nd 0x60140400c028c801 0x480202e0d847018550f02d0100106407,
  nd 0x60140400c19154020046a 0x2c1a4350b433,nd 0x60140400c022ac08 0x154690042e0901509c36,nd 0x60140400c0218401 0x1c8730d8081c04701827004241c42d0b02f0540407807,
  nd 0x1805010dc00c02004e2 0x2e0b4241201e0bc2c0d84601815,nd 0x601003160020045b 0x1e090800d00809c15,nd 0x18050100300801078c1 0xd8470042d1207f1f82e0542c0cc3d07807,
  nd 0x1805010030dca800801 0x1541e1b89182c7f11c040b0880187309c36200151a43700824,nd 0x6014041540200451 0xb0240501708c2b120180380809c15,nd 0x1805010030080103029 0xb847094010b44507032068040b07203c070d8151542f07880
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h29 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030088b005b5 0x2c12091078905445b1a40411c15,nd 0x18050113000c3900801 0x2282e010240180711c490d8890b01507869,nd 0x18050100300a6e00429 0x1cc2e154011a43612054018270b05e010472481e,
  nd 0x60140400c0200669 0x882407d0205411c061243d0102c0b8530041515407,nd 0x501003008015a571 0x7d1544722c0616451004362405d0f452,nd 0x60140400c020050c 0x2d1cc081342e124280182c12c1509c07,
  nd 0x60142a00d2400801 0x2e0bd70068911cc695d9751780612047,nd 0x60140400c024b001 0x8134470180112c4a0b0492001507807,nd 0x60140400c5000451 0x270c8241d81103c0e0dc0805441,
  nd 0x60140400c02005c9 0x12036154081ac470182e004040bc07,nd 0x60164e00c020040f 0x2d1202e0a0060b06924827,nd 0x180501003008d00041d 0x471cc4b2485f05407078690b42714da52402c01854,
  nd 0x60140400c3936401 0x271cc2c078071a42f,nd 0x601404294020040c 0x1c82c090040b8080d815,nd 0x1805010032941900801 0xd41d01c4706cab0b869090800b4930b02509c010bc0e05436,
  nd 0x6010030e402004b3 0x730b0690bc8901c040201e,nd 0x6014040e40200463 0x731a42f01c040201e0b072,nd 0x60140400cf300820 0x7d81e7f82415436054060f47e17401
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h30 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6010030e40218401 0x1cc89010081c82c1c4150bc1e,nd 0x60140400c02004f7 0x42808425083dc2e11c5e0102c41c070900106c06,nd 0x60140400c39064020041d 0x5e17c900547311c6906c8912c49,
  nd 0x60140404c0300814 0x901e1c0080b015,nd 0x1805010034a0020041e 0xb87e090152442c1208801c061fc470782d,nd 0x18050113400c3900801 0x2282e010270180111c492242c0bc920784b,
  nd 0x180400c39064020045a 0x3242e398e50b44809c151545e038351a433,nd 0x1805010e44e00300801 0x784f1202e0b00611c4b09c92,nd 0x6014040dc5500801 0x11c2c09048054180385b,
  nd 0x1805010031540200429 0xb84703c3624c010a85b0602c038480b41e01c270948005419,nd 0x6014030085f0045e 0xc82411c2c06815,nd 0x6014040e402004b0 0x731a415010080782c,
  nd 0x1805010030080103168 0xf45901825004450715e068040b00f01c361542f07815,nd 0x18050101500c020041d 0x4717c73054072481e6a4271a4060b42c1244b
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h31 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c020053c 0xba2e70d82724808078010b00400c0610c440541b,nd 0x60144000c3f00801 0x1e0b0242244b,nd 0x6014040e402004c1 0x134470d84b07801010081242c,
  nd 0x1805010030083000425 0x2447e24c4509c0115490a642e524360b42c11c0605424,nd 0x60140404c030083b 0x1cc2d0b01e,nd 0x1805010033cc0200627 0x2e0b448964361f42411c060f47e004550545d,
  nd 0xa70140400c020041d 0x69090a60b8480b43605407,nd 0x60140400c0200416 0x12c270204d11c060b0492001507807,nd 0x6014030082600482 0x600b05f2493201d314c0482400616c69,
  nd 0x60140400c191605500801 0x1527435038331a4be,nd 0x1805010030647d00801 0x274fa074fb2003411c1b038330d42e004071a455,nd 0x601404054030f401 0x784b0b42c1a449,
  nd 0xa70140400c020040f 0x552482e768241202d0d8150f007,nd 0x66500400c020041e 0x9091054472407f07892,nd 0x6014e7010030081e 0x1dd274473090690d8150181e,
  nd 0x6010030e402004d3 0x11c4b0b03622401010081241e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h32 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c0228801 0x1204e11808a881e11c06010010b04503c15,nd 0x18056500400c020059a 0x2c15288a2491220041cc550782711c9209090,nd 0x60a8030e40200424 0x11c551f45e240731202d2244b,
  nd 0x180501003158020045a 0x3242d120270d8c80545c2ec240b80611c5d,nd 0x1805010033101900801 0xd41d0384706c2e12c800b4670b019004690540709c49,nd 0x60140400c0200622 0x82481e0b824054040b006004431fc1b1cc07,
  nd 0x60140400c02005a6 0x921a40801c470182c0548009c011202e0b404,nd 0x1805010031b8cb00801 0x61781e0bdb211c7f09c4306c7e01c5d,nd 0x1805010030082600463 0xb4481a4071c8471cc270b0330bc1e0040f1142e,
  nd 0x60162b0100300801 0x20477a9e91cc040b07d15406004920d81501c24
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h33 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6014040e52800801 0x11c040201e0b04b,nd 0x60140400c0200529 0xb4241b4690201e004470182c010032002711015,nd 0x60140400c020052b 0xb202d0d80801c1e090470182c010032001509c38,
  nd 0x6014037fc020040f 0xb04809c5b06428018870f007,nd 0x180400c370080108429 0x2e8ec920d86922055078480bc471cc0b,nd 0x18050100300826004b0 0x902d0d82f054471cc270b0482001e004930b825,
  nd 0x60140451c0300801 0x740211801c47018040b8271c0150042d0d82f,nd 0x6014c600c1900801 0x2e274060b4480f83506c5e1a44309c47,nd 0x6014040080159c3a 0xfe1505e1543d01836078530042c,
  nd 0x60140456c020040c 0x40b8720c80703c010b045,nd 0x60140400c19154020046b 0x1202c2001503835,nd 0x501003008015a56f 0x7d78a6b9a859154470183d0043617482,
  nd 0x60140400c023500103029 0x1cc36068321541e,nd 0x60140400c39008220043c 0x25c0b01e1cc5d0bc240b449,nd 0x1805010031540200457 0x178182f40611c270a8351700e2209416c15,
  nd 0x6014040e52400801 0x4f0b8471cc150b04b,nd 0x64ec0400c3900801 0x2e2340411c901a4150784b,nd 0x60140400c02005e4 0x2c0202e07828018190900e0f03f0c807,
  nd 0xa70140400c020d801 0x1542e75c241202d0d81506407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h34 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c370089f00429 0x4722036120550782f09073,nd 0x180501003194f200801 0x78732005b1780e0b848248330940709c69,nd 0x6014045180300801 0x21130b81e01c6b1a40411c1b0d8060042f0f846,
  nd 0x60140400c0227c08 0x551a5120041e0901509c36,nd 0x60140400c190049e 0xd46912024074080b82705401,nd 0x60140400c02004a0 0x1202d130360204d01c4911c060b0022001509c37,
  nd 0x1210140400c1900801 0x351a42e2742d1202405427,nd 0x6010031600200429 0xd89209c7f004340201e0547e,nd 0x60140400c0200625 0x154810204801c470182c09c2e0b404200150d801,
  nd 0x60140400c191546800801 0xb0331a43509419,nd 0x60140400ca800409 0x15469090270041e0d815,nd 0x60140400c0227c5b 0x242101e09c8005408
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h35 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6014048b80300801 0x80180411c2e0047d1cc1501c8812055,nd 0x60140400c0200647 0x248730d8081a4040b0060042e09007,nd 0x1805010030e40222c01 0x244472289017c2e0102c0182d2244912c690541e,
  nd 0x1805010033981900801 0x1d0d44706c2e1a4242002d0102c0040e05427,nd 0x60140400c191540200467 0x602416c1b1781503847,nd 0x60140400c0200454 0xbc0811c0609c0407807,
  nd 0x6014045580300801 0x824847018040b8011a44b054070b449,nd 0x1805010033d1e300801 0x12069090280bc670105b0184701c19,nd 0x1805010032f8020041a 0x1a44b0bc470540709c2d0b0501cc24078061344f,
  nd 0x60140400c023400107429 0x13311c36240921cc5f1541e,nd 0x1805010030082200463 0x6f472078926ec2d1cc072443614c3d1b44701827241ba0bc2c0040f1145d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h36 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140404c030e40208801 0x96c7d12c891742c1242d078241cc69,nd 0x18050100300822004b0 0x854730782d1a4150bc9114c3d174470186d09c900d82c0049309025,nd 0x60140484c0300801 0x223c01c0411c8809c011cc2e0184809069,
  nd 0x18050100306402004e5 0x182d0b03e10c693c01d06c0e11c482201e13c0105407,nd 0x60140400c02004d5 0x1cc080cc47018270781520004,nd 0x601404154020040c 0x2c0903605017064370584806004020270540e,
  nd 0x1805010031b4aa00801 0x2ca78350784703c3d0105b0549300425,nd 0x180501003160020046f 0xb0480d0d01fc7307833010271f86905435,nd 0x1805010032340222801 0x2898f0185e63827630010d869054921fc1e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h37 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6014040540300429 0x12c7309c2d124080042c1a41e,nd 0x6010032f80200429 0x2713c3d0d82c004081341e,nd 0x6014043740300801 0x80b81e09c5e2200411c3e1184306c15,
  nd 0x6014046480200435 0x480901511c5b0b094,nd 0x60140400c02005f4 0x1ad6e0bc081a406224040b0270042e09007,nd 0x6015f80100300801 0x811c2c0101e09c0122073018072406926454,
  nd 0x181f014043900300801 0x60b81e0f42c19c2d0902711dd62484805407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h38 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030083d0043c 0x7c01c7311c931142cb54010b41e,nd 0x6014c600c0200435 0x248690b937178060684809c5b11c2d,nd 0x1805010030080108425 0x552447e2403d09c012482e078361742d120070904705406,
  nd 0x60140400c390645800801 0x2741e1a4152000e0cc2e1f827,nd 0x1805010030088a0040c 0x715b0102c03c5e01c1a0187f0d81e1a42d11c15
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h39 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400d3700801 0x8078010a00601027120920542c01c4b,nd 0x1805010030e4d800801 0x4d11c8a0b8890108001c331a4010dc0e12c2c1f01507849,nd 0x6014043800300801 0x480227f0b81e178470f81b010460b015,
  nd 0x60140400c0245001 0x480d824210082480711c060104400c1e0b02720015,nd 0x60140400c0275c01 0x690202f0b81e01801090040c807,nd 0x60140400c0277401 0x24836120081c07111c06078270042f0b4041c807,
  nd 0x1805010033f01900801 0x35074470390e0b87306c061782d0b0010f81501c431a44b,nd 0x60140400d7600801 0x4dc900202e0789201c060d80f0dc0e16c3d1740101025,nd 0x6014041380300801 0x209b11c060102e004740bc4b1c01501c2d1a449,
  nd 0x6010030086100421 0x720902f0d81e1a42c01c7102015,nd 0x60140400c020054f 0x6b470550206901c470181e0102c09c800d82e0bc01,nd 0x6010030044a08429 0x691cc360041e,
  nd 0x18050101300c0200425 0x24455178931142700473242960783611c060b42c05424,nd 0x60140400c0200483 0x1831a408224060b0270044707807,nd 0x60140400c0228401 0x55020470182e0102d09c36054800b001
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h40 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60100300801084d3 0x8112073888470b0360b8070041e,nd 0x60140400c020058d 0x248080b81e24024054060044316c1b22004,nd 0x607c0400c0233c01 0x1a47d00424154360b81e05407,
  nd 0x60140400c0200544 0x120901cc360bc08010470181e09c800042e0b007,nd 0x60140400cfb00801 0x2750d020800b834010730b0070d45e090690040606c7f,nd 0x1805010031585500801 0x2a174bc2ec0403806054190941811c5c0905b,
  nd 0x60140400c020058f 0x120080b81e018280042c0544716c04,nd 0x60140400c19008ab 0xd4691202409c1d0202e05401,nd 0x60140400c0200434 0x240691502f15408010470181e02c530042e0b007,
  nd 0x1805010030640218401 0x691c4720902d0b0481ac1d11c1b154040787e09c010542f03807,nd 0x60149600c020040f 0x2e12028018550642d0f007,nd 0x1805010030dcae00801 0x111154911fc040b01e0187309c801a42f0d80709047,
  nd 0x1805010032c40200421 0x2e078920919419c4801c2c0b404054011a48009c36,nd 0x18050102a008010300f 0x1840f230360f02f5703d0b08d1a4480c847,nd 0x60140400c6e00429 0x921fc731a4270bc7e0200107807,
  nd 0x18040a803064020045a 0xb8e73242d120271a4e40545511c350909d1fc1e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h41 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x61002a00c3900801 0x2e24447120692242d0784b,nd 0x60140400c0223801 0x811c060b0041f68d1fe8c0568b078011f807,nd 0x501003008015c169 0x9ba6d9b05511c060f491004821f4590d85d,
  nd 0x180539c0400c020040f 0x290f0470102c0064f938690783d09e4d0a0240185e05436,nd 0x60140400c02004ba 0xf4241383689008078470180400415,nd 0x1805010030e4d900801 0x8a0b84b2240420001124331cc2c09c1e01c3f0382d1a42f,
  nd 0x60140400c19008010743a 0x2405e1505315447054690d41b,nd 0x60140404c0300821 0xd8240b41e020070b015,nd 0x60140400c020046f 0x482407333c6902004200470181e0cc3c09c0103c450b007,
  nd 0x1805010031b85800801 0x274150cc7f0bc01078360d00709c7e,nd 0x501003008010d569 0x154470180f0049316c3d240251645d,nd 0x60140400c390646800801 0x120330b01e2002d12469,
  nd 0x6015d00100300801 0x80b847018040064b1201501c880a03d,nd 0x60140404c0300801 0x215401c47018040b836090270042d078700b015,nd 0x1805010033e4020040c 0x700f0102c1a4070b872068061205b0bc27154150c8470b446,
  nd 0x601003008017bc29 0x1cc920b86901c060041e,nd 0x601403008011fc2d 0x902e1205e11c0617c5b,nd 0x60140400c0285801 0x12088020150b81e11c060f42f010010383f0f007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h42 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180501003008d00045b 0x90151a4801cc540b02d09c2f07855,nd 0x1805010031900200633 0xb8350b4361207811c240382c154330647e00415,nd 0x1805010030080108567 0x551f847018010b81e8a8480f02d090070d83d0b015,
  nd 0x1805010037d80200421 0xb8072441e0902c120040183611c15,nd 0x60140400da500801 0x214a2488001d320cc470180f0dc0e1206916c360f40101025,nd 0x60140400c0282401 0xa6248086802e018040b01e004361a4471fc07,
  nd 0x60140400c0234001 0x200111c061242e0102d078901506909c53054800b007,nd 0x180501003008d000408 0x380dc470f84900415078b01502d0b0552002701c53,nd 0x1805010370645500801 0xb0c31204703804060150905b,
  nd 0x5010030080107969 0x1360d8470183d004551fdbc1f47e1645d,nd 0xa70140400c0200425 0x7d1542e5243675def0b4480901524807,nd 0x60140400c39064020047a 0x120800b0150783609c330b469,
  nd 0x60140400c0200479 0x3d0f31a4f202047018040b8010b407,nd 0x1805010dc00c0200429 0x1330b86924c4511c2700432ad406154360782c120460542f,nd 0x64ec0400c0200421 0x1a4240d81e5cc070209011c15,
  nd 0x60140400c0203451 0x63120621a08609c3c,nd 0x18050100306402004f7 0x3dc5e41d0a0750905447038060900106c07,nd 0x1f0140400c0200569 0x11c060f5e278dd6004591547d0d85d,
  nd 0x60140400df900801 0x811c010b0700541e0184b,nd 0x601404678020040c 0x480102c1cc470c80703c0109045,nd 0x60140400c027c001 0x2f0f4080b8240780611804004280383f0f007,
  nd 0x60149600c020d801 0x1782e7e006154280b46706407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h43 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010030e40227c01 0x210730903609c8a1f44b224040b0010b4490fc2e00869054552001e,nd 0x60140400c0298001 0x2006124040b02e0047d1505e0f49014c1515407,nd 0x16b0140400c0200569 0x11c060f491004361753d9d27315459,
  nd 0x6014040540300801 0x200111c060102e0784b054070b42c09c49,nd 0x60a803008010903a 0x1f45e240fe12088224551502e,nd 0x18040a8030e40200408 0x11c3746c2e46889234480b41e1a44b,
  nd 0x180501003008b800421 0x2e078070f07e090470fc360042c0f42d20015,nd 0x60140400c39064020045b 0x541e0d8270cc0e2002e1a455,nd 0x6014040540306401 0x1e0b04b01c271a449,
  nd 0x1805010033440234001 0xb4540782714c362402401c55200151a42c,nd 0x60151b0100300801 0x801c4701892a0e82a04040b03e06c010903607815,nd 0x6014040080102812 0x69150050bc9011c5514c010d8070b049,
  nd 0x6014040080105c0a 0x12005124470040201c5513c4d0b02f,nd 0x501003008018ec21 0x558407d8307e11c3d0046916436,nd 0x618005010030080103025 0x1cc240c81a0bc15,
  nd 0x6015c700c020040c 0x2e1c81a018480bc550902d,nd 0x6015ca0100300801 0x202e11c071ac481a427004040181a0902f,nd 0x18056500400c0200599 0x2f1a407244240549251073154882402711c1e,
  nd 0x60140400c02005db 0x4f0f42c12008124470104d0041507807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h44 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010031480200429 0xb84709445004320dc2c0bc2d0788003c270d807,nd 0x60140400c0222c1e 0x1d401c691fc1511c1e,nd 0x1805010032940208801 0x911345d12447018271f4550b8900d82d0b0011b493090250542f,
  nd 0x180501003008012c009 0x361100711c4309c3f49c1e0902d0bc2c1a48005401,nd 0x1805010033d81900801 0x1d0382706c06178bd0b81e0d0010f84701c430547f,nd 0x6010030080111811 0x1d02f1a40c12c47124010d81e01c0b,
  nd 0x6014c600c020040c 0x1a42e1c81a0184809c3211c2d,nd 0x18050100300801031c5 0x2e0b41c0540f0c81a064040f07201c360fc010782f09c0e,nd 0x64ec0400c020043a 0x730b88d0115a26488078901504705469,
  nd 0x60140400c0200628 0x155df758081f407018040b02e090150d801,nd 0x607d9f0100300801 0x11c7d240550042e0d81e01c24
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h45 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6014046c40300801 0x22ec11c2d0102e004460b015,nd 0x5010030096e00569 0x1e29a6681547d11c060f491004361645d,nd 0x6014040080103cef 0x1210c1501e234360b00600428,
  nd 0x1827010030dc0200421 0x2e1cc920bc7f0d8481a41e11c2d,nd 0x6015a40100300801 0x204701c1a0b02753c014dd4e53406010901784840469,nd 0x6014041e00300801 0x811c060b4040b82409c15,
  nd 0x60140400c020d4ab 0x920b82709048010360542d,nd 0x66500400c3900801 0xb88d2440411c88240920784b,nd 0x180501003160020040f 0x29200470a0040d8010d0351fc7e0b43c078071a43305427,
  nd 0x60140400c37064020045a 0x90e43242d12069054470d48806c33,nd 0x180501003160020041d 0xa01a49017c4701ca50d01e0d4331cc060047f1f815,nd 0x6014047f40300801 0x81cc0711c040b8011d02f1a470054060b44b,
  nd 0x180500c39008010742d 0x1aa2445e13c69090730b8480b49017c0611c2f12c89,nd 0x6014040e45500801 0x180b8270d448240150b0b503869
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h46 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c0200540 0x1a4550d8271f4080b8010b00400c0610c440541b,nd 0x1805010dc3840300801 0x2beaf42e1a4730bc2c11824018480d815,nd 0x609c0400c5800801 0x1e09c151fc361a4350047e,
  nd 0x6014042980300801 0x811c060b869054040d82d0b027,nd 0x18050100300801084ef 0x1cc06234541a42d0902e120920d8070b05e0bc1e05447,nd 0x6014030e40200444 0x289700474154690d82f01c0911c0612489,
  nd 0x60140400c0200541 0x551cc360202e01c2c0101506c2700c060f838,nd 0x607c0400c5800801 0x2a0921a4270d4360782401c15,nd 0x6014040080102811 0x480bc5502c051344712c490043601c2c,
  nd 0x60140400c190089f 0x5507824210270740805401,nd 0x60140400c0200605 0x240920d8086542e078060102800402250470f437,nd 0x60140400de800801 0x1650202c0100609d64090690041e01c7f,
  nd 0x606c2a00c3900801 0x480bd700b44724089178691cc4b,nd 0x6014040a803008010780f 0x2f0f0470a08d0b9bf1fc482201e,nd 0x60140400e2600801 0x12008124071344701804004500b4370543d00836
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h47 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60142a00d9e00801 0xb806244551cc2817a9212047,nd 0x1805010035140200429 0xb8470044803c45154730b02f0108009c1e1a407,nd 0x60140400c020050f 0x2204809c080104713c1507807,
  nd 0x18050101300c0200429 0x11c931142e09c01adc73090550102c0b42f0541e,nd 0x5010030080103169 0x15406094011141a0f49003c5d16436,nd 0x60140400c6200801 0x1cc48020800043311c060f0040641e0d82f0fc0e01c27,
  nd 0x18050a803008010d424 0x9115473018240685e2502d4dc485205b24047,nd 0x6014043140300801 0x22a611c060b82409c040d82d0b015,nd 0x60140400c0200505 0x2d1202c0204d0b84911c06064270383f0f007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h48 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c02004e3 0x48090368f4080780411c2700415,nd 0x60140400c02004b008425 0x240f492830481a415,nd 0x6014040a8030645800801 0x274241fca00784706c2e24815,
  nd 0x60140400c19160020046f 0x7848054330d40e,nd 0x6014040080118c0f 0x48240040782f0b0070043c,nd 0x601404008b70300f 0x3b120360e8040083f0f02c,
  nd 0x60140400cdb00801 0x80040711c060102c2001e1cc691b8480dc2e00827,nd 0x180501003678020041e 0xb81e1fc1512091090470a0730f42c01c7e00455,nd 0x1805010032f8020041d 0x881a44b17c470540709d981402d0b1971cc48078061344f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h49 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60157c00c3900801 0x11c2c0901e01c4b,nd 0x609c0400cbe00801 0xb0490042713c2d0f4360784d,nd 0x60140400c5000409 0x270c842054011042f03c11,
  nd 0x60140400c022dc08 0x4600441114150803c03c36,nd 0x60140400c02004f0 0x5e3bcee0202e2201e0900411c072500106c06,nd 0x60140400c021840103025 0x90550c81a0bc15,
  nd 0x60140400c390640200429 0x1202d09c0e004492002e07855,nd 0x1805010030e46d00801 0x3d134470d48aa7c890102c2002d0cc010dc0e0b84b1a41507849,nd 0x60140400c027c801 0x1a4550207d11c060102c0b8012001509007,
  nd 0x180501003648020041e 0x2e0787e24815244240f4880b0071fc471cc48,nd 0x60140400c220049e 0x7d155e47582e1201511c3609027
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h50 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c020053f 0x551a43602007090470182c1b804200030542e09c38,nd 0x60140400c020064a 0x20060b82d010470784f0041512007,nd 0x60142a00c021f801 0xb8480189115473178245201b10c47,
  nd 0x60140400d3600801 0x20060042c0541e01c4b,nd 0x1805010030e4f300801 0x12c4d11c0622a5d0b85c944040b02d078010dc0e154890f41517449,nd 0x60140400cdf00801 0x80b81e01c0603c370384816c150b00101025,
  nd 0x60140400c0236801 0x8115424210360204801c47018040b02e0041e20015,nd 0x60140400c022dc0b 0x120270d82c104200f03d,nd 0x60140400c191600200471 0x1e090a006ce11fc150d447,
  nd 0x60140400c02005b4 0x54408120072402e01824054011a44716c04,nd 0x14046f00300801 0xb28240b46905436,nd 0x6010030080116c5a 0x48090690d42727415,
  nd 0x60140400c020053e 0x2421036154271f408004470182c010030b84405480,nd 0x60140400e4300801 0x7d898731a40801c47018040b08009c550b80109036,nd 0x6010032f80200433 0x881a42c0f427,
  nd 0x18050102a00c0200463 0x2d6f5ba24807238721cc2c0bc06078481a4472342e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h51 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c0200607 0x691cc080102e0184b004150b407,nd 0x18050102a00c02004b0 0x2d854361a42f05424238730b0880181e120470b88d,nd 0x60140400c500040e 0x4c2c0c8151042f03c11,
  nd 0x1805010030dc020049e 0x2e75869054910b4470102c1203609c060088009037,nd 0x1805010037180208801 0x2444d0903612447018270b8900b42c0045503c4517407,nd 0x60100300a2d00429 0x7c073004920b8550d81e,
  nd 0x18050100300801084c1 0x7e11c3600448090730f02d0b8070b03d0bc1e05480,nd 0x60140400c191607000801 0x781b1fce0090472487e,nd 0x60140400c0200550 0x551cc081a42e01c040b01b0d8060f801,
  nd 0x60140400c022e401 0x120730f492020470182c0104909c010904a130362001507807,nd 0x60140400c02004ad 0x120691b8360200711c060b0800082e09c37,nd 0x60140400c02005ce 0x1cd78120901a57a15008010470181e09c01068150b007,
  nd 0x60140400c022ac0c 0x240b4361c84809c2e01015,nd 0x6014040e59e00801 0x134470b8011547312c240b049,nd 0x6010030089f08429 0x7d1cc2e0d81e,
  nd 0x60140400cac00801 0x6f120080784701880010361b82c0540109c6d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h52 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c020059a 0x1cc482428815008010470181e0a027004150b007,nd 0x1805010032940200409 0x691100711c4309c3f0d87d1542e0902c0b4010bc15,nd 0x180501003064fb00801 0x9d0d45e0750d200470d00e06c06004070907f,
  nd 0x60144300c3900801 0x1a44d11c011d05512c730902f01c49,nd 0x1805010032a40200421 0xb867064071201e0902c010010d88009c15,nd 0x60140400c390640200457 0x891781511c270386906c4b,
  nd 0x60140400c0200577 0xc82c0201e0b81a018250383703c0105445,nd 0x180501003008017bc0f 0xa4040b00111c28018920642f0f0071a43d09c1e,nd 0x60140400c0227c1e 0x1a47d1cc07090360542707855,
  nd 0x1805010030e47200801 0x1784f019816008a5fc2e124040b02d09c360784722415248370084b,nd 0x60140400c02004a4 0x1202c020330b88011c06064270383f0f007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h53 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010034a00200421 0x2e2483601c910b42c1202f054061a44707824,nd 0x180501003064020046f 0x78481cc6933c1d3408011c1b0cc0e0102c0d42e0f0270040f11407,nd 0x60140400c026a801 0x200711c060b02e0047d24869120802101515404,
  nd 0x18050102a00c0227c01 0xab8840d8272387d004920188d120430b847054550901e,nd 0x60140400c19154020045a 0x150b43303835,nd 0x18050a8030080103024 0x17890244731540616c461c81a090480c847,
  nd 0x609c0400c02005ef 0x6248071fc73004690b81e,nd 0x1805010034900200421 0x2e0787301c911fc240bc2c1202d0183611c15,nd 0x60140400c0288c01 0x1c57100805447018041cc2c1f47f09092154011f807,
  nd 0x18050102a00ca800801 0x6e23a0d0188d1205509c731a4150d81e0f82e11c24
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h54 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6014042440300801 0x22f00784801047004460b015,nd 0x6014030080182c29 0x1331a4731f42f01c9215406,nd 0x18050102a00c6500801 0x382c2392e0b81e11c060c81809c251203601d011784306c8d1a45b,
  nd 0x18050100300822004b3 0x902482d0b00724447018361343d1b4271cd351201e0045d,nd 0x1805010030640234001 0x78542c02d0740e11c1b124670b82c0640109c5514c1520007,nd 0x1805010030640200479 0x3d02d3ccf20741511c1b038350cc6900407,
  nd 0x18054ec0400c020040c 0x1c2408d0102c03c072441e1a42d0680616c3211c15,nd 0x601404004100300f 0xbc370c83f0b0020040f,nd 0x1827014043700300801 0x182e0782c24c4511c010542f0c83612046,
  nd 0x180531c0400c020040c 0x700f0102c01c550782f09c15068062485b0c84717846,nd 0x6014e70100300821 0x69864240780801c060d815,nd 0x18040a803008010203a 0x3747c904781e234481785411c552204b1a42e,
  nd 0x60140400c0200481 0x120080b81e16c47060060540f0dc0e0b00109404,nd 0xa7014230100300801 0x2e7ad440b4481f45575c920d81501c24
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h55 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c0264401 0x80182c010012487f0544707807,nd 0x60140400c02005b2 0x1a4081202e01c5e0682c09c010b4061cc04,nd 0x601403008010d4c9 0x2e1cc240c82d2504816c47,
  nd 0x18040a8030e41900801 0x470389d0b8f82248d2402d0785e1a44b,nd 0x6014040540309801 0x42c0784b09c2d1a449,nd 0x6010030086100431 0x241c82c0bc15,
  nd 0x1805010030082218401 0x901c4720b42c55c911b4470184d0f4271cc361201e004150bc5d0907e,nd 0x60140400c020046c 0x320b0080cc2e20047018250383703c0105445,nd 0x60140400c02005ee 0x1205e0bc08010060788909c010902e0b007,
  nd 0x180501003008011fc21 0x2e0782401c480bc060b05f0d85b1782d05447,nd 0x60140400c0234801 0x2d154080b847018270f02c0100106407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h56 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x66500400c020043a 0x2e23404510991f49122047078271509215490,nd 0x1805010031955800801 0x61205e0384709c4306c5c094071745b,nd 0x18050102a00c0200451 0x310382c03c3c1208e0b81e11c5e054060603209046,
  nd 0xa70140400c1900801 0x1a42e2742d120350903605407,nd 0x6014047cc0300801 0x811c060102e1d16c09c010b4891c01501c24,nd 0x6014048900300801 0x6fc08728150780411c270046b1cc48018072202f,
  nd 0x5010030e40200569 0x13447018014d836174552243d164901247d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h57 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x60140400c021205b 0x730d82707855,nd 0x1805010154a80300801 0x611c2d0b01e1246912c27,nd 0x1805010030dc0200421 0xb81e1cc920d82d01c911fc2c01048054062006911c24,
  nd 0x1805010390645500801 0x60c4120900b0350380409c151a4b5,nd 0x606c2a00c020043a 0x480bc555685e2642e220732249015069,nd 0x601403008011103a 0x1a45e1f40a02453004360bc071504715406,
  nd 0x6014044080300801 0x8aa42e11c060b4460100103c150b045,nd 0x60140400c370080112029 0x13311c4822055078730bc24,nd 0x60140400c02004b2 0xb4480202e01c4716c060540f0dc0e0b00109404,
  nd 0x1805010030dc9000801 0x1f50b891090470102c1540609c2d3ac480d8070fc7f0382f,nd 0x60140400c010249e 0x1a47d1542e1202409c010d815
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h58 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x601404390030040f 0x482202c020040a00611c27,nd 0x61a405010030645500801 0x2a16c150382c1a4800d42d,nd 0x667c0400c3900801 0x2e2340411c550047d12c3d2402407849,
  nd 0x60140400cfa00801 0x5e0d473020800b834018040b0270f84306c15,nd 0x60140400c6d0081e 0x35724071fc6905447078551f801,nd 0x601404008016ec0f 0x102c0f0070c80600428,
  nd 0x60140400c6e09801 0x6c4010bc1e1fc361a4271f807,nd 0xa70140400c0200424 0x7d1542e1202d0d81509007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h59 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x5010030097200569 0x154470185124401240361747d1605e0b0570f459,nd 0x180400c023400108429 0x1f4730b8690d85307855,nd 0x180501003008018fc21 0xb8071201e090060d82c1780405447,
  nd 0x6014043700300808 0x1151ac690043e018320d8460bc2c0541b,nd 0x60140400c0200543 0x1cc360b02f1200811c0609c0407807,nd 0x607c0400c0200568 0x187d0f5db1cdd6004550b83607807,
  nd 0x180501003194020042c 0xb81e0c847060432501b1a4480382c1cc271780616c250d807,nd 0x601404294020d801 0x1549009c2e0b4360542c,nd 0x60140400d0e00801 0x20010b80601047078480542701c4f,
  nd 0x60140400c0200475 0x1202c0d8080b81e0a0060c8270084716c37,nd 0x1805010034041900801 0x1d0544706c353882e2400e0b4040b0330f0270040f114071a455,nd 0x60140400c390645600801 0x89170151782406c4b11c27,
  nd 0x6014044100300801 0x202e11c060f00401c2c0b42f09c13,nd 0x607c05010033cc02 0x187d0f4550785d004240d815,nd 0x60140400cd600801 0x1cc480208011c06010011402407807054270cc36,
  nd 0x60140400c0200417 0x4f0bc2c1200802c470184d0040407807,nd 0x60140400c020060a 0x1a368873248081f4060102c0b8010d84715407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h60 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x6014047680300801 0x12008a3c2e078470f4460100103c150b045,nd 0x1805010030080173c0f 0x2202911c28010011cc0b0f0070d81509c480b83d07849,nd 0x1805010e400c0200421 0x2e078670b424830071fc061a4920543d0b02711c48,
  nd 0x60140400c0243401 0x240d808120070b8060105b09c0107815,nd 0x18056500400c0200435 0x5a234040b025054922445507807241450903216c4722094,nd 0x60140400c02005fa 0x73120541a42f0200411c06078270042e0b007,
  nd 0x180400c39064020042c 0x11c353e4891202d0784b0384f1a4731782e,nd 0x60140400c020046b 0xb0732d081120080cc47018270781520004,nd 0x180501003064f100801 0x480181d09c3506c5e0103e0044311c0e0545b,
  nd 0x6010030e45800801 0x2240409cd31cc15078d20cc69,nd 0x60140400c010583e 0x12c4d0b0361241e,nd 0x60140400e3900801 0x202e0104709c010b448018072202f,
  nd 0x180539c0400c0200429 0x2e7482d1202700473aea4f1544709006178360541e,nd 0x180501003008d00041e 0x1fc2e1f815120731505309c2c1548001c010782d,nd 0x180501003008012c01d 0x1cc2f01c4717c90078240b4360b05b1a49405406,
  nd 0x60140400c0200519 0x2e4b8c360204701c2c0101506c2700c060f838,nd 0x601404310020040f 0x2d120360b04b0102e020491a427
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h61 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x1805010033cc020043a 0xfe0782f1505c0102c0dc0e178531f43d11c061242e004550545d,nd 0x60140400cbe00801 0x120081244701804004271404f0b42c0541e01c4d,nd 0x1805010032f80200408 0x38124470f8010540713c2c0b43d0d8370780409c4d,
  nd 0x60140400c19008b7 0x11841084150fc1d0202011401,nd 0x60140400c6800801 0x208011c060b0730041e01cb30cc7c,nd 0xa70140400c3700801 0x2e75c360b4151200709069,
  nd 0x180500c37008010782d 0xb89109048220730b47f01847,nd 0x18050100306402004f0 0x90ee074352200e11c062500106c07,nd 0x60140300801030c9 0xb42e1c85b090460c847,
  nd 0x1805010030e4f400801 0x4f0188a5982e1245c0102c0b41e1a42711c89090070fc0e0bc4b,nd 0x1805010030080177c29 0xb84709c0103c4507848240921a4070d815134041542f0b049
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h62 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180501003008d0004c8 0x611c730b02d09c55220692481e,nd 0x60140400c3900553 0x4d11c4b0b0360780700449,nd 0x60140400e4100801 0x87c55120690200711c060b08009c041b82e00436,
  nd 0x60140400c7c00801 0x80d047018040902720015,nd 0x60140400c0200411 0x4b0b008134470180b124011c01507807,nd 0x60140400c020047a 0x78241b4080cc470188009c15,
  nd 0x60140400c020058e 0x320b0080782e16c0600415,nd 0x60140400c191546600801 0x6c5b170242204706425,nd 0x60140400d4200801 0x811c06200270b0700541e0042f0d86d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b8h63 : CertBucket 8 :=
  certify level7BankOk [
  nd 0x180539c0400d1c00801 0xb0482424fb941e178041a41a090060d815,nd 0x180531c0400c3900801 0x228490b85e0b004b7c2713c06154479002f2244b2481e,nd 0x6010030e4be00801 0x8913404020271cc2c0783d,
  nd 0x6014dc00c020042d 0x2e11c24120060bc46,nd 0x6014049a00300801 0x81cc47018040b8011a44b054070b449,nd 0x60140400c020051e 0x480b0080b8470a00612c1509c07,
  nd 0x601003008cf00421 0x7d1a492090360b81e01c0102015,nd 0x6014040540300416 0x12c7309c490202c1a41e,nd 0x60144300c020043a 0x1ac3d1a47d2405411c4914c01154240bc07,
  nd 0x60140400c020045b 0x78240203411c060108009c15,nd 0x6010032b80200429 0x1cc360b8010202707807,nd 0x60140400ca80045b 0x241b81e2002702015,
  nd 0x1805010030086100409 0x691104710c270fc071ac711c8240b02d0782f1200101015,nd 0x60152000c1900801 0x5e0d4690b89d0182d1203e06c4305427,nd 0x501003008016dc0c 0x1206911c3203c01034671a82f0b036,
  nd 0x60140400cb100801 0x240080cc47018481a4360540420027,nd 0x6014040e40234001 0x2701008150730785514c2c,nd 0x60140400c0200487 0x12073179901a4080102e0181e22427004150b007,
  nd 0x1805010031c8020043a 0x6001e0bc530102c24037150022658217806225810d82e09c4705492,nd 0x60140400c190080115c3a 0x9917854054bd0d41b,nd 0x601404008d000416 0x1507314c271242c0201e,
  nd 0x1805010030dc6e00801 0x35078916cc800cc470102c220061cdb209c7e3ac3601c3f0b40e0bc7f,nd 0x60140400c028d401 0x1fd7f1f60202e018041542c0d80117407,nd 0x6010032f80200416 0x730b0491340809c1e
  ] (by decide +kernel)
def level8Certified : BT (CertBucket 8) :=
  (.node (.node (.node (.node (.node (.node 
  (.leaf b8h0) 
  (.leaf b8h32)) (.node 
  (.leaf b8h16) 
  (.leaf b8h48))) (.node (.node 
  (.leaf b8h8) 
  (.leaf b8h40)) (.node 
  (.leaf b8h24) 
  (.leaf b8h56)))) (.node (.node (.node 
  (.leaf b8h4) 
  (.leaf b8h36)) (.node 
  (.leaf b8h20) 
  (.leaf b8h52))) (.node (.node 
  (.leaf b8h12) 
  (.leaf b8h44)) (.node 
  (.leaf b8h28) 
  (.leaf b8h60))))) (.node (.node (.node (.node 
  (.leaf b8h2) 
  (.leaf b8h34)) (.node 
  (.leaf b8h18) 
  (.leaf b8h50))) (.node (.node 
  (.leaf b8h10) 
  (.leaf b8h42)) (.node 
  (.leaf b8h26) 
  (.leaf b8h58)))) (.node (.node (.node 
  (.leaf b8h6) 
  (.leaf b8h38)) (.node 
  (.leaf b8h22) 
  (.leaf b8h54))) (.node (.node 
  (.leaf b8h14) 
  (.leaf b8h46)) (.node 
  (.leaf b8h30) 
  (.leaf b8h62)))))) (.node (.node (.node (.node (.node 
  (.leaf b8h1) 
  (.leaf b8h33)) (.node 
  (.leaf b8h17) 
  (.leaf b8h49))) (.node (.node 
  (.leaf b8h9) 
  (.leaf b8h41)) (.node 
  (.leaf b8h25) 
  (.leaf b8h57)))) (.node (.node (.node 
  (.leaf b8h5) 
  (.leaf b8h37)) (.node 
  (.leaf b8h21) 
  (.leaf b8h53))) (.node (.node 
  (.leaf b8h13) 
  (.leaf b8h45)) (.node 
  (.leaf b8h29) 
  (.leaf b8h61))))) (.node (.node (.node (.node 
  (.leaf b8h3) 
  (.leaf b8h35)) (.node 
  (.leaf b8h19) 
  (.leaf b8h51))) (.node (.node 
  (.leaf b8h11) 
  (.leaf b8h43)) (.node 
  (.leaf b8h27) 
  (.leaf b8h59)))) (.node (.node (.node 
  (.leaf b8h7) 
  (.leaf b8h39)) (.node 
  (.leaf b8h23) 
  (.leaf b8h55))) (.node (.node 
  (.leaf b8h15) 
  (.leaf b8h47)) (.node 
  (.leaf b8h31) 
  (.leaf b8h63)))))))
def level8Bank : BT (List (List Nat)) := mapTable Subtype.val level8Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma level8BankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G 8 xs.toFinset) level8Bank :=
  mapTable_sound _ _ Subtype.property level8Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h0 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18050102a00c020040c 0x700403c07239621c82e078480542f06806404241a43211c8d,nd 0x1805010030082600421 0x241a47311c3d0d807078150042e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h1 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030e43f00801 0x188a11c490b08d078891a44b,nd 0x60140400c02005ef 0x5ac08018041a41e00407,nd 0x1805010030080109020 0x815fa0b8921202d175461f49111c062403d0d87e1542401c01,
  nd 0x1805010030080103c51 0x360b0312400f054950a4480c8470a00e09c3f0f037,nd 0x60140400c0200567 0x471225e022600b806010010f5690b007,nd 0x570050100300801 0xb847aac01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h2 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030e40200409 0x4411c431f455054071a5282282e2244b0103f0782d004021240e,nd 0x60140400c022e001 0x84943d0b8061203c11c010b00e0fc04
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h3 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010848c 0x244902204787007078241a43605406,nd 0x60140400c0222c01 0x20070b80601001246efbb81554447,nd 0x1805010030082200421 0x650738a82e07a0c1a45501e292445d1f8470183d0540109036
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h4 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18270140400c020041d 0x5f05407249a10182e2994c1a42d0d84800447,nd 0x181f0140400c020041d 0x17c6909047018a60b8480b43605407,nd 0x180506c0400c0200421 0x78731a4240b806240880d84705407,
  nd 0x181f0140400c020040f 0x2911c280102c004552483d09c2e760241202d0d8150f007,nd 0x1805010030dc0200420 0x7dc2e7d892155fa244040b0070182d11c2f120eb,nd 0x180501003008010d42d 0x2e1201e018240c869220941688d0b004095512405b11c07,
  nd 0x180501003008010780f 0xa4470a02c010010b81e6fc7f120921f82f09c3d0f007,nd 0x18270140400c020040f 0x290a02c0f02d010480b8470046924827,nd 0x6015fc0100300801 0x8238690101e0044701807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h5 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400c02004ef 0x4843008ba88d11c0401801179690b007,nd 0x180501003008010302c 0xb8481a4470902d1c81c0c88d0b00403c070542f06806,nd 0x1805010030e4020041a 0x248471d073090070bc695b48a0b85f0b0040782d018492244b,
  nd 0x180501003008010782d 0x241a4902202e0bc7f1f9510181e11c07,nd 0x180501003008220043a 0x3f8990102c178901a47d2443d150470184914c2e004361545d,nd 0x60140400c0200429 0x2a42480811c060102e0045507807,
  nd 0x1805010030080103c33 0xb4881202e240690a43d11c280b0920f027,nd 0x60140400c02004ab 0x24808004070904701869010030d8151102e,nd 0x180501003008010a408 0x551a4380f8370d8472c4010b82707807,
  nd 0x180501003008010a45b 0x3609080248150b87311cb109c5507807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h6 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030e4020043c 0x90248741cc071a42fb608a12c890102c0b82d1241e,nd 0x180506c0400c020043a 0x15a0102c1545f2202e0187312c902645411c151a407,nd 0x1805010030080108414 0x120721c02c84807078241a43605404,
  nd 0x1805010030645800801 0x781d11c1b0389d0b8341fc240cc150049201c273347e,nd 0x181f0140400c020d801 0x7711c040b0010b9d6090481542d0d81506407,nd 0x180501003008360041e 0x1202f0782e0f0551dc361fc470b0041f80700419,
  nd 0x18bd0140400c020040f 0xa4470a0040043c220690b82c0b43d09c48
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h7 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180500c0200482 0x1805f01c06,nd 0x60140400c0200568 0x1f66202261018040045507807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h8 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030e4020043e 0x1644d11c010b03607adc2288912c040b82d1a449,nd 0x1805010030e40200421 0x240d8730b4482284b2242c01c04054701a41e1242e,nd 0x60140400c0200463 0x240086e4721c0470182f0b00101007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h9 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18050102a00c3900801 0x2288e01006124470b8732248d4041e1a44b,nd 0x18050101300c3900801 0x902284b224040b82401ec9124361cc2c0542d07869,nd 0x180501003008010740c 0xc8240707203ca601c360541a11c0417c06,
  nd 0x60140400c02004b0 0x8480884c4801c9011c061c0011a42e0b004
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h10 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010703a 0x6b0102c26455240061cc4b2485411c241a42f0b807,nd 0x180501003008d400429 0xb8011f6b2248270185e11c5507873,nd 0x180501003008010302d 0x120881c82e0780616c462401c0688d0b00403c070903205447,
  nd 0x180501003008010e020 0x1f77e82e2485573091018040b1f60bc731fc2d1205e5a42411c07,nd 0x60140400c02004c1 0x48022a3a8047018040043d0b007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h11 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18050101500c3900801 0x2408a224040b801b682712c2c0b41e1a449,nd 0x60140400c0227c01 0x2af022ac01c0111c06010440b8031f455090920d815,nd 0x180501003064020045b 0x2741e0901d0d04706c800382e09c15,
  nd 0x60140400c0200446 0x200c11c061540b0101e00407,nd 0x1805010030080108409 0x551104710c3f0d81e0906901c2e05401,nd 0x60140400ca800801 0x830088280101c47018041a4380b80309c36,
  nd 0x1805010030080112821 0x1f4558460c0b8071641e1f82411c690f40105436
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h12 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400c6500801 0x80b8470182716c250dc440740403807,nd 0x60140400d2400801 0x80b80700491121745c0880182c01047,nd 0x60140400d2800801 0xbc4080182e01001244482202c01c47
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h13 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400c02005ad 0x801c061a404054470042e,nd 0x60140400c023e001 0x801c040042e1a4150d806,nd 0x180501003008b70040f 0x29120470a00400436038212483d118881143f0081509c3c,
  nd 0x180501003008010243a 0x1a499240040080e1f4441504710c3f05407154530b801,nd 0x601403008010742d 0x299aa091510b89117c0711c06
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h14 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400db000801 0x2006010010baeb0b42c01c47,nd 0x60140400c020047f 0x12185021840b8060b05e5a40116c4717c04,nd 0x60140400db900801 0x202f0b82c068470040401807,
  nd 0x1805010030082200420 0x2007d9fa0b8921202d2443611c060f45501c011747e,nd 0x180500c0200444 0x90280700406,nd 0x60140400c0200451 0x3c03c080c4480b8240c8470180e09c370543f,
  nd 0x180501003008010d425 0x9152490068011789416848094040b09211c5b01c06
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h15 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030080103031 0x2e0901c1c8320682c0d80f05470,nd 0x181f0140400c0200425 0x2445e09c011f5ed11c061542e52436759ec0b4480901524807,nd 0x1805010030080107825 0x1c852491178730042e0787e0bc9211c7f01c06,
  nd 0x60140400c0222801 0x2004004a20198861c7f2984707807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h16 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010683a 0x6b2405f0102c1556f178892484701c690902f0b806,nd 0x1805010030dc0200408 0xe0011ac91450691202f010370d83e01c063ac0e11c02,nd 0x6010030080108429 0x23a1ce390b8920d8070041e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h17 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030640200429 0xb22c4550d8920744706c0e0b81e0041509c07,nd 0x18270140400c0200408 0x380f8371543601c690b8471202d09c01,nd 0x60140400ca500801 0x801c47018010b8901c02d7542c01069,
  nd 0x60140400c6d00801 0x20070d006010380769da7047a6c154c801,nd 0x1805010030089f00429 0xabc470b8011cc7d0d82409c071541507892
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h18 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400cf900801 0x8004040b806bb49209c5501c47,nd 0x60140400cf300801 0x11c089682e01038074060565117401,nd 0x1805010030080103c16 0x7848240490a43d12c470a02c2483c09c2e,
  nd 0x60140400c02005bb 0x480b16a0202e018240bd690c80101007,nd 0x1805010030e4020041d 0x29847240151cc071a5a82282e0105f0782d018492244b,nd 0x18050102a00c0200421 0xda0c650730906923807054062341e11c2e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h19 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030e4020042d 0xb448544242282e0b089234060104712c491a41e,nd 0x6014043900300801 0x22c30b8010100609c07b008824847
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h20 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030640200457 0x61783e10c1509c1d2740e06c47,nd 0x180510c0300801 0x2584701c01,nd 0x60140400c7200801 0x1800217e0b80101027018362483800c47,
  nd 0x1805010030080103025 0x9157d492409216c010905e1181c03c0401c150c84706806,nd 0x60140400cc400801 0x800447018040b84ba942d0b0071a449
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h21 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18053180300801 0xb806a9c47,nd 0x60140400d5b00801 0x20060102e11eaa0b42c01c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h22 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010d429 0xb93311cb109c01168254dc5b0102c1a4552484807807,nd 0x18450100300801 0xb84701c01,nd 0x1805010030dc0200429 0x2e2c4014cc92246b40102c1548807806120471cceb
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h23 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400cae00801 0x811c06011101cc690d81e00407,nd 0x1805010030080107829 0x6911cb109c731fc2f0b8921f80107807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h24 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400dc600801 0x811c060b8907dc2d0b00101007,nd 0x60140400c5500801 0x80b89011c2c018370a84816c010101903825,nd 0x60140400c02004e5 0xb1488022c40180411c4f0044807807,
  nd 0x180501003008010680f 0xa44817c2c0100122069240920bc470f00709c3d0a006,nd 0x140400c0200569 0x69bc01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h25 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010a4c8 0x185e09c2e2c49207847
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h26 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030640200451 0x120240c83c03c1d0c49d11c1b0380409c15,nd 0x180501003008010400c 0x481ac1c1a472068070fc040b06a0bc3611c3219c150040203c37,nd 0x180508c0400c0200435 0x5a120040b092245441cc0724047018240c85b0940122094,
  nd 0x60140400c022dc01 0x22440b892118470900600444010030843f0f0450540e,nd 0x60140400c5000801 0x1a4080b8470180e198360c82f0e00400c3709c0f
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h27 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400cfc00801 0x8010010b8060b5690b0071a44b,nd 0x180501003008010841d 0x650730905f078690d80711c2e05406,nd 0x60140400c02004b3 0x1a4081cc47019341c0480780101c04,
  nd 0x181f014230100300801 0x2442e51047019e879c882402d1207d09c01155d6248361cc1501c24,nd 0x180508c0400c020041e 0x2e0782f2442401c47018902207f1f8011cc92,nd 0x180501003008010840f 0x920a4470a0040b0018942e07a0c091940f0071203d1a43609c15,
  nd 0x1805010030645600801 0x32806074240383e0545c10c0106c0717447
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h28 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003064020045a 0xb8e40b4481541d38c2411c1b0389d0d03609c69054010d407,nd 0x1805010030dc1900801 0x1d2749112004018010dced0900e0541b01c3f3ac47,nd 0x609c0400c0200421 0x20c248071a4360042e,
  nd 0x18050102a00c020040f 0x29010010f08e9302e078270f428018472348812101,nd 0x60140400c0218401 0x564085587011c06120011ac711cc720bc0407807,nd 0x180501003008010842d 0x90902202e1a436830070181e05447,
  nd 0x1805010030080103029 0x2e11d3309c012c41c5840f0c892068041202c1c8071a4550bc3607815
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h29 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400cf400801 0x80b80158c24010470184407407,nd 0x182b0140400c0200435 0x168040b0251a4070b873120060903216c470b494,nd 0x18270140400c1900801 0x1d06c0e0b89d0b448054070d4470d86909c01,
  nd 0x181f0140400c1900801 0x744706c0e1a42e2742d12027004350903605407,nd 0x180501003008010743a 0x4264556bc9017c47054071a4a63f85e0b806,nd 0x1805010030e40200425 0x9113e94006985245e240732488a0b8490101e11c0612c89,
  nd 0x60140400c0200414 0x721a4081c01e090470182c5543600415,nd 0x60140400c02004d3 0x480208511c0690c010105507807,nd 0x1805010030083600421 0x481a42e078248485501e211dc191fa0c11c040b01500436
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h30 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400c3200801 0x200111c060102e266e12480709c55,nd 0x180501003008010d424 0x248911547311c060900f0f4931684816c2c011462402501c01,nd 0x60142a00c0200424 0x9115473a482e01847,
  nd 0x60140400d9e00801 0x202e01091120470a2910f42c01c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h31 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x6014c70100300801 0x8006e90124009c0701ae624847,nd 0x60140400d9200801 0x202e00406010911227d2202c01c47,nd 0x1805010030e4020f401 0x4d11c012288912c2c0d81e1a449,
  nd 0x60153a0100300801 0x208e01006004915a4480780723447,nd 0x1805010030e40200408 0xe0470f827005191d08a0b84b224040dc360b42f078071a40e12402,nd 0x1805010030080107824 0x71c7d2489109047018900f4557181e0b87f0bd461cc7e01c01,
  nd 0x60153b0100300801 0x208e010012455a0181e01d785dc47,nd 0x181f0140400c0200424 0x9111c060f4901f4011542e1202d0d81509007,nd 0x60140400c0200416 0x9012049022481cc4b11c060b24709c9207807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h32 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180508c0400c020040c 0x70720102c01c88240911cd44054470680616c3203c0109046,nd 0x1805010032f0020040f 0x2901001120920b03c0182811c3d09c90
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h33 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010d428 0x2e11c3603c2d24c5a16c2c010691202501c01,nd 0x60140400c021f801 0x80b806010380749111c1ba281551801,nd 0x60140400c020c001 0x801c47018700100109069b80150d82e,
  nd 0x1805010030080103c2c 0x2500b8730b469120292342c010470043c09c3d0a006
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h34 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18270140400c0200435 0x5a4dc040b0921a4070b94c16c471c84809c250042d,nd 0x60140400c020049e 0x759f22480801c0111c060102e00c3609c38,nd 0x18270140400c3700801 0x910102c0182e004eb0b46912047,
  nd 0x180501003064020040c 0x901c1c81a0c8360dc1d0409d11c1b01c040fc1509c0f0040e,nd 0x1805010030dc020041e 0x2e079bf2487e1ac9172c730102c22007018eb1fc470bc48,nd 0x181f0140400c3700801 0x910102c0182e11dd60d8eb0b4151200709069,
  nd 0x60140400c022bc01 0x801c06010380742e11c151a401
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h35 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60142300c020041d 0x19b17c9101c242480101847,nd 0x182b0140400c020040c 0x70040b00f01c2d0542e1c81a0185b0c84709046
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h36 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x6014043700300801 0x80b80411c01af0eb01888aec3605446,nd 0x1805010030080103024 0xf4911cc5511c1a0182511490070720c82c010070542403c01,nd 0x1805010030645500801 0x120240749d11c1b0105b09c070a8150040e06425
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h37 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010740f 0xa44801001664882989011c5f0d8150f00709c3d0a006,nd 0x1805010030080103051 0x360c42409c2c1b01c120720c81a038370540f0fc01,nd 0x1805010030e40200429 0x4709c730b4482488a12c890b049004042c42e1a41e,
  nd 0x1805010030e40200407 0x311c74154360bc071a49c2282e2244b010020782d0043f12437,nd 0x180501003008010a416 0x481244b0b0b10b87311c5509c9207804
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h38 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400c0220001 0x80b9690100600491055cc17c47,nd 0x180500c02004c9 0x2a80b847,nd 0x60140400c5200801 0x202e0bc47018480c80f0b00e010010dc07,
  nd 0x1805010030080103c20 0x2482e7edfa154190b429120470a02c0100109c3d0f007,nd 0x1805010030080108425 0x911fc5e09c018e1490b873078368dd9401c928306911c2405406
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h39 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60142a00c0200438 0x4244481cc8d0b8065a447,nd 0x1805010030080103028 0x2e11c360942d1141c1c81a0c82c010070542f03c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h40 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x181f0140400c020040c 0x70320682c03c2d010701c82e0903605407,nd 0x18270140400c020040c 0x701a0102c01c2f0542e1c8690c8471203609c0f0042d,nd 0x1805010030082600435 0x5a2482c0106952c2e1201e11c5b0d80f4c82501c010f493,
  nd 0x180501003008010a447 0x691f87f0bc072482e1cc472c4271541e,nd 0x1805010030080112029 0x1cc694cc472c42e0047d0bc272481e01c55,nd 0x1805010030080107838 0x24424018040b02f121cd0b81e6e47e730735a47f11c07,
  nd 0x180501003008010845b 0x922002783807078241a43605401,nd 0x60140400c0200421 0x202411c061a4041c036054010b807,nd 0x180501003008010943a 0xa50880102c3f8991a47d2469a2408909c012485e1514911c550b806,
  nd 0x1805010030083600420 0x480b9fa0f02d19c770d9f611c2c0105501c010647e,nd 0x181f0140400c0200438 0x91018040b02d1cd6911c2e120367581509007,nd 0x60140400c9000801 0x1f67d40800447018040b8271544407407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h41 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140404c0300801 0x801c47018040bac9004241c02d1a6c705436,nd 0x18050102a00c0200408 0xe0370048e4842e078360f8070188d1a50106c47,nd 0x18058040300801 0x2e11c07,
  nd 0x180508c0400c3900801 0x2282e0102c2444f0b41e11c060046922488240920907312c49,nd 0x180501003008260041e 0x2f0d8694c87f11c3d078341f8070042e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h42 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010203a 0x7d1ac993f8900100e0091d0e0470f83709c01154690d82f0b807,nd 0x60140400c0234001 0x481f4b00200111c060b804ac4902c4550b007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h43 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x6014040540300801 0x8b680111c060102eb649212c070b46909c49,nd 0x1805010030080106829 0x2e2c4010bc4701c69248550907307806,nd 0x1805010030e41900801 0x1d11c1b2748a0b8890102d07827004373c44b0381501c3f1a449,
  nd 0x60102a00c3900801 0x9011c040badd2248d0784b,nd 0x6014030dc020042d 0x2e244881200401847,nd 0x1805010030082200435 0x4dc90168480b0040f4911544716c0603c2501c0117493,
  nd 0x60140400c0200473 0x27e020910b801248040540310c0611047,nd 0x6015940100300801 0x823804018012454407807a0047
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h44 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60141b0a80300801 0xb9702455a1cc070197540447,nd 0x140400c020044d 0xd11c0100c07,nd 0x181f0140400c0208801 0x9111c060f5e51f4010b9d61202d154240543617407,
  nd 0x29c050100300801 0x2e7d007,nd 0x180501003008220041e 0x6fc730782e1fc2f154910d8470183d1f8070045d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h45 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18051740400c020040c 0x480706b1c8690b00f010072442f0181a16c3211c1509046,nd 0x18600140400c020040c 0x70320680f0d80401c2e1c8240b0480bc550542d,nd 0x181f0141b0100300801 0xb80656888240730b4481a4470903605407,
  nd 0x1805010030e40200424 0x2444d11c061f4552243d518241cc902282e12c2c0101e0b4011a449,nd 0x180400c0200446 0xc11c0b00407
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h46 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008260040c 0x1201c0682c0103d01d601c82e078470c8250542f03c010d845,nd 0x180501003008010202c 0x1542e1cc2d1201b490381a43711c010d83e01c06,nd 0x60140400c6e00801 0x6d4080043411c060107f09db01f84407407,
  nd 0x1805010030080108449 0x7d1647e11c3d0060801c1e090690d815,nd 0x1805010030080108429 0x920d8472c4271cc241a42e01c0107815
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h47 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18050102a00c0200429 0x2c53324ab92380111c062342e4041e,nd 0x180501003008010305c 0x24018320b01c1207217c3603c1a05447,nd 0x1805010020040a 0x511c0100807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h48 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x6010030e4020042c 0x11c891202d1cc6912c8d0102e,nd 0x60140400c6400801 0x89082e01838074041e0150644703801,nd 0x1805010032f8020040f 0x2911c28010012202c0f01e13c4d0b83d09c48,
  nd 0x1805010030080101c3a 0x6b1a4900103f0dc7d00c9915047008360bc07154530b801,nd 0x180501003008d000429 0x13311c2e00473120921f4902c42c09c041541e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h49 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010305e 0x2447316c47070481c82c0c80f0541a17c06,nd 0x180501003140020040c 0x481a41c1c81a01c0e01066090320d82f0080109c1503c37,nd 0x1805010030e4020041e 0x7f1207e1cc2d1a42f2284b2242c1c00401c1e1242e,
  nd 0x180501003008220040c 0xc890070720b0040f407574911541a0185d094150bc0f004240d845,nd 0x1805010030080109420 0x2067d9fa0b85d0b4481f4915245e09c011fc9211c5501c06
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h50 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180506c0400c020040c 0x70721a42c0bc0f1cd5a0105f068060c84705407,nd 0x1805010030080103c08 0x381a43e01c270a439120470a0010f00e01037,nd 0x180501003008012c021 0x736502e01e1307890092120b036054481a404,
  nd 0x180508c0400c0200421 0xb81e8c069830920d87301e2f2447f05447018902202700424
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h51 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008610040c 0xd81c1c0320680f010071c41e1cc240b0481c82e0542f,nd 0x1805010030085f0040c 0x1ac691202c2401c1c85f03c0401c060bc320684705424,nd 0x1805010030e40200442 0x62402c0b41e1a48a234040b84b11c491cc89,
  nd 0x180501003008012d421 0x874360b807078730185e1a41509047,nd 0x1805010030080103c0b 0x9016c2501c270a44811c280dc020f00e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h52 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010032a00200421 0x24a0a1cc2e01c1e090690042705436,nd 0x181f0140400c0200409 0x4411c430fc36004550b8241202d05407,nd 0x60140400c0233c01 0x80180415847498920045507807,
  nd 0x1805010030080103014 0x1e1c824070700bc320682c0d80f0542e,nd 0x1805010030640200421 0x1e1a4240d81d11c1b0382e09c0105407,nd 0x180508c0400c020043a 0x510040b0692647d244880b8470187312c27150012482415490
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h53 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18050102a00c1900801 0x1d0388e0b81e0188d0043e4109d0541b01c5e0904340447,nd 0x18052580300801 0xb9f901807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h54 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x6014e70100300801 0x200711c040064f74806b890105436,nd 0x18051000400c3900801 0x8a240040b89113c06124471a4890b02d0901e1cc4b,nd 0x60102a00c020043a 0x10901789911cfe2342e,
  nd 0x180501003064020043a 0x903f8041f4372643f074fd11c1b0389d0b85509c011a4150d407,nd 0x1805010030080108489 0x185e85c07078241a43605447,nd 0x1805010030080108424 0x2361f473154911f847018900f6350b81e1a43601c2405401
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h55 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010340f 0xa44811c28010010dc692483d2508824c0209c070f03f,nd 0x18270140400c020041a 0x2f01c92090060b82d1a44800447,nd 0x1805010030e40209801 0x47228890b0040042e12c2d121320d81e1a449
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h56 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x180501003008010903a 0x220900102c1a47d2443d150470184951824154530b801,nd 0x1805010030080107429 0x2e2c401699a417ca611c92054071cc554cc3607806,nd 0x180501003008010a40f 0x550f4480a4280b03c11c012482e01027078b1,
  nd 0x60159f0100300801 0x80188e010911541e01c47a4c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h57 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030dc0200421 0x2e07a0c6503601c918f8733ac040b088054061a44709048,nd 0x1805010030080103009 0x441544710c15070401c81a0c80201c0f038040fc01,nd 0x607c0400c0200429 0x759f10042e1543624807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h58 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18050102a00c0200435 0x16804248251a48e5402e0793717807018484045b11c8d,nd 0x18590140400c1900801 0x1d11c1b038351a42e2742d1202405427,nd 0x1805010030e40200441 0x244470908a0b0892340612c491a41e,
  nd 0x60140400c020040a 0x20050bc2e0b047018010080401c37,nd 0x60140400c5800801 0x207311c060107f0cc9d0041e01ccd0d07e,nd 0x180501003064020042c 0xb89d1cc2d1203e0d45e090431a50f0740e018470041506c07,
  nd 0x1805010030080103cbb 0x2c018270a4480f0880a047,nd 0x1805010030e40208801 0x4b2444d11c062282e0b0040782d0047d9ec552243d240361cc5d1a449
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h59 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x18055880300801 0x12f11c07,nd 0x180506c0400c3900801 0x8a0b8880102c13c2d07806124472405f224690547301c4b,nd 0x180501003008010300e 0x646515447004150b01c12072068320fc0203c0e,
  nd 0x18050102a00c020041e 0x2f6fc921f8731a5011fc8e01c062341e11c2e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h61 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400cbe00801 0x928081cc47018040064913c3d1201e01c4d,nd 0x180508c0400c0200420 0xb9440b448809fa1f49101c2411c062488824027154011cc7f,nd 0x1805010030e40200414 0x70090361c8730548a12c890b0071a4490782d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h62 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x1805010030e4020043b 0x1cc071a42f2284b2242c1c0490782d,nd 0x601404008010300f 0x24861120900c8040d80f0f0070042c,nd 0x180501003064020040f 0x29120280d81d07c9d11c1b010370040e09c150f007,
  nd 0x180501003064020041d 0x178a617c150749d0380611c0106c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b9h63 : CertBucket 9 :=
  certify level8BankOk [
  nd 0x60140400c020045b 0x73274920d8083a41e0d02411c062000409c15,nd 0x1805010030e40200416 0x9c732488a12c890b0490042d1a41e,nd 0x180501003008010840c 0x120720bc1c0c81a0b00f078240d8070b80405470,
  nd 0x180501003008010d42c 0x2e068471685e234040b09216c251a4731202d01c06,nd 0x1805010030e4020041c 0x4f018471d0691cc240bc902282e0b0040b41e01c4b12489,nd 0x18052d00400c0200421 0x86a0c0d8730b8072441e1fc061a44705424,
  nd 0x1805010030080108438 0x69120732447f0182c0123f0b81e84836830075a42405447
  ] (by decide +kernel)
def level9Certified : BT (CertBucket 9) :=
  (.node (.node (.node (.node (.node (.node 
  (.leaf b9h0) 
  (.leaf b9h32)) (.node 
  (.leaf b9h16) 
  (.leaf b9h48))) (.node (.node 
  (.leaf b9h8) 
  (.leaf b9h40)) (.node 
  (.leaf b9h24) 
  (.leaf b9h56)))) (.node (.node (.node 
  (.leaf b9h4) 
  (.leaf b9h36)) (.node 
  (.leaf b9h20) 
  (.leaf b9h52))) (.node (.node 
  (.leaf b9h12) 
  (.leaf b9h44)) (.node 
  (.leaf b9h28) .empty)))) (.node (.node (.node (.node 
  (.leaf b9h2) 
  (.leaf b9h34)) (.node 
  (.leaf b9h18) 
  (.leaf b9h50))) (.node (.node 
  (.leaf b9h10) 
  (.leaf b9h42)) (.node 
  (.leaf b9h26) 
  (.leaf b9h58)))) (.node (.node (.node 
  (.leaf b9h6) 
  (.leaf b9h38)) (.node 
  (.leaf b9h22) 
  (.leaf b9h54))) (.node (.node 
  (.leaf b9h14) 
  (.leaf b9h46)) (.node 
  (.leaf b9h30) 
  (.leaf b9h62)))))) (.node (.node (.node (.node (.node 
  (.leaf b9h1) 
  (.leaf b9h33)) (.node 
  (.leaf b9h17) 
  (.leaf b9h49))) (.node (.node 
  (.leaf b9h9) 
  (.leaf b9h41)) (.node 
  (.leaf b9h25) 
  (.leaf b9h57)))) (.node (.node (.node 
  (.leaf b9h5) 
  (.leaf b9h37)) (.node 
  (.leaf b9h21) 
  (.leaf b9h53))) (.node (.node 
  (.leaf b9h13) 
  (.leaf b9h45)) (.node 
  (.leaf b9h29) 
  (.leaf b9h61))))) (.node (.node (.node (.node 
  (.leaf b9h3) 
  (.leaf b9h35)) (.node 
  (.leaf b9h19) 
  (.leaf b9h51))) (.node (.node 
  (.leaf b9h11) 
  (.leaf b9h43)) (.node 
  (.leaf b9h27) 
  (.leaf b9h59)))) (.node (.node (.node 
  (.leaf b9h7) 
  (.leaf b9h39)) (.node 
  (.leaf b9h23) 
  (.leaf b9h55))) (.node (.node 
  (.leaf b9h15) 
  (.leaf b9h47)) (.node 
  (.leaf b9h31) 
  (.leaf b9h63)))))))
def level9Bank : BT (List (List Nat)) := mapTable Subtype.val level9Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma level9BankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G 9 xs.toFinset) level9Bank :=
  mapTable_sound _ _ Subtype.property level9Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h5 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0200429 0x8acc0111c062c4040b807,nd 0x60140400c0200407 0x201c0800c2e018470104400438
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h9 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x6014230100300801 0x80b8042440701a7d11c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h11 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c1900801 0x80b80601038074470384401c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h12 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60ac050100300801 0x2004004070b806bac47
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h13 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0200424 0x6a44910202e11c0401c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h16 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c3700801 0x80b801246bf0100701847,nd 0x60140400c0200435 0x205a0b8470180700404,nd 0x60140400c0200428 0xaa8080b80611c0401c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h17 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x607c050100300801 0x2047018040042e75407,nd 0x60140400c020041e 0x6e42e020470180400407,nd 0x609c050100300801 0x2006010070b847a9401
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h22 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c020040c 0x201c0b8470180700404,nd 0x60140400c0200438 0x244080b8060100111c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h23 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0209801 0x801804a842e11ea001c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h26 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0208801 0x11c080b8042465f01a5e01c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h27 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60141b0100300801 0x80b891010010197011c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h31 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c020041c 0x5ec080b80411c0700406,nd 0x60140400c3900801 0x2047018012282e01007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h34 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0200409 0x3f01c081102e01847010030041d
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h37 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c020041a 0x5a8470202e0100101807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h40 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0200421 0x88780711c06848040042e
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h41 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x6014040a80300801 0x8010012382e01c0623447
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h42 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c020043a 0x811c06010010b807
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h46 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c020042c 0x25011c080b88e0100101c06
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h50 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c020041d 0x5f01d930202e0100101847,nd 0x60140400c020040f 0x20290b8470180101007
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h51 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0200420 0x7dc080b8470180400407,nd 0x60140400c020042d 0xbc491020062382e0100111c07
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h52 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c020d801 0x202e0187711c0401c01
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h61 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0200425 0x24695a50080b8010100711c06
  ] (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b10h63 : CertBucket 10 :=
  certify level9BankOk [
  nd 0x60140400c0200408 0x80e02e11c060dc0401c1d00403
  ] (by decide +kernel)
def level10Certified : BT (CertBucket 10) :=
  (.node (.node (.node (.node (.node .empty (.node 
  (.leaf b10h16) .empty)) (.node (.node .empty 
  (.leaf b10h40)) .empty)) (.node (.node .empty (.node .empty 
  (.leaf b10h52))) (.node (.node 
  (.leaf b10h12) .empty) .empty))) (.node (.node (.node (.node .empty 
  (.leaf b10h34)) (.node .empty 
  (.leaf b10h50))) (.node (.node .empty 
  (.leaf b10h42)) (.node 
  (.leaf b10h26) .empty))) (.node (.node .empty (.node 
  (.leaf b10h22) .empty)) (.node (.node .empty 
  (.leaf b10h46)) .empty)))) (.node (.node (.node (.node .empty (.node 
  (.leaf b10h17) .empty)) (.node (.node 
  (.leaf b10h9) 
  (.leaf b10h41)) .empty)) (.node (.node (.node 
  (.leaf b10h5) 
  (.leaf b10h37)) .empty) (.node (.node 
  (.leaf b10h13) .empty) (.node .empty 
  (.leaf b10h61))))) (.node (.node (.node .empty (.node .empty 
  (.leaf b10h51))) (.node (.node 
  (.leaf b10h11) .empty) (.node 
  (.leaf b10h27) .empty))) (.node (.node .empty (.node 
  (.leaf b10h23) .empty)) (.node .empty (.node 
  (.leaf b10h31) 
  (.leaf b10h63)))))))
def level10Bank : BT (List (List Nat)) := mapTable Subtype.val level10Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma level10BankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G 10 xs.toFinset) level10Bank :=
  mapTable_sound _ _ Subtype.property level10Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def b11h63 : CertBucket 11 :=
  certify level10BankOk [
  nd 0x18050100300801 0x2004
  ] (by decide +kernel)
def level11Certified : BT (CertBucket 11) :=
  (.node .empty (.node .empty (.node .empty (.node .empty (.node .empty (.node .empty 
  (.leaf b11h63)))))))
def level11Bank : BT (List (List Nat)) := mapTable Subtype.val level11Certified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma level11BankOk : btAll (fun bk => ∀ xs ∈ bk, Impossible h0G 11 xs.toFinset) level11Bank :=
  mapTable_sound _ _ Subtype.property level11Certified

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma targetLower : Lower h0R h0G 12 :=
  lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,10,14),(VAR 3,6,14),(VAR 4,5,21),(VAR 5,5,37)])
    (by decide +kernel) level11BankOk (by decide +kernel)

def targetWord : Nat := 4276676776 * 2 ^ 32 + 3970484360

def witness : List Gate :=
  [⟨.and, [2, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 3]⟩,
   ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [2, 10]⟩,
   ⟨.or, [1, 7]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [12, 17]⟩]

theorem witness_shape : PEqualNP.MetaComplexity.Monotone2 ⟨witness, 18⟩ := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ r : Row,
    Circuit.eval ⟨witness, 18⟩ (List.ofFn (evalInput6 r)) =
      (targetWord ||| (targetWord <<< 64)).testBit r.val := by
  decide +kernel
end PEqualNP.Outside.L_meta_92793

open PEqualNP.Outside.L_meta_92793 in
theorem PEqualNP.Outside.L_meta_92793 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676776 * 2 ^ 32 + 3970484360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676776 * 2 ^ 32 + 3970484360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  exact table2_of_lower targetWord (by decide) (by decide) (by decide) (by decide)
    12 targetLower witness 18 (by decide) witness_shape witness_eval s h
