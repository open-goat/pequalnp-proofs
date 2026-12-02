import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127896__k14
/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP.Outside.V_meta_127425__k13 (hostiefofostie, PR #146348). -/

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictAsc (b :: rest)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem ble_false_of_lt {a b : Nat} (h : a < b) : Nat.ble b a = false := by
  cases e : Nat.ble b a with
  | false => rfl
  | true => have := Nat.le_of_ble_eq_true e; omega
theorem not_isEmpty_ne_nil {l : List Nat} (h : (!l.isEmpty) = true) : l ≠ [] := by
  cases l <;> simp at h ⊢
private theorem isStrictAsc_lt_all {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isStrictAsc, Bool.and_eq_true] at h
    have hab : a < b := blt_lt h.1
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact hab
    | inr mem => exact Nat.lt_trans hab (ih h.2 x mem)
theorem isStrictAsc_nodup {l : List Nat} (h : isStrictAsc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons b tail =>
      have hlt := isStrictAsc_lt_all h
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl a (hlt a mem), ih h.2⟩
def full : Nat := 18446744073709551615
def target : Nat := 17723148886294742050
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat :=
  let a := 1 ||| (1 <<< 66)
  let b := a ||| (a <<< 132)
  let c := b ||| (b <<< 264)
  let d := c ||| (c <<< 528)
  let e := d ||| (d <<< 1056)
  e ||| (e <<< 2112)
def diagonalGrid : Nat :=
  let a := 1 ||| (1 <<< 65)
  let b := a ||| (a <<< 130)
  let c := b ||| (b <<< 260)
  let d := c ||| (c <<< 520)
  let e := d ||| (d <<< 1040)
  e ||| (e <<< 2080)
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := rows target &&& cols (full ^^^ target)
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := rfl
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := rows full &&& (rows target ^^^ cols target)
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := rfl
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+2) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => Nat.ble b.1 a.1 || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨⟨ndb,nvb⟩,highb⟩,included⟩,covered⟩ := pass
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (by rw [ble_false_of_lt lt]; decide))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  (!vs.isEmpty) && isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+1) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => Nat.ble b.1 a.1 || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨neB,ndb⟩,nvb⟩,highb⟩,included⟩,covered⟩ := pass
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (by rw [ble_false_of_lt lt]; decide))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [12297829382473034410,14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 9 u).words rootClique (rootState 9 u).bin = true := by
      change Matrix.binateClique roots rootClique 9 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 16) (xs := [24, 26, 27]) run (by decide +kernel)
    have two : successiveDrops target 16 [24, 26, 27] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 10 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := isStrictAsc ws
  pairs.filterMap fun k =>
    if nd && Nat.blt (bin+1) (count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (isStrictAsc_nodup nd) ha hb fresh ka kb (inv==0)] at card
    have greater := blt_lt large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def p64 : List Nat → Nat := List.foldl (fun acc w => (acc <<< 64) ||| w) 0
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => s.bin == t.bin && s.inv == t.inv && s.words == t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true, beq_iff_eq] at h
    cases s; cases t; simp_all
def edges (book : Codebook) (next : Nat → Option State) (split ebits : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    if s % 2 == 0 then
      packedHint t (book.symbols[(s >>> 1) % 16]?.getD 0) && edges book next split ebits ts (s >>> 5)
    else
      let r := s >>> 1
      let code := r % (2^ebits)
      let tail := r >>> ebits
      if code < split then
        eqOptState (next code) t && edges book next split ebits ts tail
      else packedHint t (book.symbols[16 + (code - split)]?.getD 0) && edges book next split ebits ts tail
theorem edges_sound {book next split ebits ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next split ebits ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h => subst h; exact packedHint_sound cut
      | inr tail => exact ih rest _ tail
    · split at ok
      · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact later _ _ (eqOptState_eq found)
        | inr tail => exact ih rest _ tail
      · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound cut
        | inr tail => exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (split ebits : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next split ebits (Fused.children s) data
theorem rowOK_sound {book next split ebits s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next split ebits s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 8
  let xs := wordsFor roots ((code/8) % 64) ++ extras dict 4 (code/512)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 4096
      let bits := code >>> 12
      rowOK book next split ebits s (bits % (2^n)) && chunk book bank next split ebits (start+1) len (bits >>> n)
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x1b,0x23,0x8b,0x33,0x87,0x17,0x10b,0x47,0x43,0x107,0x2b,0x27,0x4b,0x113,0x4f,0x1d55104,0x20b,0x2f,0x1b69840,0x5b,0x9b,0x83,0x8f,0x1348228,0x53,0x93,0x207,0xa3,0x213,0x1f,0x135c714,0x1840004,0x63,0x18b,0x1d55140,0x143,0xba4904,0x57,0x123,0x223,0xc7,0xcb,0x11b,0x2da4904,0x187,0xb3,0x67,0x243,0x133,0x304040,0x97,0xd16584,0x1d5d348,0x30b,0x716584,0xab,0x386514,0xa7,0x28a4904,0x37,0x193,0x3b,0x904040,0x10f,0xc3,0x12b,0x14b,0x127,0x147,0x755140,0x1b7cf38,0xcf,0xdb,0x19b,0x1a3,0xd3,0x40b,0x343,0x183,0x313,0x6b,0x21b,0x33ca228,0x1b698c0,0x6f,0x103,0x15b,0x283,0x163,0x153,0x307,0x24b,0x233,0x73,0x1154714,0x117,0xaf,0x2ba4904,0x18f,0x1b79c50,0x75d348,0x2386514,0x9f,0x203,0xd7,0x413,0x1b3,0x14f,0x22b,0x22aa8a4,0x28e1840,0x28b,0x423,0x1dd6584,0x2da4b28,0x1ab,0x197,0x217,0x443,0x263,0x2084904,0x2da4828,0x1c3,0x20f,0xe3,0x2384904,0x416584,0x1d7cb28,0x39e1840,0x1c7,0x1cb,0x2584904,0xe7,0x157,0x2a3,0x253,0x293,0x5f,0xb7,0x11f,0x12f,0x247,0x384904,0x3186514,0x33ca2a8,0x383,0x3049a4,0x3860c0,0x1d55148,0x1d551c0,0x403,0x228ba4,0xf7db68,0x1d54304,0xeb,0xf7dd54,0x23860c0,0xbb,0x1140228,0x39a4904,0x323,0x483,0xf3,0x1a7,0x1d3,0x167,0x227,0x31b,0x384d14,0x1b698e0,0x22aa8e0,0xef,0x137,0x333,0x714450,0xba4d14,0xd14450,0xf79c50,0x1d57184,0x2cf1c50,0x3bfefb8,0x13b,0x29b,0x1841104,0x16b,0x1a1,0x2b3,0x2c3,0x22a8e0,0x9a4b28,0x9a68a8,0x7b,0x1e3,0x287,0xb84904,0x18c2084,0x1b7cf28,0x1d55348,0x2da68a8,0xd1,0x173,0x191,0x363,0x1c50414,0x3348228,0x39f1c50,0x91,0xf7,0x111,0x2ab,0x16584,0x905140,0x11418e0,0x1b7dd54,0x1df6da4,0x2385140,0x1db,0x38b,0x393,0x828248,0xb84d14,0x11049a4,0x13482a8,0x134a228,0x134a2a8,0x18e2828,0x18e28a8,0x1d54714,0x1d5c384,0x22aaba4,0x27d71c0,0x77,0x121,0x25b,0x303,0x353,0x304984,0x305140,0x1156514,0x1c55104,0x2086514,0x25860c0,0x31c22a8,0xdf,0x1b7,0x1141828,0x1be1840,0x2228ba4,0x31c2228,0x2d,0xa1,0xc9,0xcd,0x125,0x149,0x189,0x1c1,0x221,0x249840,0x2aa8a4,0x2aa8e0,0x616584,0x714040,0x804040,0x9a6ba8,0xb28204,0xb28804,0xb69840,0xba4984,0xd14040,0xd55104,0xd55140,0xf38614,0xf5d348,0x1348204,0x1369840,0x13ca228,0x18c22a8,0x1b69c50,0x2384828,0x25a4904,0x26d1c50,0x31d1c50,0x39a4828,0x3f,0x51,0xfb,0x119,0x19f,0x1af,0x1cf,0x1f3,0x3a3,0x503,0x204040,0x22a8a4,0x284904,0x348228,0x385140,0x840004,0xb29840,0xb2a8e0,0xd14384,0xf38c14,0xf39c50,0xf69840,0x1140014,0x1154d14,0x1349840,0x1358638,0x1b68904,0x1b69848,0x1c55148,0x1c551c0,0x1d16584,0x1d54384,0x1d5e384,0x1dd71c0,0x1ddf3c8,0x22aada4,0x2384d14,0x2514450,0x2da6828,0x2da68e0,0x2da6ba8,0x31d6514,0x39e1828,0x3bfef28,0x3bfefa8]⟩
def extraWords : Array Nat := #[0xffffffffcccccccc,0xffffccccffffcccc,0xff00ff00ff00ff,0xcc00cc00cc00cc00,0xffffffff00ff00ff,0xffffffffff00ff00,0xff00ff,0xccffccffccffccff,0x5555555555555555,0xffffffffffff0000,0xf0f0f0f0f0f00000,0xff00ff00cc00cc00,0xa0a0a0a0a0a0a0a0,0xcc88cc88cc88cc88,0xffff0000ffff,0xffffcc00ffffcc00,0xffffffffccffccff,0xccccccccccffccff,0xffffff00ffffff00,0xffaaffaaffaaffaa,0xffffffff,0x3333333333333333,0xaaaa8888aaaa8888,0xffffffffffccffcc,0xffffffffffffcccc,0xffffffffcc00cc00,0x330033,0xff00cc00ff00cc00,0xaaaa0000aaaa0000,0xf0f0f0f000000000,0xffaaffaaff00ff00,0xf0f0f0f0f0f0f0f,0x33333333,0xaaaaaaaa88888888,0xfffff0f0fffff0f0,0xaaaaaaaa00000000,0xeeeecccceeeecccc,0xff00ff0000000000,0xffffcccccccccccc,0x8888888888888888,0xffffaaaaffffaaaa,0xffffcc88ffffcc88,0x333300003333,0xf0f0f0f0f0f0c0c0,0xf5f5f5f5f5f5f5f5,0xffff8888ffff8888,0xfffffffff0f0f0f0,0xffffffffcc88cc88,0xff00ff00,0x55ff55ff55ff55ff,0xaa00aa00aa00aa00,0x33003300330033,0x55005500ff00ff,0xcccccc00cccccc00,0xf0f00000f0f00000,0xf0f0f0f0c0c0c0c0,0xfcfcfcfccccccccc,0xffaaffaacc88cc88,0xffccffccffccffcc,0xffffffff88888888,0xffffffffc0c0c0c0,0xffffffffcccc0000,0xeeeeeeeeeeeeeeee,0xff000000ff000000,0xffff000000000000,0xffff00ffffff00ff,0xffaacc88ffaacc88,0xffaaffaaff88ff88,0xfff0fff0ff00ff00,0xffff5555ffff5555,0xfffff0f0ffff0000,0xff000000ff00,0x55005500770077,0xff00ff00000000,0xcc00cc00ccffccff,0xffccccccffcccccc,0xfffffcfcffffcccc,0xffffffffaaaaaaaa,0xffff,0xaaaa0000aaaa,0xaaaaa0a0aaaaa0a0,0xccddccddccffccff,0xffffffff55555555,0xaaaaaaaa,0xf000f00ff00ff,0xff00ff00cc00cc,0xaaffaaff00ff00ff,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xeeeeeeeecccccccc,0xff00cc00cc00cc00,0xffffffff00330033,0xa0a0a0a0a0a0a0a,0x33ff33ff33ff33ff,0x5555555555ff55ff,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xcc88cc88cc00cc00,0xcccccccccc00cc00,0xee00ee00cc00cc00,0xeeaaeeaacc00cc00,0xf000f000f000f000,0xfafafafafafafafa,0xff00ff00ff33ff33,0xffccffcccccccccc,0xffff0000cccc0000,0xffff0000ccff0000,0xffffaaaaffff0000,0xffffccccccffcccc,0xffffeeeeffffeeee,0xffffff00cccccc00,0xffffffffdddddddd,0x22222222,0x3300330033003300,0x3333333300000000,0x3333333333003300,0x5555555555557777,0xa0a0a0a0a0a00000,0xaaaaaaaaaaaa8888,0xaaffaaff88ff88ff,0xeeeeececeeeeecec,0xf0f0a0a0f0f00000,0xf0f0f0f0a0a00000,0xf5f5f5f5f5f55555,0xfcfcfcfcfcfcfcfc,0xffff00ff00ff00ff,0xffffffffaaaa0000,0xffffffffeeeeeeee,0xfffffffff0f00000,0xfffffffffcfcfcfc,0x3333,0x770077,0xffffff,0x3030303,0x33003300,0x33ff000033ff,0x1111131311111313,0x2222222222222222,0x3333333300330033,0x555555555555ffff,0x5555555555775577,0x5555777755557777,0xaaaaa8a8aaaaa8a8,0xaaaaaaaa88aa88aa,0xaaaaaaaaaa88aa88,0xcc00cc00cc33cc33,0xcccccccc00000000,0xcccccccc00cc00cc,0xccccccccffccffcc,0xcccceeeecccceeee,0xcccfcccfccffccff,0xccffccff00000000,0xccffccffcccccccc,0xdddddddddddddddd,0xeeaacc00eeaacc00,0xeeaaeca0eeaaeca0,0xeeffeeffccffccff,0xfc00fc00fc00fc00,0xff00ff00fc00fc00,0xfff0fff0ffc0ffc0,0xfff0fff0fff0ff00,0xffff000000ff0000,0xffff00ffccff00ff,0xffffcc00cc00cc00,0xffffcccc00ff00cc,0xffffccccffff0000,0xffffccccffff00cc,0xffffccffccffccff,0xffffddddffffdddd,0xfffff000fffff000,0xfffffc00fffffc00,0xfffffcfcfffffcfc,0xffffff00ffff0000,0xffffff00ffffcc00,0xffffffccffffffcc,0xffffffffff000000,0xffffffffff88ff88,0xffffffffffffff00,0x3300ff,0x333333,0x3f003f,0x5555ffff,0x3300330033,0x222200002222,0xf000f000f00ff,0xf000f003f003f,0xff00ff00ffffff,0xff00ff03ff03ff,0xff00ff33ff33ff,0xa0a0a0a0a0aaaaa,0xf0f0f0f0f0fffff,0x1155135f1155135f,0x5555575755555757,0x88ff88ff88ff88ff,0xaaaa8800aaaa8800,0xccccccccffffffff,0xccffccff00ff00ff,0xf0f0f0f0c0f0c0f0,0xfafafafafafaaaaa,0xfcccfcccfcccfccc,0xff00ff00ff000000,0xff33ff33cc33cc33,0xff888888ff888888,0xffff003300330033,0xffff00ffffff0000,0xffffaaaaffff8888,0xffffcc00ccffcc00,0xffffccffffffccff,0xfffff0f0ffffc0c0,0xfffffcccfffffccc,0xffffffccffccffcc,0xffffffff000f00ff,0xffffffff88ff88ff,0xffffffffc0ffc0ff,0xffffffffccff00ff,0xffffffffffc0ffc0,0xffffffffffcccccc,0xffffffffffccff00,0xffffffffffffffcc]
def p10u3d0 := pageBank extraWords 13 1 9 #[0x1fb]
def p10u3d1 := pageBank extraWords 12 17 15 #[p64 [0x1bf60fec17d8,0x5fb13f6afe957d1f,0xfa3ef41fe83dd41d,0xa5bf4b7a89fd13f2],0x15fb]
def p10u3d2 := pageBank extraWords 11 108 26 #[p64 [0x204fe80,0x8dfa0016f680135,0xfa0901ee42813f20,0x604fc80413f20104,0xbc94c13f20204fc9,0x1813f20404fc8b41,0x3d29a04fc82407f1],p64 [0x10b3a80,0xe6fa020b7a8102d,0xea00397e80115fa1,0x601fe4282dea060b,0x7a858e6ea16397a8,0x5915ea0a04fe8041,0x3fa0104be800a7fa],p64 [0x501ee80,0x807ba4201ee82007,0xba0307ee40007f90,0xa107681841da0110,0x7680440da0210768,0x1041da002ef68282,0xdfa060b7e8042dea],p64 [0xf245e83,0xca17a0a01fe81807,0xba0101fe80406fa0,0x2fe80807fa0021,0x7e81007ba00047e8,0xc2bf90307fe4280,0x7ba0101ee80406ba],p64 [0x40abe85,0x462fa00623e854a8,0xfa0a07de8181ffa0,0x107fe8041efa0207,0xde8101ffa00247e8,0xa1fa0607de8041,0xf7a01079e8101f7a],p64 [0x1017ac0,0x404eb000bfec0057,0xfa06026ec0809eb0,0x87ec00bdfa0a0a,0xbe8182afa010abe8,0x82bfa040afe8006,0x3fa002a7e8082afa],p64 [0x5f6c009ffa0,0x3fe82802fb0600,0xbec0043fa1900bec,0x418fb1800bec044,0x2fa0010be81805fb]]
def p10u3d3 := pageBank extraWords 10 214 34 #[p64 [0x24604bc,0x8301013b2040404f,0x88004013f2022d04,0xb4810b413d200461,0x6f4801c013f200a9,0x4fc8502407f1020,0x901fc4082406f100,0x504fc4102407f10,0x80901ec4002013f1],p64 [0x2d01e6,0x4002c13d2000927f,0xc400240ff1140104,0xbc8300412f232010,0x4bc8083012f23001,0x4bcb800412f2025,0x304bc8300813f202,0x204f88080812e2a,0x60204fc8091813f2],p64 [0x7000be,0x80004a6fa020204f,0xa8080812ea005301,0x7e8005c13f200012,0x37e800048cfa0001,0x16b6800085bda000,0x387e8000153fa14,0x901ee4082407b90,0x20901ae4102407b9],p64 [0x20c0b3a,0x8c0042cea0c020b7,0xa8005c2dea0c040b,0x6a800402dea00023,0x97a8000011f90073,0x1be400142df9081,0x601ea4002c2dca00,0x163a7a800202de90,0xb04f6800249ff9],p64 [0x20c1036,0x8c00440da0c02107,0x68080841ca020210,0x328005c41da0c041,0x668101041ca0010,0x107680004bada000,0x22ef680000e9fa00,0x1603fe450042cea0,0xc010b3a8c8042cea],p64 [0x3246e,0x4102007aa0042046,0xe8080c1fb9020307,0xae4280c1fb910030,0x7ee4002807f90001,0x1fe4000406f9000,0x2fe4000807f900,0x401ee4500440da0,0xc0110368c80440da],p64 [0x20307be,0x400141ff9080307e,0xe400201ff9000b01,0xe68500406ba32010,0x1ae8080cacba2201,0x1ae8501406ba020,0x501ae8080807aa02,0x201aa8280807ba0,0x1701ee8090806ba],p64 [0x102be,0x8300807ba020201b,0xa8001405fa000315,0xfe4000484fa00050,0x26e8101007aa0010,0x1ee8000811ea020,0x30abe4100c2bf908,0x30aee400202bf90,0x3fe4300c1fb9],p64 [0x3001079e,0x830101f3a020f241,0xe8083ca17a020f28,0x1e802581f7a000b0,0x1f68000c9ff90c01,0x1ae8000c43f9020,0xc01ae8c00406ba00,0x12b3e8004402fa0,0x20310be400280afa],p64 [0xf03fe,0x450041e7a3201079,0xe830081f7a020207,0xda808081e6a00170,0x7de830101fba0404,0x7da800401f7a000,0x1243e80004a1fa00,0x1283e800012dfa0,0xc01079e808301e7a],p64 [0x4040afa,0x8002862fa000118b,0xe8000863fa000418,0xee800012bfa00012,0xa3e80008a9fa0017,0xabe810102aea001,0xabe8105462fa08,0x1518ae802542afa0,0x4152a3e8002c1f5a],p64 [0x210ba,0x800011dfa000615f,0xe8000457ea000115,0xba8000171fa00040,0x3ee8300809ab0004,0x15fa8000111fa000,0x62f6e80008bdea00,0xb0ab6830082afa0,0x2020aba830102aba],p64 [0x38fe,0x8000506fa00015eb,0xe8000436fa001910,0xbe8003042fa00181,0xbe800050efa0001,0x343e80004e2fa002,0x143be801a042fa00,0x2138be800080ffa0,0x210fa8080842ea],p64 [0x5ff68000025fa00,0x127be800040efa0,0xa10be8001842fa]]
def p10u3d4 := pageBank extraWords 9 83 39 #[p64 [0x20481fe200,0x80903ec70080809d,0x11010b412c200123,0xb5a40160901f448,0x3012035880880412,0xf100a02825e20020,0x504bc48081203708,0x280813f10050202,0x7628080901e84040,0x1203d880102013e1],p64 [0x22ff200,0xa040b6a40002416f,0x4800000f9da00101,0xb5940160901e648,0x81203d490102406,0xa90011680d320042,0xd01e64000f809e90,0x4813f10010493,0xde20020903bc4004,0x12837880082436f1],p64 [0x580fb200,0x20c01ae400022017,0xc8000280af900000,0x815f20020201ba40,0xa02fc80001409,0xb90020200f520001,0x1ee70080820c50,0x808baca0000004,0xbf2000023a7a8010,0x2c07d480000811e9],p64 [0x28aff200,0xa02026a8010062bd,0x480000d11b900004,0xafd2808030aea40,0x81015f48000040e,0xf90000101ff20000,0x403ee4014080fdc8,0x9a006b90050580,0xd340008e01ee4004,0x6485c80002091b9],p64 [0x20201f5400,0xc0415ea8018045ed,0x56010102aaa00005,0x8c5b40040418ea90,0x102a315500022c2a,0xf90000903ff20080,0xf03ee7008080f950,0x600c42b90000888,0x5f2000010dbe4000,0xa0b6d00001442f9],p64 [0x5f768000,0x412f50000ac0ff9]]
def p10u3d5 := pageBank extraWords 8 13 39 #[p64 [0x4857e900415,0x81f5200a0415ea40,0x80807d480001416,0xd900501013520000,0x2097a4000f803cc9,0x10b406890020902,0x7c28080903e84014,0x160968d0101013a1]]
def p11u2d0 := pageBank extraWords 13 1 9 #[0x1fa]
def p11u2d1 := pageBank extraWords 12 31 17 #[p64 [0x59fd,0x17e877f453fa66f,0xd027e8eff467fa14,0xfd2c7e9f7f41bda6,0x7fd147e8fff407f9],p64 [0x20fe82bf44dfa06f,0xd0f7e8bff527fa01,0xfd00be893f49dfa4,0xfd09fe8dff447fa]]
def p11u2d2 := pageBank extraWords 11 202 26 #[p64 [0x1301ee4d,0xc07f92301fe56407,0xf90201fe47407f94,0x201fe41007f90401,0xee45007b95801fe5,0xf407f90d01f64a00,0x7f90801fe40011f9],p64 [0x11fbe80,0x87ffa4101fe42807,0xf92601fe41807f91,0xe01fe4bc07f99301,0xfe40407f90101be4,0x9007f903257e4140,0x7f90002fe50007f9],p64 [0x106b680,0x81bda1d06f68101b,0xda0133be808cffa0,0xa147e81851fa001e,0x7e80078fa40147e8,0x7451fa00177e8105,0x1ea0a1ffe8047ffa],p64 [0xa0a7e81,0x829ba010a7e80428,0xfa020a7e8001dfa0,0x77a818b1fa001e,0xfe8007afa00567e8,0xa4fbfa004f7e8281,0xbda0606f68041bda],p64 [0x87e81,0x3bfa411dfe82877,0xfa000c7e80477fa0,0x11dbe80877fa001a,0x7e42867fa0119fe8,0x466fa3719fe88c6,0x7fa0219fe80065f9],p64 [0xa027e89,0x809fa06027e81809,0xba1e027e8bc09fa0,0x1027e80408fa1a02,0x7e86808fa04127e9,0x9fa23027e8080,0x9fa02027a84009fa],p64 [0x60efe80,0x43bfa010ebe800ff,0xfa0012fe82853fa2,0x90f7e8bc53fa0114,0xfe80452fa0214fe8,0x4ccfa00557e808c,0xdfa00647e90409fa],p64 [0x6017e80,0x83dfa2f017e80405,0xfa01017a80404fa0,0x1013a80849fa4e01,0x7e80839fa000e7ea,0xbc05fa020bfe8002,0xffa6e017e84c05fa],p64 [0x109be80,0x6dfa061bfe8786f,0xda0040fe81847fa0,0x111fe80446fa0028,0xfe818b3fa001f7e8,0x7cfa19017e8003,0x3fa0a017e8084dfa],p64 [0x1123e80,0xd9fa000ffe8003f,0xba002d7e8289dfa0,0x1277e8049cfa0058,0x7e80481fa01203e8,0x99fa00597e8282,0x7fa0609ee80427fa],p64 [0x120be82,0x803fa0a00be8044c,0xfa0600fe81802fa0,0x10f3e8bc02fa0135,0x3e86402fa01063e8,0x6002fa011c3ea080,0x2fa01113ea0002fa],p64 [0x631fe80,0xc1fa0a037e8180f,0xf90003fe4008ffa0,0x22fe80073fa0053,0x7e86403fa01067e8,0x19fa1800fe8007,0x1fa00117ea0003fa],p64 [0x13fe8004fea0064,0xfe82817da0005fe8,0x17da0030fe8284,0xcfa0056fe800d3fa]]
def p11u2d3 := pageBank extraWords 10 448 35 #[p64 [0x8823f2000,0x8fe4000208fc80,0x410f90004093f2,0x40047e4002608d,0xc8008c11f9006802,0x3f20002047e40004,0x8f4800203bf9000,0x4013720014046e40,0x100dec8002051e9],p64 [0x28a3f2002,0xe01fe4105003d480,0x185f9000412bf2,0x5047e4081003f,0x48010811f9000200,0xf720041047e40014,0x8fc8009811f9000,0x3023f2001e047e40,0x5e08fc8002131f9],p64 [0x20a00f72000,0xe01ee4001c03d480,0xf407f9001e80df2,0x52c7e4015803f,0xc8027807b90a0680,0xfb2020d01f64041a,0x36c800141bd9020,0x680fb2080d01e640,0x7803fc800f006f9],p64 [0x1a0200d72082,0x401ee410064adc82,0x81007b9000281372,0x460401ee4080803d,0xc8101007a9100200,0xf72001001ee4103a,0x3dca101007b90a0,0xa00f72021401ee40,0x428035c8001429b9],p64 [0x1280ff2024,0x201be4980803dc83,0x1007b90002813f2,0x800401ee4080803f,0x48004007f9000002,0x3f2820401ee42808,0x3dc8f01007b92f0,0x200f72020401ee40,0x408035c8d01007b9],p64 [0x2f0100ff2020,0x201fe4040403f480,0x80806f9010100dd2,0x42401fe408064af,0xc8280807f9000280,0xbf2041c01ee40038,0x3dc8005c07f9130,0x100f72021d01be40,0xfe03fc800143bf9],p64 [0x284f72003,0x601ee4786e03ec80,0x20407f900028dff2,0x22301be4000a23f,0xc8014407f9001f00,0xff2003e01be4000a,0x59fc8c80807f90a0,0x100ff2042601fe41,0x80403fc8107807f9],p64 [0xa0280df2020,0x501be4000aa2fc80,0x1529f90005017f2,0xa02be4000c057,0xc800143cf9000081,0x7f2000102be4000a,0x247c8090006f9002,0x600ff2141301ee40,0x42603dc8084c06b9],p64 [0x10600d72300,0x101be40470037cc1,0x406f9011100df2,0x2032b3e44402037,0xc8004402f9011200,0xdf2006c01fe4003e,0x3dc8016807f9000,0x15ff20203253e40,0x19a03fc8026407f9],p64 [0x5300ff2000,0x62fe4041803dc80,0x3007b9001c00ff2,0x2201fe4002201f,0xc8090406f90a0080,0xdf2022601be41802,0x37c8087806f92f0,0x80df2026a01be46,0x402037c8083006f9],p64 [0x1010fdd4003,0xf0bfc8004e03fc80,0x9c07e900001fbf2,0x140b01f64001603f,0xc8002c07d9003080,0xff2142601be4015a,0x3fc801a407f9000,0x17f2004701fe40,0x8a03dc800e407f9],p64 [0x12837b40c0,0x406e6808080de500,0x401bda010119dd4,0x2803fe4000c3c7,0xd002c478fa000032,0xff40006177e80000,0x17fd000b83b7a060,0x20a354002e027a80,0x163fed008087fea],p64 [0x30f5f400d,0x81ebe800008ffd00,0x157fa00001dbb4,0xd03f6428020d6,0xd030041ada190083,0x5b4020c06b686002,0xd6d030081bda010,0x103794020206b280,0x2e0ded008741ada],p64 [0x180085174021,0x4113c8180414dd00,0x80828ea000010ff4,0x6076e800020ef,0x5000041cea000103,0xbd40000157e80014,0xef5000181daa001,0x803bd40030073a80,0x540ef5001600ff9],p64 [0x1118cdf4020,0x219fa80404337500,0x2865f900008cbf2,0x1193e4006e32f,0xc8008c65f900010c,0xbf2001405f680028,0x7dc8000075fa000,0xa08be40c010a2e80,0x23a7d0000074fa],p64 [0x12813d4000,0x4dfe8004e3bf500,0xec17da000006ff2,0x1800be804760c5,0xd0006005fa01010e,0xdd400411a7e40014,0x34fc8000469f9000,0x8d1f200002e7e40,0x434fc8002c67da],p64 [0x20f013d45e0,0x2027a8680404f50d,0x808ea0202093d4,0x40bfa8182004d,0xd0006821fa000d04,0x1f40002027a8000c,0x10dd0000421fa000,0x841f4000061fe81,0x8081ddd000403b7a],p64 [0x180081174000,0x6026e81834045d00,0x7c09ba0000197f4,0x4c027a8184604d,0xd00010a3fa060101,0x3740202027a80404,0x4750c80809ea0a0,0x1013d40426027a81,0x80404f50300809aa],p64 [0x1010a7d4020,0x214ba8005217f900,0x554fa0101199d4,0x697e8004e04f,0x50000149fa000581,0x3b4000403fe41808,0x7dc800100fb9002,0x3813f40045026e80,0x7204f50300408ba],p64 [0x60980b74021,0x3013a8000010fd00,0x86dea000987374,0x1d03fe404441d7,0xd00000f7da00002d,0xbf2000612fe80002,0x25f5000044aea001,0x482fb400291cfe80,0x4521e7d008a470fa],p64 [0x127009d40c0,0x20e6e804041cf500,0x80838ea0000871f4,0x2af013a8003217f,0xd008082fea010105,0xdd4000a0bfe8000c,0x17fd000042ffa000,0x85df4026e017a80,0x4dc0275001b82ff2],p64 [0x101079d4001,0x900be804040c7d0c,0x404fa000089dd4,0x3201013a804040c7,0x50c00404ea01010e,0x1d50401013a80404,0x22754000404ea010,0x1091d400020ffe80,0x41fdd00008b5ea],p64 [0x10b3b4000,0x23bfe800040bed00,0x8d3ea060118fd4,0x2307e8180407f,0xc800080ff9000013,0x7f4000222fe80004,0x39f50000819fa060,0x809f40002067a82,0x80202750300404ea],p64 [0x1bff400b,0x200be81802135d00,0x4defa006d805f4,0x213351e86002135,0xd000186dba001b81,0xff2000005f680046,0x7fc80004a2fa000,0x1e7f4005903fe40,0xc3e7d003687cfa],p64 [0x9b1f4000,0x3d76800021f7d00,0x6bf9000087d74,0x1f316e8003e35d,0xc80000c9fa002702,0xfb4000042fe40160,0x17d0036402fa000,0x933d40001263a80,0x260bed0004c0fb9],p64 [0xc831f4000,0x1573e80002917d0c,0x418ba000c031f4,0x30010dbe400021b7,0xc8003070fa0000b4,0x5f40001503e80002,0x9f7d000050cf9000,0x6089f40001673e80,0x2447d0000488ba],p64 [0x831f4000,0x10dfe428020b6d00,0x416da0000985f4,0xa063e8000207f,0xc80004c0fa060083,0x1740c0103be40002,0x77c800048efa000,0x915f43201163680,0x22c6d00004eefa],p64 [0x16ff4002,0x72dfa801a627f500,0x177f9005082fb4,0xc705f6800008cf,0xc8009816da000017,0xff2000605f6800c6,0x7fc8001825f9000,0x501ff2001203fe40,0x12fc80000abf9]]
def p11u2d4 := pageBank extraWords 9 406 42 #[p64 [0x5e0204,0x7a400102131e9002,0x202047a400004405,0xe9000408127a4001,0x7011a90000080bf,0xa400980811a90000,0x25047a400004409b,0x9000408026a40000,0x4011b9000414046a,0x40000201da900040,0x806f240000b811e9],p64 [0x20c04,0x2e400004402f9000,0x1f046e40000013b,0xf900004c047a4000,0x4427b900000828f,0xe400004405f90002,0x2047a400080810e,0x900001c046e400c8,0x811e9001402047a,0x400109811e9000c0,0x2047a400107811e9],p64 [0xa0414,0x6a401701007a9000,0x408257a400280811,0xe9000005026e4001,0x1007a900001001e,0xe400000151f90000,0x27047a400002c11d,0x9000069047a40001,0x1c11f9000039047a,0x40001ac117900000,0xa08be400003011b9],p64 [0x3d02,0xbe400023c07f9000,0xab01ee40001d807,0xd904180d01a64008,0x8041ad900140506b,0x640008141ad90404,0xd01b240028081bd,0x9000a0406e642020,0x34078900200d01e6,0x400035478f900003,0xc02be40000145df9],p64 [0x14050a,0x2e400081428b9040,0x41401aa400280829,0xb900004301ee4000,0x83807a900020e01a,0xa40000141db90004,0xe01ea40000a807b,0x900140e01ea40180,0x3807a900600e01aa,0x40000141da900540,0xe01ea40003587af9],p64 [0x341001,0xae400284009b9000,0x21001ee400084006,0xb9000005086e4002,0x8103bb900201d01c,0xe401281007a90000,0x9b01ee400a02c079,0x900003a01ee400a0,0x8807b100023a01ae,0x40000e806b904282,0x201ac400880428b9],p64 [0x85101,0xee410101007a9040,0x40401aa400280809,0xb964040401ea4a01,0x1007a9083c0401e,0xa6f0101007a96804,0x401ea5a0101006a,0x908082401ea42020,0xc95a914040401ea,0x400280809a900081,0x701ea400d04007b9],p64 [0x7e02,0x6e40058100799008,0xe0401ee401c81007,0xa9002201022e4008,0x86808b900006501e,0xe4000010afb9000a,0xa2026e4002a5009a,0x9001405022e40028,0x7808b9000205022e,0x400d01408b9000a0,0x4122e400288c09b9],p64 [0x50b,0xfe410980806a9000,0xa13016e40010d807,0xa900007b01f64000,0x1fc0af900022501b,0xa40000144bf9000c,0x5022e402601007a,0x9084c0401ea46010,0x1007a9000a02027a,0x400000811e9004e0,0x401ea400029007b9],p64 [0x41f01,0xee400116807e9000,0x22bfe400126407,0xe900000552fe400c,0x81404f9001405013,0xe400301404f9000a,0x20f3e400081404f,0x9000205013a40028,0x848f904041c01ea,0x410107006a9000a0,0x20e6e400087006b9],p64 [0x3e02,0xbe40010b007d9000,0x40b01f6400001405,0xf900004d01fe4001,0x11407b900043901f,0xa400103007b90004,0xc01ea410103006b,0x9002201013e40008,0x9c06e904040c01aa,0x410108806e900220,0x1013a410109006e9],p64 [0x511,0x3e4000014d8f9000,0x52d3e400982c07,0x9900006f01ee4000,0x9bc06b904266a018,0xe400880426b90014,0x509ae400081426b,0x90000051b6e40000,0x2c07d9000a1e1bb6,0x40002040af900007,0x901fe400035c7cf9],p64 [0x21f01,0xae400019007b9000,0x12bbe400282c06,0xd900000536fe4000,0x14dbe900000553f,0xe400001417d90014,0x505b6400001416f,0x900000505b640000,0x14c2f900000523be,0x400001472f900020,0x5062e400001470f9],p64 [0x182201,0xae400091006b9000,0x13c3e400600cac,0xb900026b019e4000,0x83006b90000112b3,0xe4008804d6790022,0x16336400880520f,0x100001908be40088,0x418b900001808be,0x400004470f900001,0x1113e40001e807d9],p64 [0x4c0b01,0xb640000280af9000,0x3c7e4000004fc,0xf900020b01b64005,0x3006b900000102b,0xe400091406b90000,0x151be40008b006d,0x900320c01ae4000a,0xb806b900300c01ae,0x40060e006b90002a,0x1ae4000a7c06b9],p64 [0x20d03,0xb6400083436d9000,0x40d03f640008941a,0xca00080d03e64601,0x101b8a000012147,0xa40000f00ef90000,0x3c423e40000b80ff,0x900082803ea40030,0xb809aa00005b01ee,0x401396c07a90000a,0x813fa405082c0799],p64 [0xe03,0xee40030041caa003,0x1072a80030081d,0xaa000006156e8000,0x454ea00000b077,0x280000380fa9000c,0x30072a80588c01ca,0xa000c2a076a80000,0xc054ea00003d03be,0x40000f56af900000,0x60fe40000481bd9],p64 [0xa2e,0x3e4000004b8f9000,0x2021a3a400017005,0xf900000b19764000,0x88c64f9000202197,0xa400080864e90000,0x14096e40008500eb,0x90000441d2e80008,0x5036b900041403ee,0x400000874ea00000,0x621ee800000486ea],p64 [0xc040b,0xea80080100fb9000,0xc1a082e800300809,0xaa00001003ee4003,0x420ba003001082,0xe80020740fb9000c,0x25026a800000025f,0x90000010dbe40000,0x837f90000271a7a,0x400000199f900000,0xb1a76400083068b9],p64 [0x41a,0xee40118100fb9000,0x4e7e80010100f,0xb9180202022a9800,0x80808aa00042c027,0x2800102c09ca0004,0x403fa46010100fa,0x900040403ea40001,0x3409ea000445026a,0x860d00808aa00041,0xf026a8000008cbea],p64 [0xb0b,0xf6800005c0ff9002,0x60203ee40030086d,0xaa0000120efe4000,0x940ff9000225113,0xa800000097f90000,0x625ee400004809b,0x900004b026e40000,0x10abb900020403ae,0x400081036b900000,0x403ee400d0100eb9],p64 [0x2020d,0xbe400080858ca000,0x2023bba800080922,0xea0002020dba4000,0x8090ce900040c113,0xa800080888aa0000,0x21afe40008083ea,0xa00041f316a80010,0x7c6bb9000002327a,0x80010700fb918020,0x20e2a980080838aa],p64 [0x13c,0xba800000113f9000,0x3e03be40000f966,0xf90000023afe4000,0x8bff900046303f,0xa400300825e90000,0x2097e40010480fe,0x9000002097a40000,0x8abf900020203be,0x400080816ca00020,0x2303a80008080ee9],p64 [0x124,0xbe40009101caa000,0x24424ae400000492,0xb90000011abe4000,0xa5f900021f1aa,0xe40001886bb90000,0x1f296e40000050af,0x90000015a3e40000,0x4c25b900021303ae,0x400084c36b900003,0x603ee400008c25f9],p64 [0x109,0x7a4000004bef9000,0x20c03ae4000004aa,0xf90000013abe4000,0x3058da00000146b,0xe400c00424e90002,0xc0dae400004436f,0x90002680dae40000,0x424f90002120dba,0x400000424e900000,0x15d3e400000578f9],p64 [0x275bfa40000,0x2d73d900000b03f6,0x40000012ff900000,0x1463e400003016da]]
def p11u2d5 := pageBank extraWords 8 136 41 #[p64 [0x2808,0x80dc4800a2e026a,0x4005010135200004,0x416d908081808548,0x42c04724002058,0x239200013411e900,0x81808d480041f04,0x6a400001277d2008,0x80839a900440404d,0x4800011086e40002,0x1823520000a811a9],p64 [0x14,0x280b4c80043a01aa,0x40012180d5200001,0x487b90044020e548,0x205072a4005010,0x3b520008a806a900,0xa2adc80160e01,0xe240111803952005,0x141ca900c00a0e5,0x480602a01aa40051,0x503b52000014ecd9],p64 [0x134,0x803d4c43402022a,0x40023280f5200101,0xafa900154a04d4e,0x40a02022a5405010,0x115250107808a9d0,0x1404045494040412,0x2a40050205f52008,0x86820b900680a105,0xc802201082e40010,0x28417200289409a9],p64 [0xa4d7cc402020e2a,0x4005010db5200001,0x4f6d930140404548,0xa6d026a400002b,0x3f72002a9c09a900,0x1416044c800a4702,0x2e40051c81152000,0x27007b9880404045,0x4840a02022a442c0,0x200f122058100789],p64 [0xb8,0x807d480180b01a6,0x400c1600d320009a,0xd20710000222c6c8,0xa6d2dea4000029,0xe9b200084d463900,0x14260b4c80000505,0xb6440c1100d52000,0x808f0e9004404227,0x480046401ea40050,0x10b1b200280816d9],p64 [0x412f4800001652e,0x40002e02db20000e,0x892b900082812d48,0x4303ee4001070,0x1d5200083836a900,0x81c07d480002a03,0xee40300701d52018,0x3908a900a81c07d,0x480041206f244040,0x681f120000b825e9],p64 [0x808,0x807548404040daa,0x40000112fd200300,0x897a900089604d48,0x4042aea7402020,0x1d520010106ba900,0x102e07d480001025,0xee401a0801d72001,0x100fa900002012d,0xc80021003ae40010,0x806d720128100fa9],p64 [0x4,0x4757480020246ba,0x4001011255200000,0x8a5e90008c435d48,0x41f296a40020e0,0x4b521010700ea908,0x8381b548000120b,0xfa40130104b52001,0xd80fa900004a12f,0x4800001492e40000,0x303f200104809a9],p64 [0x1a80b6c80020e24,0xaa40012214952000,0x94892a9000002897,0x48000024bfa40010,0x117dd200080824e9]]
def p11u2d6 := pageBank extraWords 7 5 39 #[p64 [0x80924a9a021601,0x1134040b02224014,0x9a045480282c1c89]]
namespace Cp10u3d5
def R := chunk book p10u3d5 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem c0 : R 0 8 (p64 [0x2,0x5000b40000000000,0x8a0000000000aa00,0x5812008ce00,0x8230000949,0x400780ac094e0b90,0x100020000000c200,0x300040001e108,0x491802505280000,0x10c00000010,0x154401284010118,0x800108000004300,0x2000000840002c,0x100200004240941,0x7c000000000c002d]) = true := by decide +kernel
theorem c8 : R 8 5 (p64 [0x4010040000,0x2108001080a05a3,0x8c21184211b006e,0x210842318001000a,0x411005810040460,0x2000420000010c00,0x800000210000b0,0x4020002908420b9]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk book p10u3d4 p10u3d5 13 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem c0 : R 0 8 (p64 [0x210250008020,0x8400c0001040200,0x8400084000002180,0x10000004200016,0x81b000020104a1,0x3101081280800100,0x4010040080401004,0x108020080248043,0x7202000400000b0,0x840002c010360000,0x40b09429e206c426,0x84c103621184660,0xac2a0882128c660a,0x422081b108c63705,0x11044309e261840,0xe9b82f198207453c,0xf0004000000000,0x59400000400000,0x2c000080000c60,0x220075800,0x2c0b0240b6000,0x581000016048161,0x2c0000000800412,0x80000040b0b02188,0x1bc08c0842108421,0x1280f98461002216,0x142799c210844119,0x4610846109e611b0,0x2d50c20ff1104410,0x84210a8611844110,0x4413044508669190,0x22090217046338c2,0x40846138c2360c2d,0x18424e0000000000,0x5840068040001e,0x804a05181d003400,0x3d2008c00035a10,0x9e0000400744011d]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x2,0x1004213002109021,0x94a119001104210,0x802100a600042008,0x201c400e1108421,0x9822098610acc10,0x8420144241b06108,0x421184c308c16906,0x6140c1a85a2830c2,0x1180180201442088,0xf311e622fc479a8f,0xd078048009000000,0xc20000030800078,0x21400030b8d3f05,0x9e0960ea63c1cc1d,0x12c3e80000000000,0x7006100009004,0x28000601941cb4e0,0xe8960e8960ea621c,0x8e60e8b221221088,0x80f4481084241846,0x4088800c44120421,0x8c6320441105213,0x48306a290846338,0xc8110d8320503205,0x15910902408c241,0x9c22088240842130,0xc6308441104c110c,0x1a8a022204230986,0x11b06140c2118010,0x83a80802100420be,0x21881c8ea020004,0x100401002010002,0x58420001600,0x81b000020584a140]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x1084242c1a836421,0x804cb42ea043212,0xf89a1a92100d58,0xc20c334040100000,0x2100900042010,0x40681230860b008,0x10800584201000,0x248c0000c213c581,0x2210848108461066,0x640842108c630882,0x12846409583214e3,0x95c62b9cd0cdad0e,0x4217042226000200,0x1201200012017,0x8800058000480400,0x71280004200202,0x20980048040004,0x8098020b01c8a50,0x88410902108c2320,0x44208421085c3184,0x4208421184640882,0x11840d99022205f3,0x60c815903a9902b0,0xa008424204211846,0x40888109021084c3,0x18c811042130460d,0x4422104230986408,0x86c19028202f3205,0x13b110821204211,0x8422104210842e18,0xc221042108c23204,0x4108c206cc811102,0xf9b02b207532141c,0x8988842420421184,0x22204240842130c6,0x320441084c118351,0x888108c26190221,0xb028202f32050127]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x84c109,0x82a084223055303a,0x23201d07c441081b,0x10842328c8178421,0x3182309864088c10,0x8cc1190221b02213,0x1c8a02e42108422,0x81bc08c0d86a210,0x81b130422081b306,0xa2306a2108422194,0x61784230362308d8,0xf0884c0862145108,0x4c108422088c308c,0xe88821036210882,0x2194615842131822,0x184c308841104433,0x4611ac221908c07,0x2215410848108461,0x66640842108c630,0x8821284640958322,0x4a709c72b8df7016,0x1984e1c842e08448,0x8120024000000308,0xc20001e0085,0xc254a1c1a782,0xcf04b07409e0e60e,0x8962120000000400,0x4048120484a10c00,0x4048120484a0,0x4b04a09024097,0x80b1000404812043,0x168b98661c0f0af,0x16000000014000,0x2001a002,0x4000362500000000,0x40000020846,0x8202c004000000,0x808024006f0a0001,0xa0681a06b0000004,0x68120684a013417,0x80809009a0244010,0x6b813f01a804f163]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x21084210844a0,0x3e61184078858125,0x4670842110465184,0x211a82308d816a86,0x107d088220842108,0x54308c2208822098,0x222bc67190220902,0x17046718c240846e,0x8c2318c2d184244,0x45f88bf11922,0x8d405f80bf11fa0f,0xf0016000000180,0x610000040c2,0x400020398ba04f41,0xce839e873e0961e0,0x2000001201200,0x120178800058000,0x48040000d1280004,0x2002020020810048,0x400050009802099,0x8145008c01014200,0x8421084234fe611c,0xc46993f317ea1dc4,0x685c98c6318860d,0x546538c606c35318,0xc642b0a3036a318c,0xa0d4ca328ca0b41b,0x32106606a1690665,0x194850a000000000,0x161001a01000,0x7a012814279800d,0xf480230000d6,0x840d0002d0040113]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x2,0x108880f448108424,0x1846408880444412,0x42108c632044110,0x521304837848108d,0xc31902218c640a06,0x40a02a8212048118,0x1d119c2208824084,0x2130c6308441104c,0x110d212044408466,0x8c2360c28184230,0x210750100420084,0x17c043103917c040,0x80200802004c00,0x400000b0840002,0xc01008000ac01284,0xec04204a00100401,0x808800020900010,0x8001080000043000,0x2000000840002c0,0x1008000a401084b0,0x4204a0200040100,0x4010026000401004,0x2008020092010c1c,0x808001000002c210,0xb004020002b00,0x4a14a10362130426,0x81b108c23305615,0x441094633052110,0x40d884631b828088,0x22184f130d411b82,0xf198207452800f00,0x400000000000594,0x400000002c2,0x8000142000000,0x1e000758000002c,0xb0240b600005810,0x1604816130000,0x780041280000,0x560081bc0b1c113]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x8401084c0084,0x240842c184640044,0x1084200840988001,0x8020080d1003844,0x2108426088261842,0xb30421081310906c,0x184210846608c230,0x6a169850305a198a,0xc30846040108421,0x11042108c233,0x1004223402120,0xc0108061181b0184,0x6403000fa1084840,0x8461184440882408,0x42130c6308441104,0xc110d0120c870846,0x608c2360c2818422,0x62408421090a1084,0x2118c611042370c6,0x118c6408c2b39bf7,0x416e5ac350c44382,0x500888700000001a,0x1201058000000,0x34090082c0000d0,0x120104000240900,0x81685a248a94105a,0x16b81213b318c651,0x946429c6218c6306,0xaa52a5e319123194,0x1a9946520c4505aa,0x33141a988a32986e,0x2a5212c108421090,0x2130c23084211082,0x10a86c0ac4108423,0x304611846608860d,0x42d3305c30883118]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x42108421,0x44c084606c0220,0x84210044308c8008,0x42054420088,0x2100005184100000,0x1280209c43788,0x15111a22fc49fa80,0x1096318c631880e8,0x7aa328c0aa8c6318,0x8656146303723194,0xe99465194169a80,0xe99125182d1242d5,0x2142766318c6303a,0xa328c8520c4348c6,0x919421a946919123,0x194199946520c452,0x946a29c6228d8e60,0x435394e145108421,0x842218461085410,0x844208ca1588210a,0x9430a861108211a8,0x2308c232044c09f8,0x1180180630002321,0x40508c3785aa3084,0x6118c2118c6408c2,0x3181330668040108,0x4200842618021084,0x8c08021084010842,0x84011980100334,0x4212102108c23204,0x44084810842618c6,0x4088210982309022,0x10423304640886c1,0x9028202f32050136]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x210842120400080,0x4008402080400844,0x6980210842108cc0,0x842100c21190011,0xc23301800960846,0x18c211846118c46,0x88c672846118c251,0x941a884a329c2118,0x2d118c1cc2c08423,0x11a6234c469a3531,0x1b83cc47e8411886,0x918c6303aa528ca3,0x20c4310d23214435,0x8c87190e31940e99,0x46538ca0b546a1a8,0xe5194e329ce50a00,0x90407c4412102410,0x2f15948d05e22190,0xe109021084c318c2,0x20842608c2418444,0x846608c811b0282,0xc810aa084242042,0x1184222042408421,0x30c6320441084c11,0x8481110211982320,0x4436050405e640a0,0x2440200042000001,0xc00008000002100,0xb0040200029084,0x2404e8195018a16b,0x6202e00c44c44110,0x4840882b08841215,0xa110c87088212042,0x10886318441084c1,0x184830888108cc11,0x902360442190214a]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x401604,0x119db302e6234c5,0xf993fc00a23f4230,0x400080051817304e,0x6234c649847c1e62,0x3f42304632842119,0x3f345a611cc4698b,0xf51e623f423046c0,0x80676cc13988d317,0xe68b702088fd0821,0x902108463184810,0x84c11848108dc318,0x4631850329c32b9b,0xf72d60eafe218828,0x4443842108c0160,0x420186f304e6234c,0x5f99e7c082203c28,0x2d118463084650d,0x2a73d45fa9e70b4f,0xf304e61bc280c60d,0x4c631958548c4519,0x863181d074ca303a,0xa71880ea8c0d98ca,0x74ca91a0a074ca0,0xb4c842b86a05ba31,0x140e9940eb952186]) = true := by decide +kernel
theorem c80 : R 80 3 (p64 [0x12000,0x160480a000000000,0x45180004802003c0,0x163949f0dfe0630a,0x47cd686610884800,0x114000000,0x4378819111a24,0xfc45f8859500e17c,0x308c83084630842,0x11846302e6308c81,0xc6118421184606,0x70a308c6418c80f5]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80)))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk book p10u3d3 p10u3d4 83 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem c0 : R 0 8 (p64 [0xc4310,0xc631b06518a9518c,0x431304510c6c2946,0x5194651526519585,0x60a952a853d4dd39,0x4dd394dd5a4ed32c,0xdd394dd3945f0444,0x1922220c912100a8,0x902e090670906438,0xb511105889081110,0x64890210848308c8,0x1110078882408421,0x18c6408822088260,0x90630452108c2419,0x221b0640a0640a0,0x41a240902420b712,0x105a8902418a9120,0xc8716e2220ab1204,0x811105d89089f448,0x12048e18a9120c87,0x1c222200d1104810,0x842618c640882208,0x826090630450108c,0x26190221b0640a06,0x40a0488842013437,0xa84152871ae80450,0x86a113423857816e,0x375c89a0cd417682,0xee868a0d12a58341,0xa3ca3a891b8e141b,0xe549aae346873b8d,0x1a24637042c48589,0xab2ac85590b181b,0xe42adc7490b12100,0xf215642ac85d9244,0x35042ac842c4849,0x1284109001c8c52,0x492220855b0c5195,0x120481084412d221,0x84c2bc0b308c538,0x809115e82dc44419,0x224091833d46e98a,0xf716e2f20ab11045,0x78842670ca314e23,0xc4411045795e028,0x8af31da22bc42308,0xdd314e2b1b062bc4,0x6195e0098af11ba4,0xf746519461a342c5,0x8649a2d0952c2a58,0x3d0afa15e02d0b1,0x2bc0331ced2a594a,0x50b1a19254d1832a,0x6854a56c195274d0,0xe72a5074acf3a1ce,0x6895341d1d4350d4,0x3455c0abd40e7a43,0x5045f461e8ab8157,0xa30c012bcddd6b47,0x39cfa39f45dd183d,0x68d9d157ad53491d,0xd1d157435523190]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x5e11,0x421084230850110,0x4417956315221084,0x6350c53a042508c2,0x360c2314a905d4a3,0x34f5374d7374d737,0x5bd3b4ff374e5374,0xd719a00000002420,0x160481610,0x1b00082500,0x816160cf114f,0x8603ac3357f5fd86,0x5b0cd619a8795a2c,0x6000000003600001,0x2d1b220000400146,0x2a4000001e008c00,0x80000805489466b,0x1657a0657a065780,0xa57a9657a066e9ca,0x2f80200800000400,0xd080020080200,0x80803c6709002000,0x4002401090000004,0x10000101025218b4,0x206840d001a26f2b,0xd0371ca321ef42d6,0xf18a5fd8bfb7ade0,0x64a72a41787a1031,0x4c1b58c5314e18cc,0xd735d236f4e13fce,0x12b52335c4ec0407,0x800000000025e064,0x460400805804538c,0x548000b001e908d4,0x5481460780a5,0x14f1994e7294e729,0xbb8694e6594e729b,0xa728cf90842109e9,0x70bf05c84f16322a,0x684278d997290215,0x242a7c7ec6671aa2,0x71aa271cb27ede67,0x29ca26c020080200,0x8020080200040000,0x10c80000000002,0x10000008000085c1,0x29056a0ad438a85a,0x5065b0ad2fcad159]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x80,0x2008020980200002,0x1000100002000005,0x84200016008a7000,0x20584a404283350,0x6ba1bd41fec334c5,0x35c5640401004010,0x40100400080000c,0x4e00000001610800,0x40000422fc4a4,0x15a82b506ba1bd41,0xfec2b4c52b455004,0x2162020080010000,0x189c000802008020,0x802009601000000,0xb0840000020000,0x2117e2520ad415a8,0x71516ea0cb615a62,0x95a32a0010002000,0x1e0080000000,0x580020000318000,0xd880207c4668,0x903120625a446589,0x351ca2800949050,0x252002000004004,0xa4090240903c0b03,0xc090b80b00000184,0x21000200812,0xe19bc337881f1c56,0x2d3c32cad2cc62e4,0x82ca46cca16f4b96,0xd4bd22a69eb7a5ca,0x7a454c39e064cd62,0xd1140d1135c0b6f5,0x113fcd735c4b000f,0x4000000000000,0x2c000000b0040000,0x630000308ad115a,0x240c4e2896911962,0x2b5456893805e008,0x8210842118401780,0x2208421084231840,0x30842008bf3,0x19a6334ca8995134,0xb2689546698ad14f]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x1926499264,0x9625585e829b2849,0x6a649925885a82a9,0xae4a12a497664a02,0xd0cba74992739e6c,0x3b067eb0e2944210,0xab2109221d682108,0x424bc84109023092,0xb20a70aca7314b58,0x54b540c155a4b533,0x4e1334ad2cc4ed06,0x49928416e8423880,0x9dc8416264a10847,0xa77390589928451,0x54a1c5aa0b1e21c,0x82d5c5aa0ab2d537,0x304d5716a82adc5a,0xf0d919a42106496e,0x842388095c841565,0xba105aa11c07dce7,0x16a82c508a03a82a,0x587420b132788720,0xb7716a82aca9355c,0x5ad029716f43a466,0x8042162020080200,0x843ac0401240208a,0x7010042000400002,0x12108000,0x4000040f094809,0xd10aa10342d28894,0xa7334c52b4690042,0x1620200802008020,0x960104c01000010,0x8000040000800001,0x6108000580229c00,0x816129012a0cd4,0x1ae89f5065b0cd31,0x4d719a0100401087,0x5808631404010802,0x100000000090,0x8400000200002078,0x4a4046885506ba1b,0xd41fe5399a629ae2,0xc600100420080100,0x8000080200000404,0x2000002080020080,0x8008260080008101,0x290c5a0d74026833,0x507fd0cd36cad16d]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0xf7,0xa16b78c52fec5fdb,0xd6f06e5397e7ec3d,0x818a60dac879d66,0xf98a629c27a9af54,0xa46179c27f9c256a,0x466b8ac8080f0000,0x4bc1b88c08,0x100b008a36cc800,0x16003d211a80000,0xa9028c0f031ed294,0x539ea539ca539ca6,0xe85a53996539ca6e,0x9ca35c0200802008,0x20086214e020004,0x10c0200000,0x2100000080000,0xac2129059a0ad416,0x682f5065b0ad2fca,0xd16d310c4318c6c1,0x9462a546310c4c11,0x4451526d98d8528c,0xa328ca2a4ca32b18,0xd194aa14f5374b33,0x74b3374bd3b4cb37,0x4e5374e519007bc1,0xa83c0b03c0258b10,0x13c64825641404f1,0x92229c1e07bc0000,0x878080902409094,0x6780000008090240,0x90940000962c4040,0x4804f19220008090,0x24043f05c8b98661,0xc0f11083c0f03c0f,0x962ec16f1b2095,0x8f305bc5ee10f518,0xa0d010f068100434,0x268bb05a08b825a,0x3cc16844e2a290f0,0xcc04019e090,0xbd1280001205580,0x80900902ac400101,0x4810c172266198,0x70204eda43f50d17,0x7037f479c0bd4ad0,0xfd187a30c3130d0d,0x30d3f30d4d30cbd2,0xbd0fd6b45d9ce8ee,0x8bbd1e7a2ece70be,0x9ad177a39f479e8e,0x74ad2ba20e95b069,0x5a0fa60c80c1e078,0xccc30c40,0x406812044e2c03c0,0xf00c330d690187e5,0x34061d9150186619,0x7a5ca1e080000858,0x401860900c31600,0x10c34340404804,0x30c2d10004018609,0xc32e4b93b44639,0x72769726380ed28a]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x10040100,0x401004310a701000,0x2000031004000000,0x2c2100000080000,0xac21290c7a0ad42d,0x682f507fb0ad314a,0xd168010858808020,0x40000620080200,0x8020080200802580,0x4310a700000002c2,0x100000080000ac21,0x29056a18f42d6889,0xd065b0ad314ad1a4,0x318bf318c0008063,0x18c631b0602bc035,0x84ae00d6308c2008,0x420004000a40100d,0x2515aa2b5472a9c5,0x5067832c578c5f98,0xc6098c6c195e3595,0xc358c6c294549a8a,0x2a4d431b0a578d45,0x70d45194549a0a2a,0x4d0c7a8799bcae63,0xc5486e569ea6e9ca,0x6e9ae6e862769fe3,0xa200780020000000,0x40058000001,0x6000000014200000,0x131e22b44c7898f1,0x44e232c456a8ad13,0x15294a2e55851b78,0x9289852945ce30ac,0x495ec28a9c2b06da,0xb125130ac1725cc8,0xb9260b936f16c5b1,0x836d45495300b167,0x6a0676ad29ec4a76,0x99a7699a769ca3de,0x178022084210846,0x1005e00882108421,0x8c610000000c210,0x842000c5698ad31a,0x6634cc5e9959515a,0x633453c5e1104210,0x8423085011044179,0x563152662042108c,0x6a19822fc42508c2,0x360da1514a2b4f53,0x74d3374d3374bd3b,0x4ff374e5374d719a]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x8325,0x5ba108470a7739c,0x5ba0b7420a832507,0x1a0e3622e838ccf3,0xadc77a11c38ca733,0xcaf71c682ef8c2a4,0xd141dc71a10d33d8,0xe38d88b99e7499e7,0x78eb08a7114e2630,0x4c114e2630e11118,0x55e0d5114e661521,0xf8885396221304c1,0x3054108822317331,0x522320a92dc44108,0xa710844131a65190,0x2b08426303d110c2,0x61982230ab110443,0x3046408863071ec1,0x8a28140152609526,0x9526498264a0ed0,0x9b6609b6889826d9,0x821e952639526498,0xf3c9ba879ba60a26,0x6d98254992549926,0xda0e549b6549b654,0x9b658a56709525b9,0x6e549a283a56c195,0x26d9526d96e5b9b6,0x4c44210ab2109222,0xb52108424a48e10,0x9e21824920b2414e,0x62f8b582cb59158d,0x2f4b57dcad334e12,0xcc4ecc6318263194,0x651b6622906d9b26,0x218c5f98ca528c53,0xa906218ca3182a31,0x10a304c4304b1518,0x2651948313062994,0x8378dba7cf755cdb,0x2f4db46cd5334a92,0xb4a90ec8228ca328,0xca156c2aca96152a,0x6b28c44e857d0ab6,0x1566398a63b117a5,0x28689a254d0d12a6,0x85d97742ae855952,0x68d0a9a1526fd0ab,0x2a4b72dcd548e83a,0x26319c6319463155,0x231148310c63194a,0x548c8520c831b065,0x40c4530c45172a97,0x10532148314ee0e7,0x16371453e0c533d7,0x133d6b33c3531639,0x354ad1d157bca519,0xea52b0a3571c5230,0xe5214ef294a56318,0xe29d8729ca7794a2,0xe558a29182a548c1,0x9ea76158e17e97a9,0x1872906796b833d4,0x6099e74972c517f8,0x304b9357067a8c1c,0x19ee2d7067f0d9c1,0x9ee2d7067b8b5294]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x20084010002a40,0x6215200008020000,0x85600000318200,0x1004017e0218bf01,0x120084a120f542a,0xe85cd0b9a1ad36cc,0xda15a32a02008020,0x8030404310c12ec,0x1080000062182,0x100000042f0000,0x10c020240109424,0x2e688250aba0bd42,0x366299ac35c62c02,0x2004410842308461,0x1440008460080400,0xa0084210842108,0xcc698f731ee655cc,0xc6991b5206239450,0x14a528b956158928,0x98b294a2e7185153,0x892b98561585624a,0x260db51734517322,0xe485cab06de308c7,0xa8d82ced914ed2f5,0x3d46ced334ed604e,0xd39473042108c231,0x8221084211045398,0x4640842108865185,0xe108c5388c2363c2,0x21306788c110cc13,0xdcf755cc146cc14c,0xd0f3358568c58080,0x2000001000000521,0x8020080203c091,0x9022008001000900,0xc260000018a91008,0x1014041ea83dd15,0x8a2794237e40caf3,0x946544210842108c,0x230ac2a0882128db,0x31b8220854108c63,0x704c108c2a1a8230,0x8c2704fb31cd331d,0x1931dcb31d4b3750,0x32bc41186d4350d4,0x3455c0abd40e7a43,0x5045f461e8ab8157,0xa30c412bcc5d6b47,0x39cfa39f45dd3473,0xe8d9d157ad50e7d5,0xd1d1574344d5190]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x902400001200,0x3400180090240803,0x40f0246709009001,0xe003c03090004800,0x10000108d2070cbe,0x2abc7c788d9868df,0xa6f41ca321ab42d0,0xb17f685a1a127564,0x4bfe42108321083,0xa7496173fea9344,0xff39e1739cff384d,0x711d058120000000,0x11a1240030012048,0x1a048ce1700006a0,0x68c2e034000040,0x42e17e6595e59,0x95f7895f0b9870b9,0x866594e728ca8842,0x608421088c2ecc23,0x20a92ac44108a710,0x842114ca32044108,0x4c110c261982230b,0x1108cc11902218c1,0xc0884320502a4ad3,0x4cf12a4bd2a4cb2a,0x4f7354cda08e3fc6,0x31a45498c6320c82,0xa5735194e374ef32,0xcc2a4c6304c6320,0xcc6ab0a7198a304c,0x5398c62a4a910cc8,0x518a95152641525b,0x98a791906428a932,0x9c6428c133146d97,0x253a8c1716a6a152,0x1d9726a9a8a2a4d4,0x5152e2dd46095270,0x96300842c4040100,0x401089780802fc04,0x310bf3f404010800,0x1000000062200000,0x10a4000006002,0x401094241a689450,0x69a0bd42366299a5,0x395a3840210b1010,0x401004010060808,0x621825d808000084,0x1888000800,0x2178000008601,0x120084a12173441,0x2855d0b9a11b314c,0xd61ae37002008021,0x12f0100628086217,0xe7e8084010000000,0x6217e00000000852,0x300120084a1,0x20d344a2855d05ea,0x11b314cd29cd7195]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x200b40,0x1a01810000100580,0x600061001000040,0x401004010130100,0x423401446dcf7d,0xffa1ffa6b747fa0,0xad16806816040163,0x3816000168000600,0x1e000a7000c2058,0x5840000423580,0xc46d88db9ef61ff0,0x46e07fa0d7154002,0xc00480000340000c,0xa700240,0xc200000009600,0x8cb119625544f88,0x8cb0236032c4728a,0x283da3ac00b68006,0x3001ed0100d0,0x100e00a70381a338,0x80000030800000c,0x2000403200e46dc6,0x5b95573e260a3665,0x997c2cc657484a34,0x6fa1853ba0e46b5a,0xd391ad6b4e46b4ed,0x3849d2368d9deaa9,0xde7f9fe7f9fe7fa2,0x26b89380000001a0,0x10048b90000000,0x1a0781a2e700d00,0x7812100009020,0xd08b92e7402e5c5,0xcf28f32caf7bcaf4,0x6cc346cc3894c38e,0x53d3946f400003c0,0x180000016078160,0xc00004b0024001,0x840b00420024211a,0xc06196c32ec37ae0,0x8dc0cb8196c2b455,0x12c00468,0xb5000c000240d00c,0x20001a0000610002,0x211b4052d4b2,0xbd552bdf12bd4b30,0xd4b30d4b2bce5172]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x1204812105b,0x89082d448120c548,0x906438b711105589,0x2408882ec484266,0x240902470c548906,0x438e111102b88824,0x842130c63204411,0x441304834048108,0xcc1190221b0640a0,0x640a047e84205d41,0x7a84152871ae816d,0x86a1134238578aa,0xe315c89a0ad41768,0x2ee868a0d12a5834,0x1a3ca38d1a38e141,0xbe549aae346873b8,0xd1a24637042c4858,0x90ab2ac85590b181,0xbe42adc7490b1210,0x59215642ac85d924,0x415d05b90842c484,0x90a68410901448c2,0x1572220d92338320,0x240902108824cc42,0x1098578aa6118a71,0xa622bd05b888832,0x448123076a9c62bd,0xc5b8bc82ac44115e,0x21099c328c5388c3,0x11044115e5789e22,0xbcc7688af108c578,0x8c538ac6c18af118,0x65788262bc46e93b,0x5194651868d0b161,0x9268b4254b0a960a,0x342be85789f42c4a,0xf134c743ca965294,0x2c686495268d0a9a,0x15283a56549d3439,0xca94152b4968739a,0x254d074416b1be0b,0x200b02d00581005,0x8d6725e0b02d0002,0xc0000004000,0x6100000080000846,0xb01914b11b73eac4,0x6e08dc225415a32a,0xb58df0581005816,0x802c0802c6702c00,0x2d0000060001e00,0xa7000c205800058,0x40000423580c32d8,0x8db9eb6197046e06,0x5a0d719504016040,0x16359c9782c0b401,0x60000002000,0x3080000040000423,0x580c8a588db9f561,0xff046e07fa0d7154]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0xe739c5fb8,0x6333dc67b8b533d0,0x97192e717e6399e6,0x799e829d6e716a82,0x97ee33d25719ee33,0xd0971926d98a6795,0x23099e74b8bb33ca,0x933cfd2fd8733d05,0x4147bc4210842108,0xa7308c2108446192,0x2c1aaa3310210844,0xe08ca30b4211a823,0x8c2308db72db331,0xdcb31dbf31d1b31d,0xcb3b5692bc4119a0,0x2001610,0x120648012900,0x40b0000248000684,0xa0000015802008a7,0xc31b360c2579e2cb,0xe585eb0bd43d6917,0xc1110648a4841448,0x1205c17146799c64,0x3909111064888832,0x45243c6240902420,0x5c115e6719c6438b,0x7111086888240882,0x421bf17056378d21,0x85c118464088212,0x8c6478b5110c6317,0xa2229c2912ea0c94,0x40e8472867b9c5ba,0xbb4192838d064a0,0xe338dbfe22257a2e,0xe455c78a11c4450e,0x438b7421bc2bccf3,0x1dc5b9de8fa10d33,0xd3d31cbd421a67a0,0xfc534794ce421269,0x20c9320c8320cec1,0x4e6429ce424c8419,0x2691a4e78cce318c,0xe519e6539ca719e7,0x49906919c6919bf5,0x19eaf2bc6448c931,0x945f9946538c8529,0x4e328c13214633f0,0x679b8a738b553896,0xd2348c6320ce318,0xc7519465152661a4,0x631cc8929a6448c9,0x348c6398edfa8dd2,0xe60af18af91e2641,0x906328c7328ca2a4,0xc57a8a7321454b90,0x7351064a8dd4e54e,0x728a937507315ea3,0x27a9ca7a62bd4549,0x8e68a8a929e11106,0x488883244840be24,0xb82419c24190e2d,0x4444162242044419,0x2240842120c23204,0x440b222090210846,0x3190220882209824,0x1bc240846e08c811,0xc63205032050208]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x9042ec4,0x4120855888a440ab,0x1104240902318223,0x21c210845398c611,0x42314e2308d8320,0x46159c5eb8bd740e,0xe3fcc12f50f6f502,0xd8d2088832442420,0x6710848338464204,0x2410421084850842,0x108c63088211b823,0x8c632046159d27b,0xa4f73c6e46cc12f4,0xcf5a502c8c808883,0x244810902408c608,0x8c87084411044110,0x482090a808821084,0x5398c611042314e2,0x308d832046159c5e,0xba4b752ee46cc12f,0x50fa5502b8dc0084,0x2c40021000000061,0x14e0210040100401,0x40481a12045380,0x1800000021024,0x10042417a89cd05,0xea1bf923619ad2c2,0xcc65485890855908,0x4940c129c84d68c1,0x21092d21923cc882,0x1826d97a5e9c65e9,0xc6dfa9a7f862de8a,0xa6b89d8804100800,0x108a70004212,0x42108a730842160,0xc23204210042100c,0xd799af317a66fcc8,0xd98bdc2d2214c564,0xd00009008,0x2c00000001a04804,0x1600006800900820,0x12048042e4b935,0x445c8905cf28b6cc,0xaf78cc346cc32f4c,0x35a4c3194ed3946e,0x4811042108c2308,0x8220882e0886808a,0x710842618c644842,0x314e2308d830ac61,0x3a4970c6e3c5c7f9,0x82b9a1edea0ad172]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x1a4,0x6919c6718ca329c6,0x429c64191238cce9,0x29a6919c6918a931,0xd19519eab29de534,0xc891a664190631cc,0xe527a6729c678c66,0x4210d319463994e3,0x214e32145ca9c62b,0xd454f9073214e31d,0xb83b4dc539c68a9c,0xe44ca6448416a222,0xc91210240902609,0xa33c48321c5a888,0x82c44411111e8902,0x4090210906708c87,0x16e220882410c911,0x4811048c99c6908,0x421ac46120c8716a,0x220846e08c8110c6,0x330445385224e348,0xd2318c631cc8320c,0x7425465186b51526,0x61a4631cd2318e63,0xa326448c9338c76f,0xd46e9730578d2318,0xc832146399465152,0x62bd46ea72a33cc5,0x7a8a937507315eae,0x2726298af31d4549,0x9e7498af4162a327,0x29e98af5152a2a4b,0x1844110421084812,0x422bcc235050110,0x457910d110457890,0x44344821922208af,0x2bd19318f8b08422,0xbcaf115e24184579,0xa8638c22d0b82408,0x462bc46a08c3318e,0x241a8e3445a41566,0x31cb9350c7344461,0x9727688c329e2108,0x4210ab9490819c84,0x2125242084920b24,0x4a527338c425b342,0x4f1414bd3ccbd0d5,0x6917cb312c010864,0x8080210ab0100420,0x809008240080210,0x6120000008,0x8400024010000,0x30842449e88dd0f1,0xc91b917a87ad282b,0x4668042156020200,0x219c020084000003,0x900000040004200,0x120080001842120,0xbd446e881e47fc8b,0xd43dbd41ae2b2631,0x8ca3190e318c6305,0x4a51948320c65182,0x65194831145ca8cc,0x538c451948330cf9,0x24cfba4cf46cdb5c,0xd2b6f5c6bb869181]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x220882108,0x42150c2308822088,0x26088af19c640882,0x4085c119c6309021,0x1b82308c630b4613,0x9b370f2e6fdc8d98,0xf3c99e01a0e51950,0x2c200,0x34020000f40b1028,0xdb3001a0001e9004,0x60001ad081a0005a,0x80399f6578ee57,0xa3257b9657a96579,0xca6e80233e6919c6,0x738ef339c7499c6d,0x28dd3794e33cef32,0x1c5ba9dc320ce318,0xc62a54a538c8538c,0x8320c83152672a86,0x729c67c966420bb3,0x19454994e3214e32,0x145ca9c6a29c6a38,0xd1538d4538d4539c,0x38a9ce3849ecc091,0x8ce01846418cf098,0x318a9500ca3044,0x63ecc6708c8318b9,0x5194e11906538464,0x8c6318461084630,0xea6118ca6bc42218,0xc2308c230e665152,0x2308c23186f318a7,0x212348c5498c7368,0xd231526448c9320a,0x942546e9a0a374cc,0x2a4fb318c61d4c83,0x3945ca8ca2a4cc31,0x8c83214549946515,0x26a28db4e54679a8,0xa2a4d457139314d4,0x2a5454b909351058,0xa8ca2a4d45152548,0xdaa2a4a284415045,0x78a822bc5a120af2,0xdc48a16e220a8631,0xc561098210902408,0x4399b06a0a0210a9,0x41504830a86a0b42,0xe090211a823505a3,0x152241a8e2dc5a41,0x5662a4b93505a350,0x5a22642106496e84,0x23881c5c841565ba,0x105aa11c1bdce716,0xa82c508a0da82a50,0x5ba0b13278871fa8,0x716a82aca92fdc5a,0xd047716f43a4668d,0x2420a692105320c8,0x320ce514e6e29ce5,0x39c849908324d234,0x8c6319ca329c6729,0xc641a4671a464654,0x67abcaf1912324c6,0x517e65194e3214a5,0x38ca304c8518cfc1,0x9e6e29ce2d54e23a]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x842c404,0x80200802004c0,0x80200840100401,0x240218c501000200,0x5842000160080,0x4000560094820505,0x6a0f1417a83fd8b9,0x98a068dc08041008,0x20104000842,0x1084538842160c23,0x204210042100c5e9,0x9e132666464c6599,0x8dc2d22394514453,0x884c1098229c4230,0x8cc1585411042518,0xcc14844114e2118c,0x6e0a022088636c4c,0x35046e0bc6608a92,0xa58d31d732a5192a,0x4ff3740b1ae003c0,0x100000000000165,0x100000000b0,0x8002000050800000,0x3e80022cc47d887,0xf123222f4465898d,0x50122c66319064cc,0xc631a463ae6a328c,0x130fea71906418c7,0x318d291958518262,0xbccc91906418c731,0xc7b318ea4f4c63a9,0xce2dcc831cb73194,0x6399460998a7190a,0x2e546398af31c773,0x224a31cc76972769,0x7267a9c6096aa718,0xe5b9590080200000,0x1000100042008020,0x240f0900b0080200,0x4042000002080,0xac0129181a0ad,0x41a682f507fb1733,0x14cd177000000581,0x604816c0000b0200,0x2c0902c2600000,0x7d000825000000,0xac0114f81638c2b5,0x87d8d678b0cb607a,0xc2f50f01c6184210,0x842108942acc2308,0x7d10b06aa8ce1084,0x2208ca3084235046,0x11b02d50c21d5b33,0x1c7b31d1931d4b31,0xdcb3b4052bce5186]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x12086489022,0x882208824104834,0x503210210846119,0x240842114e63184,0x4108c5388c2360c8,0x118567266e8edc78,0xb8cb3057343e7d41,0xae3666919c6438e3,0x339d1d99c6d1a523,0x3946e9aca719e839,0x90e204c891906718,0xc63152a529c6429c,0x641906418a933954,0x3394e33ce9321c5b,0x98ca2a4ca7190a71,0x90a2e54e350c8929,0xc6a29c6a29ce2dd4,0xe716e50021204811,0x8a9119c220882408,0x42130c6308441104,0xc110d21204440846,0x608c2360c28184e2,0x25c78b8bd71fe54a,0xe66a82682b462c44,0x11044110d0140c87,0x842118464090210,0x845398c611042314,0xe2308d832046159c,0x5eb8bd740ee3fcc1,0x2f50f6f506b8bb88,0x4240902118421084,0x2130c63204410842,0x4184222042330464,0x886c1902b190283,0x8ad7216e2f5c7f95,0x2569aa6ba0d71770,0x1088080802100421,0xd602188629d60200,0x401004010026000,0x200000584200016,0x80400056009482,0xb5043a0f1417a83f,0xd8b998a088d49a46,0x719ce224ce717a67,0x1b4a374d6538cf2b,0x4c8710e6419c6318,0xc54a94a7190a7190,0x6419062a4ce550ce,0x538cf2f4c870d263,0x28a9329c6429c642,0x8b9538d4351c68a9,0xc6a29c6a29ce2154,0xe715a4c40210b100,0x802008420c00010,0x4800084000840000,0x218000100000042,0x1600804000520,0x8483ed059a23d41,0x7a89ad8c6b80f195]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x20080900824,0x80210000004000,0x40000412000000,0x80108001484a021b,0x5436b281e4f7c957,0xb1ae835c53c00000,0x8000800000040100,0x4000400000001002,0x1024012040048481,0x172041e283c64f5c,0x95791e305fcd32b4,0x5504240842118464,0x88210848108c490,0x842408c632044108,0xde319022604640ac,0xe6d7878f311e2aec,0x35dc56a0d315e529,0x4ac2b0a161005114,0xa52958c2b0a16100,0x510403004210b000,0x60d3c1a7878f0f79,0x7269e16b51a6a34c,0x5294a52b0ac2b085,0x114a2e5585615842,0x8984e7054aa18561,0xa61725c9726aa8b,0x941726ae2de34db5,0x4f60798df54f4d34,0xf56b3b4d33b4d31a,0xec6139c1724c10b9,0xc1aa5ce0b9c17382,0xe498217382e705ce,0x13926105ca729cd3,0x9ca725c98a5cc8b,0x933cb941725f9725,0xc94e5c9725cd9b84,0xa7a78cc6faa7aaba,0x7aaba7ab59da6991,0xa8842220c9120421,0x906119022208311,0x4810842318c8110,0x441484c120de1204,0x2370c64088631902,0x81902839e171e2e7,0xdca9634cf0546a4d,0x2918c872126718c6,0x33946538c871f664,0x48c8338c63194a53,0x8c832246419062a4,0xce514e6729ce424c,0x841926328bf329c6,0x429c6438b75294e3,0x514e3214e3514e37,0x14e716aa738b523a]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x42108,0x8b10842e512f308c,0x210882160d551988,0x108c230842350461,0x1b06114f812332d9,0x8e8c98e8c98ef898,0xe8c9da8195e728c5,0x88822084810842a1,0x8461088220882408,0x8229d4679a464204,0x21090611902108dc,0x11902318cc129c27,0x1f6e2cdcdfb9f131,0xeb133d0341ca35c2,0x10848108c2320441,0x104410842618c221,0x421090610846608,0xc8110d8330443305,0x271eae34dc31b8ff,0x2a4ad354cd415a2f,0x86318c6328c2514e,0x310c6318c632946,0x128a701886000401,0x401004a51a6a34,0xd469a8bd52ab834d,0x4a898ad159318c63,0x1946514e6218c632,0x9454aa46f18bff18,0xd8328ca6188a2e55,0x43594835b18c14f8,0x36cd33d4ed34ced2,0xf53d3fced34ced35,0xcdd35c6b94a528b9,0x5608a26146de14a5,0x1738c4948c28a9c2,0xb0ac4144c2b0a2e6,0x4a260b92e74ac17f,0x8e6398a34fb3b4d3,0x3b4bd4f4cb3b5513,0xb4d33b5511c20108,0x6480802008021004,0x480412004010800,0x100000100001,0x480000020042000,0x521280871d0abc8f,0x193d7255ec6ba0d7,0x1900108020012009,0x200020008,0x200802024020900,0x2000020042000521,0x28086d6478c90b93,0xdf255ec6ba0ad168]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x190641a4,0xe318c633946538c8,0x321c6419c8424c83,0x38c83232a33d5c53,0x9c849908324c6311,0xa6519ca719e74990,0x6448c6517e6538c8,0x538c8529454990a7,0x188fc19e6e29c633,0xd4e716aa738b5253,0x108558080200802,0x10ab0100420080b0,0x862200400000018,0x8020000000020000,0x200420005212808,0x34d0e3c9e393eb23,0x4ec81a0ad1a40100,0x40108558080b0086,0x2200400000018802,0x20000020,0x42000521280834d,0xdaca0793eb255ec,0x6ba0d71680088011,0x42108a711846100,0x210845388040005,0x8008421116230842,0x32326464c8c99193,0x3e2655f08188e515,0x4113858884c10846,0x11b82e089c170453,0x88a7114e2e18bf11,0x4e62fc5c10842518,0xdc9084611846708c,0x2508bf55cbf2ccbf,0x2ccc16fcbf7c5c57,0x178598e8f0b1e30a,0x729f85f94e5fa5fc,0xa70a7e1b65497e97,0x96a53f0db6183c2f,0xce929cbf29cdb29d,0x5755d412cd196fd4,0x13fcd735d1135c65,0x7184e705ce0d52e7,0x5ccb042e705ce0b,0x935705ce0b996085,0xce0b94e539a61399,0x27284e5392e4b92f,0xcb99172c2e4b92e4,0xd52e4b94173ea2e7,0x14f5e398def4f645,0x4f5034f50b3b4e52,0x3a00042000021084,0x8021116010906,0x840308c5380c23,0x20180188d31a66b0,0xcc7b98d32e57f12c]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x7812010580,0x160000090085ce,0x100090085c80,0xb0240208b933cb,0x900905cba138c1b3,0xd197082e0c5c0f58,0x4e519f00080002c,0x108000000400002,0x1000001893100002,0xc000048148c091,0xeb296e4d9c94b91f,0x7662cb3394528040,0x1004010040101604,0x8481200400080010,0x90042000002000,0x6708000100600002,0x110c091f723ee4d9,0xc8cb91eb662d0728,0xc598ce318c5ca942,0x3204a400c4318c21,0xc624cc2018c202,0x8425204610147aaa,0x5b535ea32d47a972,0xc598b331f62bc631,0x8c4998ce5172a331,0x46318c6515265152,0x651946da72a35146,0xa152a4e4c551a925,0x1a85fa12a2a4ca4e,0x4fb71cdd32cdd3d4,0xdd6be6362ca92b4a,0x93ec76c426084220,0x88211b0614042172,0x8848882a5046150c,0x2b088280846a08d4,0x11a45cc8ce169055,0x98b93205a35047dc,0xe263bc2639966392,0x2639ea9eb1742cc7,0x80c6318b95015630,0x948118a731802118,0xc2118c0508420014,0x7aaa5b535ea7dd47,0xa9727a998f315a26,0x242ec84210855c88,0x8210842488821092,0x367c844ac8419f62,0xddc73c4f13cdf53c,0xe455ad032d4b3131]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x80210844,0xc880010b8600b020,0x840118950084011,0xb80100c59991930e,0xa652cce0e0cd1181,0x104812104b884241,0x9c23204810902108,0x463190240842608c,0x240846e08c2318c2,0x8194e3edd1eba4f7,0x4d654ca66799a816,0x4618424090240902,0x3152232044408481,0x842618c64088210,0x9823090211982320,0x44360c814106f990,0xa315c7ab8f17496e,0x3fca986cd533502b,0x8d98842408021084,0xc3004212042160c2,0x32002f0842100422,0x544210046e004a31,0xf662ccc8c99af319,0x663df06688531631,0x982a08426088261,0x8a910acc10842254,0x4241b06108421198,0x2308c60972614186,0x2e4bf30a1c324c5c,0x9527d9a678952659,0x527b95256a5666b0,0x511cc002000401a0,0x24024000240df15,0x58000481e000,0x4a00012819202021,0x8100480400050,0x998e0b143ecb33,0xc685ed1ada07f42b,0x4d53347085210902,0x10956148c8112421,0x842130c63204410,0x842308c811042330,0xc640886c19028218,0x771eae5add13ba29,0x2a713354ad415a32,0xa2078401084c0000,0x10842c18464005e,0x1084010802100403,0x1ea663ccc798bd31,0x966c6f05688ad131]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x210844e88421128,0x5898461084210882,0x3285620846118441,0x8d411846c0884c1,0xb782ccf531d1931c,0x7b31d5531cd33b50,0x32bce51951084240,0x842150c232044110,0x4220844119c61108,0x210848308c811042,0x3704640886319022,0x29ca738fb7166e1e,0x5caa98e7b99e81a0,0xe51a410842109061,0x18a7304421084229,0xcc2320c132442108,0x44d994611042314e,0x2308c5fe0c846056,0x304bd305af34cf13,0x4cb3053343ccd61,0x5a36621084211362,0x1184690a42110425,0x1b66331021084631,0xb82108c2350a9350,0x461284e09f6639a6,0x63a3263b9663a966,0xea06579ca3208421,0x1c29dce72108a20a,0x9438974718e525ce,0x41825fb9055bb874,0xb8ef0b6674bee83c,0x16b8c2a5a9662802,0x104240042008041,0x1802308481085831,0x8421084226442108,0xc031f662ccc8c99e,0x1319663df06688e5,0x145170858885c208,0x541084611b881084,0x2518dc14b8828842,0x118c6e0a42118466,0xa46708dc178cc17,0x8bf3d4bf2ccbf2cc,0xa99ccbf32cad3378,0x598de88421085c30,0x8cc2a44210899109,0x6c184210846608c,0x231825c985231725,0xf9850e1926115333,0x9a678952659527b9,0x52d7a5666b0ad19f]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x42109e92385890,0x8424a48e1fa42788,0x54d2482c8bfb153e,0x3660936557634bd3,0x651b3d58b2b4d713,0x15294a2e55851b78,0x5610a22945ce30ac,0x28a9c215ec2b06da,0xb0ac2144c1725cd1,0x45ca0b92631cc14f,0x8260db36e013d4ed,0x42ced1953d8e4ed6,0x4ed334ed3947a84,0x21084229c46108c8,0x88210044100400,0x2113a21004410,0x800028c6284c5999,0x1932666554c7be10,0x311ca2b202100020,0xc401004010,0x40100401005f808,0x6217e97808000000,0xa4400000300120,0x84a520f7416722c,0xe45ec95539503e16,0x634842c48421085f,0x90bf4bc84210922a,0x7882962421b642fc,0x923a4a7414e6d9b6,0x69c12a0966b997aa,0xaaa72a06889ae2d,0xa52945cab0a36f0,0xac2144528b9c6158,0x528bff615836d585,0x610a260b92e68a2e,0x505c9318c1b66dc4,0x27a9da599da5ea7a,0xaa9da7b9da729ba7,0x28e108421084c110,0x4c3085660842113e,0x2120d830842108cc,0x11846304b930a062,0xe4bf141861153339,0x1a78952659522195,0x25ea560eb0ad19f0,0x280227c44c889d11,0x16212c44da81b078]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x8401,0x40004001004000,0x202100802020,0x209802000001040,0x50009483d50da,0xa0d740d287b68569,0xb66b8b90bc212042,0x12ac2f089e108421,0x986319022084211,0x8464088211986320,0x4436050430ee3d5c,0xb5b8bd745254ae66,0xa95a82b4604c6718,0xc63152a528c8520c,0x471766318a9328ce,0x321c6328a9329c65,0x20d071bea2e4d471,0xa8e2ed4e32918b38,0xab33db533cbd33d1,0xb375734f58b715ae,0x21c7804412042108,0x42a18c6109022088,0x2418a91104210906,0x1190e108d411846c,0xb48309cdab8ad74,0x92e46cc7824ed62d,0x6b8bb98c6318c54,0xa94ab1948320c631,0x946538ca41906328,0xa9528ca7188a2e4d,0x471a8e37f16819ed,0xa99e5e99e8d9bb28,0xa7a7ab98f715a334,0x2100421300210902,0x10b0611900110421,0x802113e20004200,0x80228c4031f66284,0xc8c98bd319666370,0xf88e515911082e0,0x882e0882608a7110,0xc5f8a42910421094,0x63704410842318dc,0x17042308cc119c23,0x8c22fcf52fcf72f,0xd572a4bd2fd1b2b4,0xcde1663662e10b11,0x705c21622e0a8260,0x8a7178c5f8a42108,0x4a31b82971051084,0x2318dc14b86c8846,0x11982819c23705e3,0x305e2fcd32fd572a,0x4bd2fd1b2b4cd1d1]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x5e10,0x902108424285e113,0xc210842118c64088,0x2108461190220846,0x618c8110d8142ce3,0xd5c59b8bd72aa54b,0x26295a82b45f044,0x2084810846108841,0x84210b863088410,0x842308c811042330,0x46408883acd81590,0x80990a315c7ab8d3,0x717ae8a4c134cd50,0x8d06b8cf88481090,0x8120462a44643842,0x10842618c6408821,0x848308c87084660,0x8c8110d832056320,0x5071eae42dc5eb8f,0xf2a573354cd415a3,0x3421090810846108,0x88109021084c318c,0x8110421304612044,0x40846608c8110d81,0x4105d99028397173,0x6ae2f5c8d952b99a,0xa10a0d7195110481,0x21070888a3544432,0x10210842170c6320,0x4810842308c81084,0x6608c2360564184e,0x3d5cdaba37723660,0xca26ac2a835c6184,0x21104410842a18c6,0x1104210906119c22,0x882b088241a02f0,0x888108d411902360,0x5a41902736ae225c,0x7ab91b31cf53b58b,0x415a32a220902408,0x862a444321c21204,0x2109863184210982,0x3090640902119823,0x8d8141061397173,0x6ae2f5c8d953049a,0xa66a0d7181109024,0x902408c54884440,0x84810842618c6408,0x883ac42130461204,0x233046408883acd8,0x14106f990a315080,0xb8f571e2e2f5c7f9,0x52b99aa66a05b1cc]) = true := by decide +kernel
theorem c208 : R 208 6 (p64 [0x12948d,0x9942c97fa4eb4a50,0xe7a4e4425e932509,0x3106794be525f752,0x5f57dcbd495f78e4,0xcd2d4b3131000100,0x90090000902e,0xc40002c000240200,0x518940002100101,0x10408024020002,0x8004c0104cc50fb2,0x3cf1a17b432e856d,0x3b354291b811082,0x1204211846408841,0x84210b863088410,0x842308c811042330,0x46408883acd83205,0x64202640ace3d5c6,0x9ba4f7452609a66a,0x84e82b46b8421210,0x2108c23204440848,0x10842618c6408821,0x982309022104233,0x4640886c1902820,0xbb3205072e2e71dc,0x99b8cb2a57335425,0x41ae352220902420,0xe111044209063044,0x432102208421085c,0x318c812042108c23,0x204211982308d811,0x86138f5738ee8dd,0xc8d983289ab0aa0a,0xd1a9110481204411,0x82418a9110c8708,0x8212042109863184,0x2109823090640902,0x11982308d8110861,0x397172aee8edc8d9,0x53049aa66a0d71a4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))))) (appendSafe (appendSafe (appendSafe (cs c104) (appendSafe (cs c112) (cs c120))) (appendSafe (appendSafe (cs c128) (cs c136)) (appendSafe (cs c144) (cs c152)))) (appendSafe (appendSafe (cs c160) (appendSafe (cs c168) (cs c176))) (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (cs c208))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk book p10u3d2 p10u3d3 214 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem c0 : R 0 8 (p64 [0x40e0cc1882f3ca7,0xc4f382d43a874f2a,0x1b3ca86c12a1903e,0x795039ed3da8a4f6,0x9e53ca79cf28173c,0xe8a4e9a913ba7740,0x4ac35328154c9d33,0xba77473886dc86dc,0x870486c486c486de,0x794804486f48438,0x2421204056e36283,0xc84212408d082120,0x46125041ad376c39,0x66f4d99bd3668256,0x59bd4de6f4e89b33,0x667bcd98fff8dbf8,0xdbfbd60536f5bc09,0xd0d82535a08ce49c,0x1f1b7b1b1f1b73c6,0x7bce680fb1c9b7ac,0x7c4ef9ad39b6f1c9,0x36724f19c9b58d6,0xd80a9ad3c674d48a,0x4b41292d048054de,0x92dbaa4b4127acf5,0x92c20dba0dba1084,0x1ade1c504207dc84,0x1c141b735a6c786d,0xcf19e539a03d0835,0xbc38a735c6ed079a,0xd41e34390714d6b8,0xd6a073d204dc78ce,0x9a0149a95d26a574,0x9ad7d51a5f3d67ad,0x26a57247d435003b,0xa86a07b7477e06dc,0xf6a3da4350d1c9d1,0xc9037a3be7240c9b,0x53c7ad68e09f9a6b,0x5ad1dfd1b1a6914d,0xeda29a1d73b679c,0xe9a91412824ff803,0x3fe744ff9d33fe74,0xd179b323836e6dcd,0x89b13626dcef9f10,0x2e6ecdd9b13766c4,0xdb9df02a6ecf4813,0x3826dd149bd3de6f,0x4f29b13de8a512b3,0x94aeb2d34b5f44a7,0x44d99b34d26cc738,0xf09cb3c272d189cb,0x3b66c4e58113b672,0xd149db396784e5a3,0x13e676cd89e301e7,0x6cf19db3c676cf09,0xdb382784e09db452,0x784ed9e13b66c518,0x9b13b68c4eda3145,0x276d01a033667ecf,0x59eb45e9bd5bab34,0x5e6cd179b345e6cc,0xb00f480d3d2984de,0xa6f3d26f50b80b01,0x27d4de9f544a6f40,0x39e95566f520a374,0x6e9b402a4d49a7d5,0x209bd3a67a5309e9,0x4c27fc019e944e91,0x58a9e944e9b4f49f,0x53d29a4faa253d28,0x8d19a2f3ea89cff8,0x13ea89d22a692aa]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x51c55394a5,0x28dfab0a0b678c2c,0xe2ca35f835aa0aea,0x729c6fce3e0e2e0f,0x19f30aaa39ae3778,0x3c6754f7a8e69e30,0x92a51bfc60f19cbc,0x59473706b547370a,0xc1e3560f1a8e4e0f,0x1a8e4e0df9bfb1b5,0x436ab60d69bfb1e3,0x9b8b60f1e0d6e0f,0x19b33f6a04f5a813,0xd6a0420ad73a2a04,0xf59b8a0dba0dba10,0x841ade1c50a6145c,0x841c141b735a6c78,0x6dcf19e539a125c7,0xa4dda106b78714e6,0xb8f4a0dd9ad41e34,0x390714d69c54a684,0x2678f86e500a4d37,0x2934dca4d386a8d2,0xf9eb3d69352b92e1,0xb736e6c4d89b136e,0x77cf884f3766ecd8,0x9bb3626dcef84d37,0x66ed2a9c136e8a4d,0xe9ef37a794d8a2b4,0x7a99514a0344a805,0x2bba14d20fd129d1,0x3666cd349b31ef3c,0x272cf09cb46272ce,0xd9b139612ced9cb4,0x5276ce59e13968c4,0xf99db36278c249db,0x3c67cce59db3c276,0xce09e138276d149e,0x13b6784ed9b14626,0xc4eda314627b4f09,0xdb45679ceda2b3b6,0x80cd99fb3726e517,0x9c356eacd179b945,0xe6cd179b32ec4361,0x1d0da0743a11421a,0x1d4aa81d32a1d552,0x81d96a1951ab8570,0xaaf082abd56ae164,0xaabd76ae138692d4,0x6aaf4368752aa975,0xd686d30a1d55286d,0x30adb07e8650da49,0x4b286d3ea1d4fa92,0x4e1a8956e86534a8,0x962aa2534a1d62a5,0x964362436e436e6c,0x41e90dbc8ef90dba,0xdd90db90db9b721,0xb121092203741084,0x2125e42084811849,0x110436e6b4e59bb0,0x766ed8d9bb412035,0x379bb3a274ce99b3,0x372408436e436e43,0x62436f03ca4362c3,0xde43624210d89b12,0x124406a821086dc8,0x4902942084801d23,0x1279244410d8b0e5,0x9bd0726f4e9a0959,0x66f5379bd3a274ce,0x99ef372408436e43,0x6e43824362436243,0x6e6b4f3900891039,0x1b90f2901a90f29,0xf8d8f89e535a79c,0x80ac842125e04e80,0x4242408c24ac8b1f,0x135a72cf39d33ce7,0x4d04acb0169bcf3b,0x2b3ce74cd99b324d]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x86dc8,0x6dc86c486dfc81c8,0x6c4e386721b72108,0x6c4d89092220de90,0x8436e424a4835a42,0x7886c4e390d8c8d8,0x9104397e37aa4cde,0xb113fa974dea9337,0xa885039d33666e48,0x40fc9f93f277d03a,0x740677d019bb4a6,0x77d0ea5342e94cf7,0x9e944a81d4ea1b40,0x67e4f79ed4327e4f,0x7a1d3fa975499c34,0xf6884d99d34fa6e5,0x139fb1ce35e71cd7,0x9c735e71cf09c73c,0x285ce39e137671cd,0x89af38e91cd79cd3,0xc672cf19c7432784,0xdd9c74326bcd79e1,0x35e834d79c137a78,0x5069af3c26bcf09b,0xb35e6c4eda2935e7,0x84dd9af40f075d29,0xfd4bab54e1ad5442,0x8bce9a333668cc32,0x9709e1396784e5a3,0x139676ce59db4327,0x2ced9bb3968acf09,0xcb4627ccf99cb3e6,0x72cf99bb39691ced,0x9e13b6784eda293c,0x276cdd9e13828c50,0x69e1462785189bb3,0xc26c4eda073cac85,0xac9fd4ba8bce1ab7,0x4428bcd9a2f3728b,0xcd996019c6719c71,0xc3199ca396672a47,0x54ef988e36ea41d5,0x3766238db99ce338,0xc6328c72d5231148,0x310c63194a548c85,0x20c831b06540c453,0xc451952e20b3114,0x8311c6df1637146b,0x7072cea8613aa9dc,0xeaa713aa11ce59d1,0x3b66ccaf4c714ce3,0x1af338c71cce558e,0x59e5311c6c546b4e,0xa9e7310e284b31e1,0x31cb31e131cb3231,0x31cbc1cb3b6ab1db,0x3ca621cb48ea35a7,0x6cf398872c2e98c6,0x329416d5231c5520,0xc14cc6c19503114c,0x31146fd5261f1359,0x48358e59f1c5b072,0xf06b7072ced9b33b,0x66cd2ba713b61151,0x89d13b66cce10f19,0xcb3c272d189cb3b6,0x794e5a2b3b679ce5,0x85f3c272d189f33b,0x678c2c9f343a72d2,0x39db43278c289db3,0xc276cf09db452784,0xf69db452784f69db,0x4628c4f29d753a78,0x4f29db3ce8c4f2a2,0x909e76cf29db4527,0x6cf39db4526ccfd9,0xdd4e28bc21ab740a,0x8bcd999190db90db,0x90e090d890d890db,0xc0f29025b8d89bb2,0x1bd210e090848102,0xeb8d890d89084248,0x2ba1042408c24a08,0x3be8670dea9537a6,0xcd4aa7137acb4de9,0xd13666ccf79b3213]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x80c4087f0fa7,0x9d1aa2b4568ad64a,0x65432864f3a1748e,0x91d23a3555279d01,0xa293ae834eba2b5b,0x279d159e745279d3,0xcb0f3b29753c9c35,0xba884d99d3532774,0x7bce09c13826c4e0,0x9b13f281cde9bb42,0x66c509a1343a84cf,0x79e944a704e09f94,0xca86cf79ed3f2874,0xf3a9d5927bd0e9b9,0x3ee1bce1a273a29f,0x4fe9b33a689d008f,0x7f0dbf0dbf386b43,0xd9ade1c535e714ef,0xf0fc9b5383c36e6b,0x4d8f0db9e30f2734,0xef9c54066ecd69b5,0x35bc38a734e2a03e,0x20335bc3c66d4e68,0x7336a714fa9ad38a,0x6b4f19ad3fa7ed51,0x9fd546975499c354,0x6884f5a094967aca,0xd68ca303bd194362,0xc36e75d1e9af61af,0x4a6ca3286d686c4d,0xa87539a72ce6b10e,0xd286be86bd06d0e0,0xd0d8d0d89af3af43,0x5f435e77ceda07a1,0xc138276d14d0fe9f,0xb3fa9751986b4668,0x85199fd45e74cff9,0xb3282a328ca328c3,0xae6bd86bcddb0d8d,0x1886686d686d4399,0xcd3966bcddb10ed2,0x943af43826be875e,0x9435e75e86bcddd0,0xd89af41a76e8704e,0x9af37743da6cd00,0x9d93ee8cce1a333a,0x28ccfea2f3a67fc3,0x89389e1396784e5a,0x3139676ce5a293b6,0x72ced9bb3968acf0,0x9cb4627cced9e33e,0x672cf99bb39691ce,0xd9e13b68a4f09db3,0xc276cdd9e138276d,0x18a313ae785189bb,0x3c26c4ed9e53b681,0xceda0340e6e4fd9b,0x93728bce1ab74b68,0xbcfea2f3668bcd99,0x761cd35e735299af,0x472734d79cd3d26b,0xd3ca334f278cd79e,0x33ea9b4379af3ae7,0x8d069af0da7353f9,0xaf54a735339cd46e,0x99d49a753b69d526,0x9af4e678d529af36,0x6735299cd4a67351,0x9a330d6734f4a334,0x4e78d5b9cd46678d,0x19ad5386734f4a33,0x44e7351b9cd3d278,0xd199cd3c6934e69e,0x93c6834e69d73c6b,0x5521a193c68ccfaa,0x2739a7fd19865486,0x8bce69ff3c68cce6,0xa2f3c68ccfaa273c,0x68cd199b34db21b1,0x21b721b73621a486,0xde477c86dd06ec86,0xdc86dcdb90d89084,0x91106ec842109292,0x384278871c924164,0x410e5f8dd9fd376d,0x64dd9fd52670cdda,0x2136674cd99b9204]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x21,0x7d8efc0ded8efc1,0x15d8efb927d907c1,0x1d852c0f3d851c1,0x1a9ed822bb21d722,0xbb23585a1c132eb3,0x9108420c8420c41c,0x546b0456885159d1,0x4b6bd4e8a2145688,0x4e8b2b3ce6cc8d50,0x18a113e275159e54,0x568d50ca1d3da85c,0x4ba4743a91d1a9ed,0x3da7b4f6a2b3da7b,0x4f69d73ce8ac469e,0xd44288502af540a8,0x156ea2140a8154c9,0xdd1ce39283f877ce,0x4f0d689b393c1328,0x5c4b9c5d1c5e1c93,0xf2724ef9c912a724,0xef9c549fc41e724e,0x49c946a7b4e49c93,0x8bc392244e49c939,0x2714e49c93926d4d,0x69c5116724e89d15,0x4696d51af73a2885,0x51a213a2dd5259eb,0x2acd4350127a81ed,0xd207820f3dac4f50,0x35f0d43472448e8f,0x69c911e72607359a,0x3f281f5aa6b47b75,0x4a68f6e8fcd0ebd0,0xdd9af3dba3a27452,0xfaf13fe74524a214,0x92745249d13fe6cc,0x8c8fca0f3f277cf6,0xa3511a81cefa4f41,0xe7e4ef9ed11686ce,0xfa5549e83cf69f94,0xe7e5279f93da7e4,0xeb9e75b2744dcba1,0x4f6c758eb1d5b674,0x5129b31ce13046b4,0x46b5879c46b44461,0xb1110d69b731c711,0xad320e39bb110d69,0xb711ad35a2608421,0x104435a214c2320e,0x39bb110421084417,0xca3205e1084c110,0xc233044110443304,0x64088638b8f60e58,0xac71cec9c74ee71c,0xec9af38671d109db,0x3a65ce235a235a26,0x8d6898c3ce2230d,0x898d7898661af112,0x221ad36e21098c10,0x844111820cc2320d,0x79bd1104235a2108,0x820f6651902b0842,0x6303b8886130cc11,0x186c444110cc1190,0x2218e3e3d8396281,0xaf10e6bcd99d94ba,0x6bd1c9af44276ce9,0x97510db90db90e09,0xd890d890db9c545,0x643627151a9bb220,0x3208521e7208321e,0x7223538a8ac891ce,0x2a35456b2488d484,0x21247151c416421c,0x721c7249279ad41a,0xd3966b515a79456c,0x84eca5d4f270d15a,0x2136674cf39b32a7]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x20e7a0e7a0e,0x7a0e7b0e0a0dd9d5,0x40e839e840cd41bd,0x471032dc7bd0e376,0x83d08e0c5739c836,0xfc4391aa1c838e71,0x5c6ed8e624f3dead,0x4f7ab516ab14f7a2,0x138670d46a6f37a2,0xac8c4873c873c842,0x108419284c63cb48,0x18a439e439e72461,0x9c94a6734f790d89,0x843626de472506d,0x4849253220923927,0x34da8bd39a7cce1a,0xb946e70d1bac54fe,0x8853f9c30829bc54,0x9eb23a41cf41cf42,0x108e2060b90e41b7,0x41cf41cfe1d741b1,0x720741bb42386d5c,0xe71bb417c4391aa1,0xc838e715cc176e61,0xef5727bc5fa4d3ee,0x7bd109c3386a3537,0x9bd3723ff4651943,0x9ec377461d735ec3,0x5eca1b5a1cf61b1a,0x1b517a7350a9af60,0xbba1b7a1cfa50d79,0xd7a1afa1af40f439,0xe6bd06a3135e6f4d,0xe9afa289386d0459,0xc1b466885199c346,0x670d5ba6f3fe1c49,0x5d07bcd41eba507a,0xf3762e45ba3542e,0x93c5aa4f59e83d30,0xa0f55683d7f9bb55,0x68dd62a3560a9b56,0xfa4f5be934fb9bb4,0x1e8d582a0f49e83d,0x27aff41eaad36a6d,0x5062cd26a2741eaa,0xd41b0b54670cddaa,0xd5069a51aaed2aa3,0xd22c4f4a6137a8e4,0xf49bd42e2bc569f5,0x37a7d5129bd1567a,0x5559bd4828dd1ba6,0xd152934f79f54826,0xf4dc9e94c27a5309,0xff14e7a513a4562a,0x7a513a6d3d27d53d,0x9e93ea894f4a2346,0x691cfaa273fe1c4f,0xaa2748a9a4aaa47e,0x6477e07b6477fc93,0xe477dc83d27b1392,0xf91f93f32377285,0x852fa4eb4a50e7a4,0xe4425e932509310e,0x41fe49e96d279d14,0x9ebece8a21442884,0xe89d13766e47e247,0xe6477e07b6477fc8,0x1e477dc93e477e52,0x91df3bf0b0a3f49d,0x694905c04dfa4e44,0x49cbd23bec9424c,0x438eff9019d14067,0x452daf140674510a,0x2140e744de9b91fe]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x86dc86dc84210d,0xb909220f541086c4,0xd890d890dbc8f690,0xd8a0f790d890d890,0xd890923928410902,0x2136124441df2338,0x6f5009bd3728dcfb,0x9bd3866f4e89b350,0xe7bce9909d194651,0x875e86dd873cebaa,0x735ec35ec1e7436b,0x436a3c686dcda8ef,0x39a854d7b294a1b7,0xa1cf35e75e86be86,0xbd06a3135e7be87b,0x4d7a0b4628ae87b4,0xeb9afa0e757236cf,0xba333a28cc35a333,0x86adc019ff36651d,0xa86a1a868d8c0d8e,0xa07b690d410ee8e4,0xe8d8c0d8e8e48ed3,0x6a72f5ad1ed3dba3,0xdba3834d1edd1dfd,0x1b1d6a87b7543afa,0x36343ae76c72a011,0xb27dcff9c33fe744,0xff9b33fe19517801,0x241720b72e7720f4,0x9abfdc7bcfaae772,0x4d71f538a9fdc3ac,0xeaa8371f13aa7bd4,0x1a6971bd3ea805c8,0x3dc7bdce38a3a4ea,0x9d53aa7bdc6f4eaa,0x4d71bd720f720f39,0xa39dc7d4f1a1971f,0x53aa7d522ab571e9,0x41e984e2b8eaa477,0x1d53dee37a754fab,0x8f49e3396754fa9c,0xd1ca75519b8f49d5,0x3ea735229d53ea71,0x50b9d53ea7d4719d,0x53ea7bd12a0cb905,0xb9a1b907b870b9c7,0x15c37ceab8ea9ef7,0xdd3aa7d5c7a5c83,0xd05aff724d416bb5,0xc9fdc934e2a7f4ce,0x87ceaa833aa7c4ea,0x9ef3e2bb5c8dd059,0xf7720f720f4ce36d,0xc9350ab0b724d3aa,0x7d5418bf71e941ea,0xace2b8eaaa371d53,0xdee37a75526b91ba,0x7539675526a671b2,0x9d519b91b9d549a8,0x5541a15506715369,0xd53ea935139d53ea,0x7bd20a1210e79cf1,0xae439e436e439f24,0x16439e841e439e43,0x9e73c842106aca48,0x40cd210849490821,0x2482c8824a4e6718,0x83d5aa0f67a83d74,0xa0b44270ce18474d,0xe2c4dc8fc10e790e,0x790e790e7c8fcd8e,0xfb8f7a0dd90e0906,0xa90e090d890d89c1,0x91f9b21d41bd40cb,0x2108419323aa8410,0x923be4412507318c,0x37a70cdeab51727d,0xcfca213f270c22a6,0xf15e6cc8d4e08d33,0x826c4fc9e51a233c,0xe0a1338284c63a53,0x48a7a4609c13827e,0x5329c137a704fc9e,0xd41a75d06a89386d,0x3c5bb0d4fa8153e9,0xc3086b0c569dd1ce]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x21083d,0x84208df10e43907,0xa0e7a10841f5e71c,0x73d05a11c377c739,0xc83d073f9c739c83,0xd07050a9ad720f35,0xa7c527acd46a7dd1,0xaaf14ba974f3acb4,0x9a6e5079f71ff3aa,0x754f09cb3b64648b,0xa153aa854eaa1541,0xe754d89e13aa90ce,0xaa153aa854eaa154,0x1e754e79db3c276d,0x239d53f276cf09db,0x37a784dea4339690,0xcf0a4337a90c8aa1,0x53e281cdca3b616b,0xa517afb3b2d2d85a,0x715066e5419b92c0,0x111073c4441cf121,0x44c481704833848,0x321c6ec4441b7121,0x2220e7890210848,0x308c811104044412,0x42108c632044110,0x441304837848108d,0xc11902218c640a06,0x40a0e222e5cee686,0xe3a26bd499d501a4,0xf6839e839e839e83,0x9ec382837671d03a,0xfcb8dda0f42108e,0x2087b90e37683768,0x4707eb9ce41b7e21,0xc8d50e41c738ae37,0x6c731279ef3867bd,0x738e13ee7bce8a39,0x526a35379bd37246,0x240902420de8908,0x37624090635e2419,0xe37a2220d889024,0x888382242087890,0x24091c31af120c87,0x1e711103fc441204,0x2109863190220882,0x2098241a02408466,0x8c8110d83205032,0x50710d70eb71f77,0x1d135e9e4ed80b2b,0x5421042d04250835,0xe871074105421342,0x1942386d47db8e5b,0x90ca07aa0e0a0e0d,0xeba0eb9af51283a,0xfca38ebd1c79d079,0x4d79db71d7a1ed71,0xd7a229206d046f9f,0x746681519a7945e0,0x2490886dc86dc86c,0x4d890d890dbc0f29,0xd8b8f790db90840,0x486c486c48704922,0xff41bd21086dc84,0x90f94208480f3230,0x86c64441df23386f,0x4dc9bd402374fb9b,0xd3866f4e886d5267,0xbc0391f890240842,0x2087e8842130da8f,0xb308c6b443e446d5,0x6f44441cf12048c,0x1f3538c6d5c6f45e,0x41b111046d442133,0x86518d688e488822,0x8da9b51e2236a63,0xe6236a2118da88c6,0xb456360c6d44724d,0xa8ed31b511e31d28,0x5338f74ce87d339,0xd14cea4d40805317]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x1ad39,0xe6b4e7b09cb0d6b0,0xd69374324d4e39e1,0x38e6b4da9cf35a73,0xd873cd69bb3e64cc,0xf1a0b38e79cdeb0d,0x69b525e6d4f99b53,0x9a6b58c38e91d871,0xd871cf99c73cec3c,0xe7cd86e4fdaa5372,0x87d62aa55eea952e,0x9eb41292cf596008,0x8220844c442108da,0x8b8241b5376611a8,0x2808822088236a22,0x8da9b525e2e10db,0x8906d49698e6e2c2,0x1091c308d4168421,0x704831b511a82392,0x639a6fcd439a75c4,0x724ce37e714d471b,0xd11c9e1df37e7cc4,0x724eca014ce36d33,0xa5f4ce7f5339d95a,0xe824c5508420dda1,0x1c412b721c6ed06d,0xd073d073d08e1b57,0x3906c4e7a11441e9,0x35e8e21c80d0e376,0x83626bce2b8dea0f,0x2b8def0f79f54029,0x34fb9f517e7d4e89,0xb33fa914e99bd372,0x44ae739c71ce29cb,0x25249ceab8ea9bb7,0x1b7738e39c539678,0xcea9df720b71bb41,0x671dc7cdc755c754,0xdeb8e09cb38e72d0,0xbb8d89cb37671cd8,0x9f338a7ccf39f324,0xa6e500a83372a0ce,0x1aa14b6764fea834,0xae9352b94910e790,0xe790e090e7c8f890,0xe7a10790e790e79c,0xf210842472220842,0x108e924439e841e4,0x21246dc8844a4841,0xd5f20f3ee83cfba0,0xb3ee82d78a5d4ba7,0xc5659b93723fc439,0xe439e4382439f23f,0x2439e837a439e438,0x2424643824362436,0x270647e4886d06f4,0x8864842124441084,0x91df22112b20dda0,0x8cd8dea5d37a844f,0xb9f73f2bd4fca5d4,0xe2b2cec9b3235242,0x47ce09b13f281cde,0x9e73826c509a1343,0xa84c8da13382704f,0xca653826f4eb9f94,0x3a6f5129d722e875,0x5dabb3eec353eaf5,0x4fa975389dd3b277,0x47388423a4210884,0xc86dc873d09aa791,0x104210873cdbc888,0x2108436e439f2426,0x441b59253820f49b,0x5920b81df420f36a,0x80d21c0fbacd4fe7,0xdd3faf14fe9753f9,0xf762e824ec9b3226]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x21084210a690,0xdb90a5cac8a10843,0x9e6de0439a51cda9,0x8436e4383242763,0x9a726494e0836a86,0xe47e6077d083cdaa,0x5340688ce6c100ac,0xd4feae53f9d14fe7,0xed3fa0162ea44d99,0xb3238738f7b9c714,0xa49d53aa755c6f4e,0xaa0f71bb738e6947,0x71e371f571bb4167,0x15c75523b8ea9f57,0x1d541ee3da78ce59,0xd571e93aa83ce694,0x53aa7d4e29d53d28,0x54f8a0159aa0d5aa,0x833a27ed90b0b522,0x7d4dc9f540252e70,0x4fc9c13627e4d89f,0x93be6f4f79c13629,0x4d309b143694d06a,0x533f2704fc9c137a,0x894e0a0d38280ceb,0xa016ee8055ca273a,0x289cdca7b3f68054,0x88e739ce71c52867,0x54ea9d53e2e3aa83,0xdc6edce39ae3c6e3,0xaa7d5c754f4b8f49,0xc539a755239d53aa,0xe3aa7bdc704f19cb,0x3aa735069d541e73,0x506a153e281d00ac,0xd506ad541afd3f6d,0x6585a013eaa54fa9,0xb327721cf21cf21b,0xb382504873c87048,0x73ec7bc873dc6ed0,0x790de90842109ed8,0x8e37643764210922,0x208424927f908959,0x83ab63de6e4f7ac,0xd686ba4f7afb3b27,0xf538a093766e4878,0x4441cf111073c481,0x204c120c75448321,0xc6ec4441b7110441,0x210210848308c811,0x44120873c441204,0x41139338d210844c,0x446120c871bb1104,0x2370464088631982,0x229c29389fb8dcb8,0x70b92d9d93fa7550,0x494388883622220e,0x7890240902418e38,0x906438dd888836e2,0x220d8888827a2409,0x240902470c71c48,0x321c79c44421b110,0x44110481105c35a4,0xdcce37842108c232,0x44108ce1190221b,0x635b246a2228948,0xa4e3b2e3b2e172e4,0xb671ceca574125c4,0x836282768421071d,0xe3ce840e83ae842,0x683828433c3826b5,0xba1926ae41a78d0,0xda106d507cd0e256,0x8437c63923b1c79d,0x874e39f338e79d2,0x3ac9421d3e649f88,0x74ec9fb1be2dd52a,0x554a764ee9dd275]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x2,0x109a0dda0dd9bd2c,0xe8363c3828376e3d,0xe839ee37683d0842,0x386b5ce71bb41bb4,0x228835e8715d4710,0xe49e8720e39c5720,0xd8bb87bd009ef59a,0xb9d9e9ef3a29ddac,0xa776366ecdc91820,0xe7a0dda0dea0e7d0,0xe0a0de9af48a839e,0xe37a7d5083768470,0xb2b9ce421142c283,0x5e837ae37a837bc4,0x3901a1c835e715c8,0x382ee1f54026e4fb,0x9f55ce7d4e89b362,0x2914e99bd37246c8,0x39e837683d2837a8,0x37a83ca71d06a105,0xb8f39bd42108e1ad,0x2c6e396e43283e28,0x45106bd0e2b6840f,0xc63915b1c79d0794,0xe39db71e761e53ce,0xa75c54d8795069fb,0x3b284475ab541a74,0x506b2136674cf39b,0x328912086c44835a,0x6ec4411ad1304594,0x4c15844170d69633,0x1c71784812048123,0xc1d4e31ad71bb17,0x906dc4210846b786,0x518d68bc2108af88,0xc231591784231c51,0x18d68ac6c18d69c5,0x42e2b18a88ac71cd,0xc9c73723a4e19c73,0xa271cfe9b33a65c6,0x220a8236a2650b08,0x8da8b4220a82e10e,0x8914376639a2b08,0x42108457c5c120d8,0x3505010848e1846a,0x1af2ae2d0842e090,0x6a08d4168c6bcdf9,0xa82d19c6fce29a8e,0x3762d70ef9a82d1d,0x93ee734739cd3a27,0x34fe9cd36690ce99,0x5f210575073d06f5,0x7a51c415b71f542,0xd89bd420dda11c2,0xb2e738dda0dba114,0x2ae835e837bc4390,0x1a1c6ed06c4d79c5,0x71bba15571bb3aa7,0xbcfaa013727dcfaa,0xb53ea744d9b2148a,0x74cde8ab257420b4,0x20f4a108a20a99d5,0x3be8416836282d08,0x4238545ce71bb41b,0x74228835e871bb41,0xc1e51c80dce37683,0x626bce2b8ddd0f39,0xf5402a55389f5386,0x7d4e8a9550e914d9,0x9bd36645643d2439,0xe439e4363629fe41,0x6837a6b4dd908421,0xd89b797906b4842,0x14d2588524d69092,0x3bfe38f095906ed8,0x77ca1d8fc9fb3f27,0xed00ab93f2744fc9,0xfb3f6a44dc9eb211]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x9490580,0x1290010000020025,0x2048120481e0581e,0x485c05800000c20,0x108001004807,0xc1f0b1f0bcf09bb,0x64f04c85b04e329,0x2417291df942de97,0x2da97a46be9eb7a5,0xca7a46be1c37be30,0x25fd0b97742e4d47,0xd8c742e25c2c8251,0x3d5294a37eac28f0,0xe1584288a51bfc61,0x5851afc215ec2b07,0x85585610a260df9b,0xfd28dfa0df9318e6,0xd6e2cc1ca79f326,0x67cc61a4312a7cc3,0xc9f30aa7ccbe8f49,0xad35ac2f6c35ac35,0xa5e50c97738e784e,0x39bb35a6dd86d586,0xb586c4e09ad38e78,0xcd69f1362c35a6d4,0xb79b53e66d4e39bd,0x36a7058c38e91d87,0x1cddb0d89c73e6c3,0x626c4f99753e67bc,0xdc9fb54a6e47b9c3,0x54a96d529fd3d682,0x5259eb2db0000000,0x2420000000016048,0x1610000000b88004,0x1280000056008d6e,0x58e30b9b0b09312,0x3ac126c0eec2d685,0x40e8b4800000005c,0x4000025a3be20000,0x40014784c000000f,0x46000400005a00,0x9457ca69b52de6d4,0x979b51e26d4489b5,0x2d278c0d8c400802,0x10000034200,0x802008020200f19,0xc240080010009004,0x8100000104000052,0x84829682da825a,0x81de811e6d43ab80,0xc8cc5194616ba328,0xc3ae6bd86bcdda53,0x446c36f4650dad0d,0xa96939a72ce69bb6,0x1b1a52943826f4d7,0xd0d79d741b4a1af3,0xaf435e6ee86c4d7a,0xd3b66bcde9bd3b6,0x8ae87b4d9a013b27,0xdd199c3466745199,0xfd45e74cff9b32a3]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x421b701004010040,0x1004b00826008000,0x840000200004000,0xb0840002c01008,0xac01290695068,0x5048d043d028d820,0xce583519e41b141a,0x341d741a141d741e,0x561b138283ce71d0,0x6a103a0f89b14210,0x8e1ad306e396e376,0x836e845106bd0e37,0xa8383c63915b1c6e,0xd06c4e39db61b136,0x2e33ec3ca834fd9d,0x94ba434e1a0d4428,0x353c9b33a679cd99,0x4c8080200843e202,0x18e5808021004000,0x200000000121080,0x400005600948,0x33a832e827681a68,0x1426b4409cb0662d,0xc001004200801500,0x802000004042,0x20800200808,0x8235a020002800,0x4a41954121410b41,0x9b409fa07f3c20c4,0x5ec04010040104c0,0x1000010800080001,0x2c210000b00,0x4020002b004a4199,0x4193411f4109409d,0x607d3960bc57106c,0x5065d0655064d075,0xd0794e3a0d420742,0x108e1ad302e396e4,0x3283e2845106bd0e,0x322831fc63915b1c,0x79d0794e39db61e5,0x3cea75c6358794ec,0xabb20670d06a2141,0xa9e4d99d32323827,0x4e09b13826c4bf9,0xf940e6f4f3a13362,0x84d09a1d42662cc4,0x9c13827e532a1b41,0xa7b4fca1d3ae88d1,0x198743a7ed5db416,0x9e9f510a7d61e7ed,0x489b33ba3de00100,0x200000001e00800,0x5800200005,0x80000005c400118,0x51165117b113910f,0xd109b107b5029149]) = true := by decide +kernel
theorem c104 : R 104 4 (p64 [0x10843624212443,0xe282108424bc8410,0x9023092b2107a0d6,0xf0dd967376504898,0xd73766acf38690c6,0xf4505073ce7a106,0xf508471069dc841b,0x739e84211c35ae72,0xdb9cf4228835e87,0x1bb41b7e21c93d0e,0x37683626ed1e9c73,0x8ae3768362e377c3,0xbe7bd009ef372445,0x5a9ef4b6764fe861,0x766ecdc925a1083,0x9e6f5084710695c8,0x41b137a841bb4238,0x615ce71bb41b7422,0x85cd06bd06f506dc,0xe7f10e406871bb41,0xb135e715c6ee86a5,0xc6f687bcfaa0127e,0x7dcfa9c33ea74443,0xa9348a0e4de9b924,0xb01086dc04010040,0x1087c40401240208,0xd680802100020000,0x1000000000908400,0x200002b004a41,0xa741a3413d40d540,0xa535a214e58371b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104)))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk book p10u3d1 p10u3d2 108 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem c0 : R 0 8 (p64 [0x63487635d,0x36048520dd5755fb,0x5458d74c8175e0b7,0x5c7f75d85635d597,0xd8d54d536a5cb54d,0x531f60b48df948d2,0x3aa61d62589675f7,0x394e51b84547b455,0x8d3a479454e950c7,0x71d5213a521544e9,0x1cd1575ce95b5635,0x8d991c57946d215b,0x4e91bd1563515635,0x2b1b51554d719051,0x554d994552169d15,0x485514554f57d734,0x85534ac6b485535c,0x5951a52d19d2386c,0xfd0cdbf954012d06,0x3465635d36046318,0x5d5645fb17dd775d,0xd9176199462b16dd,0x9635d597d8d7ed8d,0x6a5a965459656413,0xbde515d23aa54d3b,0xcef05d9b154e51b8,0x7ec53544517d44f1,0x3605646058fd6d72,0xe3112e5172e518ac,0x496a6076a6056a60,0x96a6055b60511e07,0x3f4fd61e1d3f54d5,0x354d3f4fd9c4e51b,0x85144540c4340d13,0x40d4f44c417143f4,0xe5554e5516a43d44,0xdc967d9f40d7740d,0x975dc3b745cd7456,0xd44e0b40d454ac39,0x4ad8556d2b57c374,0xad8540d9740d4f4e,0x60940d395b50353d,0x398255b81d5b0d50,0x370cdf49d0562433,0x3be75534df3fcbb9,0x810c54f0bd4f5a59,0x1645510b5f565d97,0x65dd972dcb5b6315,0x3d8181d850ad8564,0x65f53d6d53c2981e,0x4d8f529625bf3be7,0x1534df3fcdf3946e,0x12109d2146d3955d,0x55094235c59146d5,0x15c55146c214851b,0x745cf7341f6bdcb4,0x6d6d5c56d5e41d4e,0x52156d215c595485,0x855c595485857353,0x95559169e5f4854f,0x5c5514e54f6541b5,0x6dc35cda75c5c556,0xc1937d2d60d9d954,0x17c24fd37cdf2ee6,0x41553c1353d6964,0x41103d510359765d,0x97765cb02d6d0254,0xf6040761595615cb,0x53d5153c05714033,0xfdbd4d5f70059b9c,0x4fd3fcff37ce51b8]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x438c8,0x7190dd21c7044486,0xeb11b21ba4210dd3,0x7484910cf4108438,0xc8491828410902dc,0x8c21bb22210b2338,0x749a67495a4a90e7,0x48f2748a22185e8d,0x8263c0438c87190e,0xd21ba43748719b28,0x990dd22664344888,0x90cf22224476c8ea,0x226ca2645cc84212,0x5e2fd07890902309,0x2b2161b1b27ba266,0x6a2655926428ee31,0xa2627a262084a089,0x132666599263a228,0xea26aba92a4a22a3,0xa22a397aa2ae688a,0x668ca32aaa3288a2,0x289bea88a26aa98a,0x61922418ea30b8a2,0x6b8a1f846078d278,0xe3f1c7ef58c1b7ad,0xe2fd472f4d936cf5,0x3b7c71d8ddf1c687,0x9767c9cf63d6deb2,0x3a859b27cdbc7a96,0xa7aa1e7adac6ca87,0x63650f2a4a15dcb9,0x5dc8f1c45d5dc4b5,0xdc3b07c0b22bd435,0x2df50d4119d2170,0x38d195a690d4347a,0xe8f52d74859ea599,0xc27beb5a3b525a6b,0x5ad217a37688cea8,0x81a0f439d074bca7,0x27c8d2052b1b52b1,0x252b0e52b2c55b01,0xc848e774ce72bce9,0x54ce92b4e954ce75,0x452f615132ad1b65,0x4e9754e93a4e939d,0x2f2a51b46d1b5b4e,0x75a4e939ca745571,0x45521294e76052f3,0xa51b814e946d513a,0x54f4e5734e5c53a5,0x4f484a34bd913952,0x31a4ef654fd37e4d,0x37cff2c66358d635,0xd3604a1755d57ed5,0x175dd327dd782dd7,0x2756d605857565f8,0x659554da972d5354,0xc9b2660b4b5f94b5,0xe5aa4fd49e3d4b5b,0xd394e51b839dd339,0xc973a4953a4e74bc,0x932451b4851b544e,0x7604e954d6375ce9,0x614e75b52f615772,0x3d1b65579864e939,0xc8d58daf58d7922c,0xe77652f3a51b944e,0x946d6d3a597745cf,0x745c53a5976bc894,0xbdcb3952d19c578d,0x5874152960d352d0]) = true := by decide +kernel
theorem c16 : R 16 1 (p64 [0x21ba438c871,0x9ba6b90e39216438,0xd07390e321c67190,0xdd2109221a282108,0x424bc84109023092,0x2213b21b3c39cd53,0x9caf39c971ec6539,0xc531143109c151e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk book p10u3d0 p10u3d1 17 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem c0 : R 0 1 (p64 [0x3,0x2c212641f264b336,0xc1d06c9b26ce1384,0xe148d15064b72dc9,0x932c1733cdf33d15,0x2649b91c9943cf10,0x54130440f0340b6e,0xc0901c0500c011b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d6
def R := chunk book p11u2d6 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe noNext ok
theorem c0 : R 0 5 (p64 [0x28004,0x6000140019000005,0x7800044601011,0x8080000002180000,0x21000290842073]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d6
namespace Cp11u2d5
def R := chunk book p11u2d5 p11u2d6 5 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem c0 : R 0 8 (p64 [0x20000a000000,0x15400048000104,0x1400000,0x820000001800002,0x5800000000000460,0x8008c0000000000,0x2500060410000000,0x1000600002008,0x1680000000002420,0x1600012008c000,0x805180014002005,0x7800000000078400,0x4028c0b001200,0x80b30002800400af]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x180050000000,0x80a00800780000,0x94002d010002,0x1004018800008000,0x161080005802010,0x15842505c80000,0x100000280000,0x5f0001600000,0x114000000000168,0x5800000045000,0x5a0000000,0x463c0000002050]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xf00000001e100,0x4100001001a4421,0x842418461110008,0x842118c610846e18,0xc2318c2218417202,0x4018800008020,0x4058000003c2100,0x2f004a0a5010002,0x1001000041200020,0x8600000008,0x4000a401082f8040,0x1000200801016000,0x100430000003,0xc210002f004a0be1,0x704202c421184617,0x842518c210162304,0x66308cc11846105c,0x8000078000100000,0x3c20014200002003,0xc024004a40058003,0x9000001840b0,0x90812100420af]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x2000420000010c,0x800000210080,0x12c008000148421,0x5f0b82109463084,0x2108c630842308c2,0x91b82308c209b108,0x5c1084a118521080,0xb108c630842518c2,0x3304611b8a0b4000,0x1250000000121000,0x10400640100020,0xc4000040100202c,0x1e108001780,0x2505280802000401,0x202c0000000200,0x8600000078420005,0xe009417c00000001,0x80050000a02,0xe084058842308c2f,0x84a3184202c4608,0xcc611982308c20b9]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x100,0x5000604110b000,0x401100c94a1298,0xf561460014004600,0x40018,0x802064000000,0x10000000c000,0x401034800000000,0x4001800008001,0x320000000001000,0xc0000400081a,0x400000001000a032]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x200803,0x13ce611802041000,0x25000603c1,0x80220802208c010,0x4096001000c0000,0x19000a00000100,0x2001e000001d400,0x140037000000140,0x100005001180000,0x1b1e000802046]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x2,0xc0000160581205b0,0x140020940,0x58001594202f02c,0x703340000000002c,0x601000000842,0x6e0001605800078,0x160740000060b000,0x90b000080b07400,0x10160103a1987080,0x200802008803080,0x308020032000000,0x405000604b,0x2000005,0x605000880100e,0x2c18020081180220,0x4028b0600802046]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x8c7800000,0x60102f800000000,0x1a4000000000403,0x40073000000004,0xa001680800108000,0x43000020000008,0x40002c01008000a4,0x21082e4000000200,0x1400320000002800,0x200140018168,0xa000000080,0x400004010398,0x10040037]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x1,0x802000000086000,0xb00c0200000084,0xa421082a80400,0x840000021800010,0x42000160080,0x4000521084172210,0x42108dc11846018,0x40a0000000000000,0x78000084201,0x8820400001a400a5,0x1024200842100401,0x200a401034804,0x4008c01004064000,0x580020000508,0x38000f000,0x2c00100002,0x840000000140007d]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x8021604,0x6100406421084213,0xc63084210886108,0x88108cc31846c185,0x3082bc421084261,0x8c610842110c2111,0x211986308d830a0,0x6105780040100401,0x26000020000058,0x4200016008040005,0x6009417c02000420,0x803100001000002,0xc210000b00402000,0x2b084a0b90000001,0x80000002000c0100,0x1680400084000002,0x1800010000004200,0x80b004020002908,0x821061800000002f,0x4200000180000,0x200002f004a09b]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x21080210b02,0x308401023004202c,0x210906008423080,0x2b03208421184611,0x10210840598c6108,0x4602c4611b061590,0xa98417c21084610,0x8881084202cc6308,0x4230162308d81590,0xa98416821084058,0x42160c610842308,0x2b0370000000000,0x4800000000001544,0x1080201e0000001,0xa0000200000050]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x2280000000002a80,0x4010002004c0000,0x161080001006,0x2b004a0af000,0x400000010c00008,0x21000090040,0x20002908420b4108,0x4210986318421090,0x2218422104233046,0x11b0614100a98418,0x60000000780a0000,0x12c021700210,0x8424180200bc205a,0x10842308c2220421,0x80b318c2108c058,0x8c2360c2b20c20b4,0x1084230844408421,0x166318421180b11,0x846c0ac8054c20b4]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0xc2b0,0xa10b02c600c80000,0x280000040008,0x1404210042128421,0x8c211800aa200b0,0x200808c000008000,0x1400000200814042,0x84250042118421,0x1802202f88401084,0xa108423084230044,0x5f1004216002028]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x108021,0x60421280203c1080,0x2160421094010120,0x9600000000140000,0x230000000005,0xb400001e5c000,0xa032100583080202,0x800b02128027940c,0x8022005800802032]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x421004250,0x521005230042102,0xfa9405180ac280a2,0x408c0000000000,0x8a00002002d0,0x802c080202300000,0x2,0x2840be0000000484,0x240012800,0xb0002b0000b080bc,0x801682108021004,0x2018401084010017,0xc00000180000a032]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x6048c03,0x40118021000200,0x8403484207d10840,0x1004200800308001,0x802003480800100,0x611000000c0,0x2000000840900401,0x829400000000008,0xa0000000000aa200,0x880160c010040780,0x1200000228000,0x2d00000280,0x18006421080212,0x8029080600042055]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x200,0x400000010c00000,0x420000010000,0x1484210550842118,0x461110210840598c,0x61084602c4611b02,0xb20c20af00004202,0xa000004010400008,0x1210800012c2,0x100015802006688,0x4210882218464088,0x210844318c220846,0x2c46118461582e4,0xc40000,0x2000010a4000006,0x24010898c05780,0x228000000,0x2808421004200,0x8001080010802003,0x2000000000000040,0x1000928c000,0x400af]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk book p11u2d4 p11u2d5 136 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem c0 : R 0 8 (p64 [0x410000d0,0x681200940003,0x402035a101450001,0x200b4005a08d830a,0x2e308009602c0058,0x18b0000b0200002c,0x584c00000000e0,0xa25000000ac01,0x2238161390ff0000,0x1c00d0800,0x200c27ea0001e0,0x1a128000005a00,0x802c28a1d6000000,0x2801a100000,0x4000803585272080,0x1000200d0a8a000,0x1680200a981090,0x78000001650,0x1ad00600001002b,0x8600340002401181,0xa0035a0005a30941,0xfe42108422372229,0x282108424b400a11,0x191244429246118b,0xc85f000000000022,0x2001800d0240d414,0x30034030800d0350,0x61035a003420,0x6840100424000000,0x10000d111b,0x10029453001a0,0x40008014c30000d6,0x84090002d184010e]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x10000,0x1140000000,0x20800078000008,0x60000000000000,0x20043801a000,0x1a000007801a0015,0xa000000001e10000,0x100a00000000070,0x1003d4169286,0x5a4005a00b00d6,0x16002c0058100,0x98000120000c200,0x3c00084000816122,0x2012200042130001,0x842460401084200,0x84a1004068040008,0x202c2f800000000,0x24400001a02,0x9453001a00012008,0xc000340119130005,0xa00801eaa52954ca,0xb0ac2b0a5294571d,0xc7c2b0a44f0ad615,0x85153fc2b9851145,0x4570a71f4a71dc7c,0x630cc09b00000000,0x1e1001a01000,0x6b4a06800042c8d,0x814a29816003d200,0x91130002d0040113]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x2c0,0x1e000000f,0x16100000000000,0x7800b0800000,0x20140000000000,0x8024e0b001000,0x1700000f02c2003,0x402001a07a0b5824,0xa514c00680007a00,0x908c00035a10340f,0x3c2d005407853c0,0x2c004040,0x340002402001a1,0x2800040040401012,0x92f0000014002a00,0x4cc089801a00000a,0x8000f01400000000,0x2c00000022800000,0x5a0000000009,0x8000f00400000000,0x2c00000450000000,0xaf00000000020,0x10002280000,0x16100,0x15e0000000001e1,0x2c00000450,0x1f300026c00,0x1000000000110,0x94c80000000000,0x800040460be]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x10068,0xd0082a0000b000,0xb894000200,0x2020020810000008,0xa001004cc082008,0x45ac040108021155,0x10c44bd55010002,0x80200801300001,0x2c210000b00,0x4020002b004a13b0,0x1a000002009646,0xc008080005800010,0x40000d128000420,0x800408024020002,0x8004c0105cc09880,0x200800404,0x2c00008020000,0x5894000210040025,0x25e02411b0100014,0x1882528d8082e60,0x514000000000000f,0x80006800d0000f1,0x23020020000f41,0x1b00986000108081,0xa00050008023a021,0x4222a001006200,0x20004010000104,0x800000b00c020000,0x78420005e009420,0x8210840108421346,0x2008421084014042,0x3004680142119001,0x59c710035c00f000,0x4003c000000f000a,0xf00000100000000b,0x800b00005180000,0x380000004610e]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x5800b0000003c0f,0xbc000340b008000,0x3d046c1e130c0068,0x7880908c0002d,0x6101290781e15802,0x4a41e1590001a000,0x20090064008080,0x58000100400013,0x1280004200800820,0x40120100080a0a13,0x41330276001000,0x200040100024802a,0x200040000090,0x840200800009046c,0x260000012420100,0x14002009b000000,0x2000000200000,0x8001000002225000,0x42,0x83840006800040,0x903c0808000580,0x44100001212460,0x8008000210102000,0x2d046c026346094,0x80260040f0a78010,0x100400202b,0xb0000202c006,0x84a0001080200208,0x1004804000500098,0xb099812701088d8,0x2008406400010,0x4800084000840100,0x6200002000005842,0x1600804000560,0x9424e0040008034,0x680400202a0000,0xb000000000789400,0x200202002081000,0x140020099811d]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x210842122384,0x4446444488884888,0x9821091132562309,0x1110842c28c20744,0x23222a308d84a7c6,0x1591146c53c42108,0x4210a8611840e884,0x215309fa8ce10982,0x10b095a8c2108d45,0x1846c0b543084104,0x210b8210848c0802,0x1084010840108401,0x23000f00000000,0x165000000000,0x8000008a000000,0x36000618000002c,0xb0240b600005810,0x1604816130000,0xd80041280000,0x5600911c0b1c113,0x1084210842251153,0x8c206c42c27ea33,0x84210882328c2108,0xd411846c0b543083,0xe8441104210842a1,0x846110441104c111,0x5e338c81104810b8,0x2338c61204237046,0x118c6168c2122010,0x4002c0000000585,0xe002c446c0405a00,0x2008a4a404003400,0x1a118000581610,0x2c000ac01222a140]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x4888,0x84c1092b12522128,0x464ac4888a829084,0xa32566a0b4290a82,0x128c6a0b42a0a86f,0xa86a0b46a092b14,0xa003400480000000,0x222001800002400,0x444060024000,0xc200000003e0007,0xa8000b02c0f02c00,0x180005800b03c0b0,0x200325600001f002,0x4001842444021081,0x2109111131084210,0xa5450c42508c207c,0x54128c64a4429084,0x2518c2308c616a86,0x11841d6290a42108,0x541094230a4260a4,0x2b0b8af19c6e0a42,0x444424444a4e4c61,0x70c2318c2d184610,0x9100845ac0401080,0x2111b01016010c44,0xa51b010002008020,0x800008260000200,0x840002c01008,0xac01285640422,0x3602000401004010,0x104c000802008,0x4010040580431129,0x100020000008400,0x2c01008000ac012,0x855000f000400000,0x50000010000,0x2000040000050,0x80000800074000e6]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x2111b,0x100020080200800,0x82400040100420,0x8401016010c9480,0x8001000000420001,0x6008040005600942,0xa80538e6128c0528,0xc6128c0038ee3814,0x60484a46046c704a,0x318c271dc7529464,0x2852109110441084,0x2109061184411044,0x13044578ce320441,0x2042118c61204237,0x46118c6168c2118,0x10852e2362e084c1,0x94237052e042290,0xb821084a31b82909,0x82e0ac2e1bc2e184,0x631b8281b82f1b82,0x80a2884c1504a4e4,0x4644c56148488884,0x95884a3184260a42,0xf0986f0982b22261,0x18ce30a061184244,0xb694105816802d0,0x66416359ca482c00,0x581605810019c000,0x3c00222001840b00,0xb081610042409b,0x25250c009024004,0x81e01a4e08400948,0x94800b00060001,0x2000003081600012,0x1024200842440b49,0x4305800902c09020,0x33800d02c0b4016,0x802c0802c6702c00,0x7800444003081600,0x16102c200848145]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x2409021084211,0x2892984610662409,0x184fd48338481084,0x41194610846a08c2,0x360c2d50c211d110,0x441084210911a062,0x6118417888220a8c,0x47c44c694e320441,0x3042447823226a30,0x8423504611b0616a,0x8009842c624202d1,0x205c120ce120ce12,0x4840842120c2308,0x880a442108c63084,0x237046118c6110c2,0x11d1204812048325,0x62419c22211b1204,0x812048123864ac48,0x33844404e2108488,0x98c6108464444611,0xb06110c215442108,0x4ad0e40568472812,0xb9397238c7296c72,0x12b5e5cc525cc0c8,0x21084b111b710840,0xa488a924409d08f9,0x8490468448885bc,0x888f034848120421,0x842446812984610,0x462409184fd4e338,0x48130424478644d4,0x610846a08c2360c2,0xd500130850004223,0x602008401088d808,0xb00864a40400080,0x2008020000209000,0x800000210000b0,0x4020002b004a14a]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x10002,0x111b000840fc0001,0xc80008001080000,0x430000200000084,0x20004b052000052,0x108424e020080010,0x422aa0010062300,0x8400004010c9,0x7800020000058420,0x10002583500002b0,0x84a131130426084c,0xe07a28084a608c2b,0xa9c0ec441094630,0x84412222118c6109,0x84494443312b350c,0x61198a60a2800000,0x165000020000f00,0xb08000e4000284,0x6600c310,0x8441104210b940ec,0xc230839110541084,0x8888ca3084411054,0x623e22634a719022,0x846a08c2360c2d5,0x335302c6240902,0x409064ac48338444,0x2362409024090227,0x4832562419c2220,0x3510842444c63084,0x232222308d830886,0x10af210842568720,0x37423940c5c9cb91,0xc6394b639095af2e,0x6292e60640000002,0xc02591b05816c000,0xb020001004b06a0,0x902c260000010019,0x8001789409008000,0xac01223820b1c14f]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x108421104410a86,0x1185c10844120423,0x18c211044108dc11,0x8426088af1929320,0x4c48d113185a3284,0xd8421110998a4210,0x848508c22203f110,0x4810842318c21208,0x998a424302d148c8,0xe0846e18c2318c28,0x190a40a789024088,0x84cc44422a240902,0x4704832262419c22,0x2155110481084261,0x8c6108822090c47c,0x4434848320444084,0x6608c2360c281843,0x3424084814842109,0xa120c2210421084,0x2318c21204240a46,0x44042318c2360c22,0x19497a11511d1204,0x81204832262419c2,0x2215511048108426,0x18c6108822090c52,0xc443484832044408,0x46608c2360c28184,0x29e84211c4443d72,0x72e4210c52d08aa2,0x6872155e31ca5d1c,0x84ad79731497503a,0xc481090280846110,0x8210842130c63084,0x81090241910108c6,0x308d830a06525e85,0xc41004000840100,0x6225ea1800020084,0x55400200c4600002,0x58420100025,0x83700002b084a122]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x12222209821084,0x2a18461092220882,0x60a844571e527264,0x8826084c150c89a,0x8c260846a08c2322,0x7832562d1842c600,0x50001600,0x4710000000,0x1bc2800000020000,0x210835c424440220,0x8481084611802014,0x22004410842108c,0x2300421800210080,0x50802108c2108c60,0x9389111104c1084,0x6118422888220982,0xa1125c6949c99022,0x982130543226a30,0x982150d41184644f,0x64ac5a308564040,0x2980020,0x800100400002189,0x16018480100,0x900481000290042,0x10e1084210802108,0x4230802b08424280,0x103020084130802,0xe05c98c6318c89a8,0xca328c8318c6c2b8,0xa318ca444ca71946,0x48d4a71946a2b0a3,0x703d442108421089,0x44ccc23084110842,0xa0882360c2108441,0x1a82309234fd2333,0x84692462d50c2122]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x842108,0x461180201c421084,0x2108861180213f06,0x80010140106408,0x421084611842e885,0x84fd467084211054,0x328c211044350461,0x1a585145aa1841f4,0x2100d21084613523,0x3094030846118461,0x6c4630842c85518c,0x9588c91a8c211846,0x3084611886103c08,0x5410842108424470,0x2108421222611b02,0x3200210042000420,0x640057000000000,0x3a80000aa000a60,0x14400009e2134000,0x284b30000008c000,0x81f009421d8c5938,0x48f09fa47848f091,0xe04b71dc748f091e,0x14548f1448f091b8,0xee3d30e3b8e91e12,0x348d3f48d23a2469,0xfa7e91a4691b9231,0x9510911008821204,0x2108461180201442,0x2004410842108c23,0x42380021008050,0x802108c2118c012c]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x3000691842,0x3180668cc2001423,0x298271cc25080a30,0x24230d2231841ae2,0x1222210842118460,0x807108421084011,0x22184600865160,0xc010002028020f51,0x2222130421184610,0xce215309fa8ce108,0x4220a86518422088,0x6a08c234b0a28b54,0x3084380000000380,0x2c0000001940,0x100185000000002,0x5282d04218c58118,0x421080220042a8b0,0x6008020821084218,0x4401104611842108,0x2200429e0c01004,0x1362100440085110,0x84217ec930842018,0x40110ca3005a0082,0xbc4210842308c210,0x802203060080206e]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x3000,0x5800058000004000,0x1000000075000,0x398940108348000,0x260000581000,0x16002c260000000,0x710004a000001580,0x58488e0580fa05,0x800b406f00016048,0x1612f2005800002c,0xb0240b600000002,0x9800412800000560,0x911c0b1c12c0000,0x40100481068c00,0x800001b400144002,0x923000001300004,0x20358010131a3131,0xa31346c12c058160,0x2c08004c0000000,0x2c0b02c0b6000000,0x328002189400580,0x1580244702c2722,0x260b02c005810000,0x161300000000b02c,0xb02d800000009e0,0x8e25000000ac01,0x22381613911d1084,0x21304c1704c48c42,0x1084268848360c24,0xe442108d01198232,0x5691985032469498,0x50628624e0000000,0x16000000004000,0x20000000842091]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0xb001600000b,0x2402591b1580000,0x202c0903d6100,0x340900825000,0x90082b00488e048,0xc705004210842608,0x8223133308c2b306,0xf1084218444120d8,0x3084260882219983,0x8c95a46670a0692,0x46948a0c30855042,0x10800110021b4426,0x84210be01100221,0xb061084200800318,0xc0018020e6108426,0x85c1104c308c2b3,0x6b1085f13042170,0xc9198421192b68cc,0xe140441192b11846,0x68d791418610a282,0xc005818b0000b020,0x130000000338002,0x2894005800158024,0x4702c2721cc0b001,0x6062c0002c080000,0xb098000000174001,0x244a000001580244,0x702c2721e02a0842,0x1104462662130d86,0x1856628621088240,0x842d9b0610882208,0x46608c2130443492,0x34a4c8141864a523,0x30a091885dc00000,0x8008024133002c,0x20000000b2020240,0xb0000080208028,0x4c0404c48c4804,0x202424694a46014a]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x2d6002c080000b,0x980000000581604,0x816c000000077000,0x825000000ac01223,0x8163821c21084210,0x844623661185610a,0x8210882328c2108c,0x95a8ce10846608c2,0x3605061842082108,0x42218c010844c184,0x2008421098610040,0xd88020a510842108,0xc2118424444010ef,0x8119001080210002,0x1002a800d0000000,0x16500000000,0x3b8000b080002800,0x200032000000,0xb0800d008,0x3d046c0a514c0,0x680007a40118000,0x6b42068001680200,0x8988488884888842,0x208888a366444461,0x7842a08464ad4670,0xbc21088261946108,0x8221911118469613,0x9159113085644411,0x1114cc4244442109,0x113222230bc22090,0x22088260b8446cd2,0x538c81791110842a,0x1946108464444611,0x929c1929158c2186]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0xa52,0x9491ab0a5628750b,0x88814452954cab0,0x20288a3080ac096a,0x10144008021003fc,0x4888882444424444,0x2118461785411044,0x1114a28911322281,0x946322221222232,0x52632222444d4118,0x4610a78000040000,0x3c0000002000007,0x8400100000f60001,0x4200002006408421,0x84211288a984610,0xf621613f519c2108,0x441194610846a08c,0x2360c2d50c20ff10,0x8444266240842120,0xc23204440f222090,0x2108463190220882,0x9098241bc240846e,0x18c8110c63205032,0x5015401088d8000,0x20080200841e4000,0x1048000840008401,0x10ce00004000,0x10800058020100,0x1480210a2884240,0x90210902508c8110,0x4412042109863190,0x22088220a824193f,0x120423504640898c,0x1902d19025145140,0x2c001000,0x130000000000040,0x8200000002c000,0x4100000028420fa]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x4000200002000000,0xff4c880000000000,0x510080090832000f,0x10000000200,0x800100000000003,0xc005940002c00014,0x60000000ca000000,0x118460120581e002,0xc00580000800b481,0x20481205bc0f0246,0x4741206800018400,0x780010800102c244,0x4026220784010842,0x6004240842c18c01,0x1042100421344017,0x8020088190212222,0x1085400040488421,0x80220044108c230,0x5a128c000800000,0xc000841e02444426,0x85411042308c21f,0x442a294531929148,0x4415042318c2d088,0x221a4644c5221a82,0x308d4109b0000200,0x9500002000,0x1a1000a10000,0x1b3002e442130,0x44108c230ac220a8,0x210854328c2b0882,0x2098261125349497,0x8bc410986608c232,0x578325228198214a]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x84,0x110421304017842,0x4004410b06119001,0x10021084000042a0,0x8021084200802034,0x4011310840110421,0x3042008820084241,0x8400084210000108,0x8510142100401016,0xa007a80000001000,0x9000400000d00,0x4c1800000000000,0x164021094200040,0x16a00820802208,0x4260802208022084,0x2460464000210840,0x42a0802108020,0xb42007800000000,0x24a0000020000,0x1610000010000,0xb084000002b8,0x1cc00780000083,0x5000400000002c00,0x1000028400000015,0x4000b9003c000080,0x408002003c00,0x2c00100002,0x8400000014c000dc,0x3c000080000020,0x2c00100002,0x840000001dc000b4]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x426,0x84c1088c4545411,0x9131191315854108,0x4a3184220842318c,0x2108c21591132562,0x308c212210848108,0x46300426004410b0,0xa308021080010a82,0x100200842119460,0x8170f0003c00100,0xf0000003c002bc0,0x40000000800b,0x518000000338,0x4610410911,0x12222e0846e08c88,0x8bc21304888b8211,0x8c64445e11048888,0x4631b82f088221ac,0x26191111b82f1982,0xb0ac89111304c130,0x541188b119131585,0x411042518c211048,0x8884631842208869,0x982b22264ac4611,0x8426c6170c23188b,0x3084611887300c23,0x806308c20000253,0xc0908cc11846128,0xc118dc1088911d0,0x5a4ae8240b495d04,0x816802de50412359,0x1d47412078160581,0x6058160400221c00,0x1f40001840078001,0x800102c244402ee,0x6170c23191331846,0x6180611840318461,0x518121198230,0x8c2508c6e08500f5]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x108,0x8d80800100401004,0x412000210040,0x108020080b00864b,0xc04000800001e108,0x5802010001580,0x250ac88401104213,0x401106212002208,0x58308c8008801084,0x20000210c6200842,0x80205440113108,0x220842608022044,0x24004410b0611900,0x1100210840000421,0x8440108401004098,0x8022600780020000,0x2ca000002,0x161000400,0xa100000001b000,0x3ac4200882108021,0xfc424004410902b2,0x4c23200220042100,0x1085f100461004,0x102220089884011,0x421304200880110,0x42c1846408001080,0x8041000210842,0x1003844011042130,0x4200a42170021704,0x2508029004210840,0x1098200002100503,0x802007f88424080,0x110421098630042,0x6004410b0a308021,0x80010a820100200,0x842119460080f113]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x1088d,0x800401004211e000,0x824000420084000,0x10c0000160180,0x4000001080014802,0x108e808020080200,0x8020080127200108,0x200000100430000,0x580601000003c21,0x2f004a1130000,0x581604816c0000,0xb0200002c0902c26,0x7b0008250,0xac012238163,0x82262108884cc481,0x842418464088823,0x44412042108c6320,0x4411052130483784,0x8108dc31902218c6,0x40a0640a02a80200,0x420004000860000,0x4000840004200000,0x2020010080010846,0x80101204000902f0,0x8423002111b00004,0x100401084680002,0x900010800108021,0x10c000080000,0x210000b00402000,0x2b00421450084210,0x9020004210840000,0x4260812108021090,0x2118405184640056,0x10802007a808446c,0x4010802111b0101,0x6010c97808001004,0x100400004120000,0x1000003c210000b0,0x4020002b004a14f]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x5e1098c108426,0x2a02f198260849c8,0x842128c612042130,0x463118611188a884,0x6818c811b0c30a02,0x6202111b00084000,0x8400000218000108,0x8d808424c0001048,0x1000400000178400,0x139008440005200,0x842800b001080000,0x202009021805800b,0x10002094000,0x2002020012a00200,0x20a00133024604,0x9c44426622090210,0x8424184611104788,0x822098222bc24190,0x810842318c812042,0x370c6118c6158c21,0x3611044426621204,0x8108483384670882,0x2090220882608869,0x906408881084244,0x4c63084232222308,0xd830ac610ac88481,0x20464ac467088220,0x9022088260886909,0x64088810842444c,0x63084232222308d8,0x30ac610960844108,0xc8888c2208421114,0x23224210848898c6,0x1110488846444461,0x1b06158c20ff0108,0x211490008031000,0x200802008020049c,0x8000058060100000,0x3c210002f004a104]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x2111b0100422,0x4a02024020900200,0x8400084000002180,0x10000004200016,0x80400052108425,0x8020004200802008,0x860000401004,0x8000840200800,0x1010008040480412,0x40020240842131,0x22424224a8a90902,0x32e210847909220,0x50821203791840fe,0x5040428670398529,0x848408421214632,0x4212042108c6418,0x441084bc89464184,0x44236211bc2323c1,0x8b0630a02620200,0x400084000002180,0x1004211a00007f,0x1204001004200001,0x80000da01008000,0x90010849c0004200,0x802000481e041a30,0x160007f0400004,0x8491820020000840,0x6b00810010026346,0x9004c009a34bc55,0x40100020080130,0x80200002008,0x60000400000b0840,0x2c01008000ac01,0x2841000010802008,0x20080010c000080,0x2000020002100040,0x80800402000412,0x4048109a3122]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x21090847c48108c,0x2320444236220902,0x1084c318c8110441,0x1048609068090642,0x423304640886c19,0x28190280af08421,0x882231331098611,0x8561084412042214,0xd830844110423304,0x61098221a491a522,0x830c94a466141231,0xaa0000902400024,0x208002024000010,0x480411804010100,0x4048409864bc0012,0x41400240202c29,0x2f04051448109084,0xcc421090a1090240,0x842118c640882409,0x2609064ac48108d,0xc31902218c640a06,0x40a0262007800200,0x7800b280,0x8000000002c2,0x80002c0001420,0x750000000,0x8c2580902c0902c0,0xb781e048c9582400,0x5800b02c0b020013,0xb0004a8000308,0xf0002100020585,0x6009b001e0008007,0x800000000024a000,0x20000000161000,0x4000000084000003,0x88001f402111b010,0x420080202c0219c,0x200802008449404,0x100404804120040,0x800000210000b0,0x402000290842159]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x84504,0x401086225eaa808,0x10040100400980,0x8000016108000,0x5802010001580250,0x8c00842640401080,0x2115501000200802,0x80130000100000,0x2c210000b0040200,0x2b004a1130108b5,0x800401004212e032,0x5e00108001080200,0xc40000400000b084,0x2c01008000ac0,0x1284880400080310,0x1004009800008,0x161080005802,0x100015802506b80,0x8455400200801300,0x200042008031000,0x1000002c210000b,0x4020002b004a0f,0xf0100021004010c4,0x401000010008,0x840010002020010,0x800104800010120,0x4268c4384cf28221,0x32826094c178424e,0x44210887518c24a4,0x4213046311861118,0xaa8846818c811b0c,0x30a02622108884cc,0x4810842418464088,0x824c4412042108c6,0x3204411048130483,0x7848108dc320c811,0xc63205032050159]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x1886318c,0x622f0a5192f518c6,0x31a4a52111519089,0xa9666256632a8a53,0x8ca3292344d46a28,0xd4c68ca71a829421,0x90852c48108c232,0x4442aa220902108,0x4c318c8110441104,0x86296241a0241908,0x108cc1190221b064,0xa0640a02d000020,0xb00008008200200,0x4e40000089048165,0x180404010040488a,0x4c3112f50c00122,0xa480828184c0405,0x85412f5541018131,0x8c63191352946519,0x6318ce518c87190,0xe454c6522665194e,0x3292351a8a351465,0x38c2262120481204,0x2322223204411048,0x10842618c6408822,0x882609064ac4810,0x8cc1190221b0640a,0x640a02802120481,0x1913119c22088240,0x842130c630844110,0x4c110d2120444084,0x6608c2360c281842,0x3024084840902520,0x4212042109863184,0x412042120ce10888,0x108cc11902360c2b,0x1902109010802114,0x1010c44bc9901000,0x2008020080130000,0x1000002c210000b0,0x4020002b004a118]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x40,0x10002008020002f0,0x422d6020084010,0x404816120160100,0x4212200001010804,0x101601048880800,0xac01285a0421210,0x4d89021184640888,0x25c4412042109863,0x1902208824098241,0xa0240846618c8110,0xd8320503205014a1,0x2104d8949f88ce10,0x88210842618c6108,0x42110c2111021198,0x2308d830a06107a8,0x90220902108c2308,0x82208826088a8090,0x64088210848898c6,0x1204232222308d83,0xac6108c08481204,0x644c464384210842,0x618c610842110c21,0x110211982308d830,0xa061078084240842,0x40854318c2109041,0x9044cc422184222,0x42419c233842150,0xce319c2219c730b4,0x6109608422213312,0x42308c812044110,0x4210986318441104,0x4110483405a32102,0x1198232046c19023,0xa026c2109022090,0x2308c22088240842,0x130c6308441104c1,0x10d2120442084660,0x8c221b06140c211d]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x11048108,0x42108c6320441104,0x8150483784810842,0x418422208d108dc3,0x1902218c640b4640,0xb424e02111b00080,0x2008423400010480,0x84000840000021,0x8000100000042000,0x1600804000520084,0x258000080b000004,0x120104004009c80,0x240228c02020,0x802024450261889,0x5a2a000910524041,0x40c260202c2a094a,0x36080c3008020004,0x10040005e000802,0x84010040481612,0x160100400000808,0x4020080b00824440,0x4000560094294210,0x90827448108c2320,0x4440322209021084,0xc318c8110441204c,0x120d012042330c64,0x886c19028190280,0xa508824090827442,0x120ce119c2110421,0x84c318c21084221,0x842220423304611b,0x6140c211301088d,0x8080010040100400,0x9800100401080200,0x8024804325e02000,0x400000b0840002c0,0x1008000ac0128528,0x4211109989021184,0x640902208821084c,0x318c220882208824,0x1a02d1908108cc11,0x902360c811850136]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x421110210,0x8424184222042408,0x42118c6408821098,0x2309022104233046,0x40886c1902821253,0x2050136108021004,0x21090210858308c8,0x882108c200844f,0x880010802008a110,0x398c6318c64ad46,0x5192b32229598c63,0x24785189f518c652,0x57851946524697a2,0x2a3312b47ccc4ad4,0x65292b14a0014010,0x44f891d123a260c,0x4da8b2753d210e21,0x3044111899884213,0xc8888c2b0882408,0x42150ca308441104,0xc13088d9a4a70ac8,0x88846608c2325783,0x252281842d021222,0x212222208888a362,0x11b8230bc2150423,0x256632522f088260,0x8463184220886919,0x2917b86444461184,0x2a80903c007800f0,0xa4007a4a182,0x40f581e048c94824,0x681e0780012222,0x340008400081c1,0x7802800000924cc1,0x2000004000612004,0x100000000308040,0x481e048d240000f0,0xd2048003084211d]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x2109941084a1,0x1982b3042444424a,0xc42518cc1584c108,0x4c30982848c2319c,0x660a0c524cc140cc,0x5384ec4213282109,0x4215982122221256,0x2128c66090260842,0x6184c14186118ce1,0x418a499828198a70,0x9388401084958042,0x17042128c237002b,0x8421004228c4200,0x40114a2008c1cc0,0xb0000300000,0x200018400000200,0x6121cafd175a24,0xf453e8a0b9690f51,0x84260a426084a10,0xacc108a310b82128,0xc61192b118c6140c,0x2e18c958a0c308ca,0x104000451891d123,0xa260c4f989e9336a,0xe62109821084261,0x8461118928848888,0x4216146114221098,0xc1184c3088c45442,0x331461185e11d108,0x4440842109061190,0x22204240842118c6,0x4088210982309022,0x10423304640886c1,0x9028212532050140]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x80200,0x80208000000,0x200000078420005e,0x9482ad08ba1754,0x56288a2e9ccfa21c,0x20000000800,0x1e10800178025,0x20a9422e85d5124a,0x228ba730a8730000,0x7800508000,0x80229c48e891d12,0x3a24d44ffa9e90c3,0x7800b0000f00020,0x1840002c012,0x222000401400c57e,0x88eb11d604ac5a51,0x3504438421110210,0x8424184640888109,0x210846319022084,0x2608c240884108cc,0x1190221b0640a064,0xa02622108881084,0x2120c21110212042,0x108c6320441084c1,0x1848110821198232,0x44360c8140c8140,0x49cc6318c65613f5,0x1948310c63252656,0x146e2906218ce3b8,0xea32906224665272,0x6229062252919911,0x522291914840b180,0x8001005a0005a0,0xa480060001604016,0xa5000c2042009,0x200900101020260,0x242609826004213b]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x2108424090c2cc,0x44130c2159821090,0x22bc422b4d83085c,0x12042330461192b4,0x8d0670a08454c91a,0x5261418610af0080,0x2000000080208000,0x2000000784200,0x5e009482cd110a1,0x75456288a2e9ccfa,0x21c0000020000000,0x8000001e10800178,0x2520b1422e8bf51,0x24a228ba73a48730,0x140008,0xaf123a247448e893,0x513fea7a42940000,0xf000410000100,0x456891d123a24744,0x9a89ff53d21720f0,0x160001e00040000,0x30800058024444,0x8028018afd11d,0x623ac0c58b4a26a0,0x8870000200800000,0x4100000000010800,0x8200002908424,0x33e856d016a1bf62,0x2ee4dc4250842388,0x2adc842368fa11c2,0x9dce723887332872,0x12b4a5cc455cc0d2]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x1a000000,0x120001208ae00005,0x800000002dc4a040,0x84000841150000,0xa0a1330266048,0x8421210210948118,0x444084810842618c,0x61090212185988c8,0x11042330c611b061,0x4108a990a4093800,0x404200004,0x104000004010400,0x50009485d505ca,0x1174493488545854,0x4244212102109481,0x888109021084c31,0x8c212042430b1119,0x240846618c23605,0x422a6429023a210,0x4213002108b5108,0x583184210842115e,0x2008022dc420b907,0x8000000610000000,0x210010000400004,0x178088a3a88a3b4,0x57d110f5115a5295,0x443800008000480,0x82008b5123a2,0x5d44ff893513fea7,0xa42d000078000480,0x30000b000000840,0x610006400500,0x222afa22bad14f44,0x43b4456944d41122]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x1088d800020084,0x2ec000104e000840,0x80000002180001,0x4200012008,0x400052008424e02,0x111b010002008020,0x801300020080200,0x802008024804325e,0x2000400000b0840,0x2c01008000ac01,0x2853c488884c1098,0x2108c23705615382,0x1094637052444424,0x4442318dc1498a18,0x8461305061a82370,0x5e3304898a780040,0x800000000000b2,0x8000008000000b08,0x20000508000000,0x6e0842a084210,0x9861190220842108,0x4a3190220842118c,0x44199e108dc320c8,0x110c632222229101,0x2710840108425084,0x6400441084200042,0x1840100400a0109,0x1110842008421084,0x2108c211b8014842,0x80010802100400,0xc812222130421084,0x611b82909131084a,0x31b8290842128c6e,0xb42118d04191351,0x4d431b82f298c12c]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x14230448e895,0xb136a28844f9e137,0x7d0001000000900,0x900009049440002c,0x24020005f8940,0x21001010010408,0x240200028004c01,0x4cc0a2884242042,0x1184222042408421,0x30c6320441084c11,0x8481110211982320,0x4436050424a640a0,0x2442108426004212,0x42160c232002208,0x421005e108401084,0x8bf10035c4244,0x44244442108dc11b,0x82f084244782108c,0x63705e4444244442,0x318dc1484230982b,0x222644446e0bc644,0x45615e0100400080,0x105e000802,0x80210040101207,0xac2402c001000000,0x4200004900402000,0x2900421401084810,0x842120c232044417,0x6212042108c63204,0x410848e08c240888,0x108dc31902218c28,0x20c81404d8424090,0x2322623384410902,0x1084c318c2108486,0x8c2408882f44233,0x4611b02820c210e]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x146,0x140c19f84770ad,0xddadae327c26f87f,0xc230421084232c02,0x10842119291e0c21,0x84211842108c031,0x8023343200000000,0xc000040108cb1,0x22e24f449e893513,0xfea7a42d00a008c9,0x123a24744c189b51,0x3e6a7a41e0441084,0x2108462984222042,0x1304a338c2209021,0x7046718c240846e0,0x8c2318c231cc210e,0xc00,0x40008462891712,0x7a24f45bc89ff53d,0x2186000000018000,0x800108c3122e24f,0x449e8a4913fea854,0x2bcc031842318c67,0x604230923308c608,0x94611929118c60aa]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x421084c008,0x4216040108420084,0x6100421000236c40,0xaa10842108c2100,0x43be040100420004,0x6c88010e21084210,0x8469984206d6510b,0x67a8c210842328c,0x2108c5188c236046,0xbc6a6107d0000002,0x950084cf891d1306,0x217c4da8a2ba556d,0x9b000005004cf89,0x1d130623544da8b2,0x9565210ea000c234,0xc515893d130626d4,0x4f9a9e907d000009,0x2800133e24744c18,0x8d1136a27cd4f984,0x8800000012000400,0x267c48e898310,0xb626d4515a9370af]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x8421084c110446,0x2666118566084211,0xa2220906c1842108,0x8221982308c95a46,0x6140d248d2914186,0x10a0084200802108,0x42308c2108423180,0x60081f4000000000,0x8010006100,0x4b2895b10d224d44,0x718961326e19a210,0x84237c020084248f,0x61084210846c180,0x2387001055000000,0xa000c237c4b089,0x3d127a24d44f9a9e,0x909b000000280030,0x8dd122e2d8457e8a,0x49142aa854258000,0x24002800133e247,0x44c18863137e253d,0x4b684d8000048005,0x267c48e891d10,0xc226fc4a7a96d09b]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x2,0xc00020005a020580,0xb0240b0800,0x6c8004128000,0x56002c01223810,0x822600000005a00,0x4a0a18010100000,0x3840031c5800,0x5000802624,0x6248d79109000000,0x20005a0005a1788,0x80000006b8000019,0xa2c0000000028000,0x809891880248d79,0x1181084210982209,0x86118566084211aa,0x2120d83084211046,0x608c232569199c28,0x19234a450618424e,0x2108461185660842,0x11be2118a6c18421,0x3042330461192b48,0xcc2831433246bc8a,0xc30844c42108c21,0x598210846e884619,0xb061084c108cc118,0x464ad231418a1992,0x35e45061ca610898,0x8421084c1104c308,0x566084211922120d,0x830842108cc11846,0x4ad2330a0648d291,0x4186108c08421084,0xc308566084211a62,0x11966c1842108466,0x8c2325691985032,0x46bc8a0cbc4c2113]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0xa,0x5080610142000c20,0x840c33f85d7093a,0x46dfe1ebc26f853c,0x30c18c184ac61461,0x615848ccfc185842,0x80230b09198c2c63,0x76e318323064075,0x8042108488804212,0x4211d2210042c18,0x4640842118421004,0x7586400005004748,0x91d123a260c4da89,0xf353d21042108421,0x2040108425004210,0x8421005010802028,0x42320028604011ce,0x1b80108421200210,0x8421004260842304,0x400084210818308c,0x800a061004738801,0xe001084000842000,0x4031002029405446,0xa5d5493a969c29ea,0x4dd48b8690000802,0xc000010048048080,0x5800000db04804,0x1280004004042002,0x810000120105000,0x2c0809981200414f]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x84010842608,0x21090011042c184,0x6400440084210000,0x108d110040008401,0x47c88021c09001,0x2002000004004800,0x184000002100020,0x900e2c3c47788eb,0x127e5633ecfa2080,0x901400099f1,0x23a260c47b89b513,0xfea7fc26c4200882,0x1098200bc2120022,0x858308c80088010,0x8420000211ee2008,0x42008023d44010e0,0x120080012ca247,0x44c18885136a28ad,0x49b8488840108f10,0x842c18c01104210,0x4232540008023cc,0x4154000000100000,0x1802008f112c2247,0x44c189f3126a67a4,0x2bc0000040000060,0x8023bc48b891d14,0x2a28545249a150aa]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x842108021098210,0xb0a1190017842108,0x2f0846e88401084,0x2100ca009011003d,0x4120024004000008,0x6100000084,0x80240b960f11d,0xe23ac49f8a0a82a0,0x87f9812300c01004,0x6008400080010100,0x5582a47548ea927c,0x2d2a50547f86e084,0x2008021004001840,0x1480201917323a64,0x74c939969528263f,0x4334488884c10994,0x1084610acc11de21,0x946370524456f10,0x911108c637052628,0x621184c141864ac4,0x6e0bc66091315e17,0x42e084217382308,0x52e0842128c6e0a5,0xc5bc42108c637052,0xe286211846e0a067,0x85ee1b82f098800,0x200002f0046,0x4f4c9e988b322e65,0xa54a0995f0af0480,0x900100000200240,0xc200000108001,0x4807117e63fcc7,0xd87df24985615104]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x8080100000005,0x8002614000240000,0x7080000000,0x1004a0fa1084213,0x25944210918119,0x10842008464880,0x210802005c800400,0x160000005965100,0x798080003d046c0,0xa3b4c001d60003d2,0x8c000347080402,0xdc00114a01005144,0x2008426080210902,0x10b0611900110421,0x800108d51000210,0x40120a200758842,0x108401084c108585,0x8c800bc21084010,0x8df1080010842019,0x4237002404400ff0,0x4800900100000200,0x184000002100,0x200902e583c4778,0x8eb127e282a0a821,0xfe21084010802000,0x4200a40100cb0991,0xd3306649cc9aa941,0x3206190244442608,0x4ca0842308dc1598,0x23c442128c6e0a48,0x8ade212222118c6e,0xa421184c148864a,0xc46e0bc660913159]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x803000001,0x484200000100,0x1200902c611aaa17,0x5424e85051141d3f,0x50444c4210842108,0x888a0e6119022084,0x244442118c640bc2,0x1084611911110441,0x192931902222291a,0x2261108a42ac2b22,0x1088810842120c23,0x2044408481084244,0x4c6320441084c118,0x4811082119823204,0x4360c8140c81404e,0xc421110210842418,0x4222042408421222,0x63190220842608c2,0x40884108cc119022,0x1b0640a0640a0262,0xa078c051947f8040,0x318d8c18c8529c05,0x114a3080a0080210,0x15e5080210730842,0x1090300802130421,0x60c2322201104210,0x401080010802008,0x1a4210842600421,0x6046400421004232,0x44010840008bf100,0x2bc000100000000f,0x80000000b000001,0x140000007cc000aa]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0xd00,0x1004823600120,0xa488000580001004,0xf512800042008,0x82040120100014,0x26008266051444,0x10902108c2320442,0x84810842e18c640,0x8821084611902208,0x46608c8110d83205,0x642d6640ac262220,0x8481084610884109,0x21085c318c81104,0x2108c232044108cc,0x1190221b02b216b3,0x205011d058000000,0x12c0012c928800,0x2d000200260160,0x12000075894000,0x2b004012238118,0x1210212042118461,0x1102109825090640,0x88210848898c6409,0x21191111846c185,0x6424a6108e890810,0x902108c211102109,0x8250906409021084,0x8898c64090211911,0x11846c0ac8494c21,0x1310842109822098,0x610acc108423a442,0x41b0610842119823,0x8c95a466140c91a,0x52614186108e8000,0x1000002400,0x1000100000000000,0x108020c3]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x8424204,0x8108c23204440882,0x40842130c6320441,0x1044130483484811,0x821198232044360,0xc8141092990280aa,0x200800080000,0x584200040000,0x56009488850baa10,0xd4492c45d2f8543d,0x44212105c8902118,0x4640888554441204,0x2109863190220882,0x2090c43448340481,0x8cc1190221b0640,0xa0842cc81405a084,0x2125672115210843,0xee49ca1042494322,0x92839884b181722,0x1090812042308c81,0x1102209021084c31,0x8c8110441104c120,0xd21204420846608c,0x8110d832050424a6,0x40a02a8000340000,0x401200012092880,0x580001004000f9,0x1280004200202002,0x810048040005000,0x9802099814510848,0x4242240846119022,0x211b110481084261,0x8c64088220882431,0x15120d0120423304,0x640886c190282149,0x3205016810842109,0xc45444111899984,0x61598210847b8882,0x41b0610842208866,0x8c232569199c281,0xa491a522830c2154]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x2108461088,0x8109021084c318c2,0x1084c118481110a4,0x8846608c23605042,0x2a6107d090212102,0x4094810848108426,0x18c6110421304612,0x4440846608c811b,0x2820c8108208424,0x2042308444084810,0x842618c610842608,0xc240846608c23605,0x422a61078000086,0x8000009010000b00,0x903c0901011280,0x42002021050c04,0x10200902c0902028,0x4c0584cc25e294,0x2109081084240906,0x1088810902108488,0x98c6408821098230,0x90222115108cc119,0x22184640a025842,0x1115210905548c21,0x8929092b2de8a10,0x9050c8c222b28214,0x983201b821090810,0x8461190222042408,0x42130c6320441104,0x2608c240884108cc,0x1190221b0640a064,0xa02582108481204,0x611902208421084c,0x318c811042208483,0x8c840846608c811,0xd8320563205011d]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x200802,0x2411b0098001,0x40100401004012,0x4020980200040000,0x908400024010080,0xac010050042150,0x42118c6444441084,0x210903518c815842,0x108c6270cc808821,0x198632056360c888,0xaca4404b042108c2,0x30888109021084c3,0x18c21084c1184811,0x10211982308d830a,0x8454c20fa108484,0x842308c81110212,0x421098631902208,0x8213046120442084,0x6608c8110d832050,0x3205012c378c6514,0xc6328c452226218c,0x632947fa8c94a906,0xf18d8328c4530c45,0x246a619483592f55,0x7184bf088e2ca420,0x5780000000002021,0x10400000020,0x80000a021290ada0,0x9b422e85068b0a8a,0xa087f8842a084231,0x8864444410842108,0xfd518c815842108c,0x6225e664044108cc,0x31902b1b09599111,0x594880a000802008,0x200905544c01000,0x108000080208000,0x1000003c210000b0,0x4020002b0040113]) = true := by decide +kernel
theorem c400 : R 400 6 (p64 [0x2122221222,0x210846e08dc17842,0x1223c1084630bc88,0x88488884631b8290,0x84613056444c8888,0xdc178c888ac2a821,0x902108424184640,0x88843c4210842318,0xc811050208423084,0x420846e1844818c6,0x40a0640a02582108,0x8810842120c21110,0x46884810842318c8,0x1104213046120442,0x846e18c8110c632,0x50320501310001a,0x20090002020,0x16000040100041,0x44a0001080080800,0x8204012010001400,0x2600826604d85210,0x9021094632222208,0x421085c319293205,0xe10842518c811042,0x3304640ac88aab8c,0x191115948b09d800,0x404200000,0x2080000004100001,0x40425215b413a845,0xd0a0d161515410ff]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c200) (appendSafe (cs c208) (cs c216))) (appendSafe (cs c224) (appendSafe (cs c232) (cs c240)))) (appendSafe (appendSafe (cs c248) (appendSafe (cs c256) (cs c264))) (appendSafe (appendSafe (cs c272) (cs c280)) (appendSafe (cs c288) (cs c296))))) (appendSafe (appendSafe (appendSafe (cs c304) (appendSafe (cs c312) (cs c320))) (appendSafe (cs c328) (appendSafe (cs c336) (cs c344)))) (appendSafe (appendSafe (cs c352) (appendSafe (cs c360) (cs c368))) (appendSafe (appendSafe (cs c376) (cs c384)) (appendSafe (cs c392) (cs c400)))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk book p11u2d3 p11u2d4 406 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem c0 : R 0 8 (p64 [0x802000000,0x80b001010010,0xd02b06810c35b040,0x6920001a4c9a78,0xd244a000108020,0x8080d2412040001,0x400266a08099819d,0x401000000000160,0x310349002f6920b,0x4400349d02b0401a,0x34905b4e741e833,0x1c373534b001a480,0xb69c983c0693a1,0x280003496920692d,0x240581a4880d2416,0x580d240d244d240,0x266a0b099ae1b193,0xcb49052d24138250,0x460840f81d036064,0xbb2f692055a4b31,0x692d25a4b9b6daf5,0x5a4b63026d35a4b4,0x9022d25a4b4970ef,0x4da4b3569ad25a4b,0x496d602db1b4900e,0xd25a4b35006d359a,0xb632471084210848,0x1204266a611a8280,0x84cd4421204cd442,0x66b86c761084cd59,0xa899a890cfc4dccd,0x41699ab6d1704810,0x8cd2446a09a4b3f6,0x96241a8e6762d335,0x6dacfdb9b3f3504d,0x259a80f244d4350d,0x4006ea0db7506db4,0x869a4ea1a69202f4,0xd2404b3572bad6b5,0xad51b6ea9aa35776,0x347630244d9b0c34,0xe761a86a0cc7506d,0xad6e0d260e774d27,0x4d274d2403b73697,0xa6dbad36d6dba6da,0xdb402eb5ad6a8db5,0xb0d1abb5ba3836b6,0x32ba86a1a6f30677,0xa836dd4197c35073,0xba6db06bfa69200d,0xa4c197b35d36d6db,0xa6dba6f3ad36da69,0xb6d1abe9bcd1abe9,0xbcd1abea9419da32,0x8ca328c65ec65ec6,0xaf46399a335a31b9,0xb4b65ecd400d2946,0xaed5d97d1c1b2fa3,0x416aee8e9465ed5d,0xb0b2fa32fa387180]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x10692114,0x10043410410d36d0,0x43106b6db4100020,0x401a0021a66200,0x4054000160000405,0x8000362500008400,0x6820020810048040,0x5000980809981d,0xa233166ef548cdc8,0xcc5a09198b3177a4,0x66ed1d98bab77a46,0x6e420432119891a0,0x920407ac67a42101,0xa90920620650cb48,0x4800d2308cc64443,0x3b231a58ec834080,0x21a082080340802d,0xa6ca0241988a8080,0x3408034080340802,0xda6ca02401e821a1,0x5010002c000080f0,0xbc4a000108020,0x208100480400202,0x8004c0584cc1026a,0x1a07f0d434d9600f,0x690d41cee9a4e9ce,0xc1b8e9a482d66ad2,0xf5ad36d6dba6dba6,0xdb4d36dd365d365d,0x69b6d1b6ea8d5f4e,0xa68d5dad8d40ac21,0x335108424099467a,0x215310b084e54421,0x20481080b9b06a09,0xa58842a5054150d8,0x6b66a0b540762e09,0x211b423505a67fa,0x696d7c4c351ccec5,0xaa039332f67e6a0b,0x442c000000d02000,0x802001a1000d26,0xc00009269e02000d,0x244a0001ad034020,0x80d241a06812d35f,0x120cc41a06b40dc,0x545361048040005a,0x99a8082a6077ed,0x6693685a1606b0b3,0x9d72b685a0e75b6c,0x1b6d99bb95b39d83,0x4983416930692045,0x9ab5584210639d69,0x6c72ac732e545d01,0x40000000001004,0x1a48800d020026,0x998809066e0d01a4,0x881982000349042c,0x200800349144100,0xd25a481a480820,0x349048040004cd40,0x266a02099ac411fa]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x28ca3,0x28c6af466ec69ed5,0xe13b2f632f6057a3,0x35a3350ab466ecd4,0x29b4d72acbd94a51,0x9bd1a7b2f6af465f,0x465ee35d8b2f6df4,0x6dacbdc5bb175746,0xdad5d97d07d010d0,0x802001a158,0x34900004934f0,0x1000692250340841,0xce83408009a66208,0x40288340840278a8,0xa69600035a068041,0x1b0824020002d00,0x4d140415303f20d0,0x2008682682002699,0x8809066e0d02026b,0x608021a068000008,0x24021801010000b,0x200800027128,0x4200800820401,0x2010001400260082,0x66075c00d021a034,0x90008d25a0808006,0x84cd4000401a0400,0x10040001289400,0x35a0680410340d0,0x340969af80906620,0xd009a0962a034090,0x8000b4015004153,0x3da0d0200d02008,0x69b2834080a80800,0x86800010048331,0x20200016000040,0x1000046250000841,0x9982002081004804,0x5000980209981,0xad0000d240085804,0x134d0400d080004,0x1a0034009202008,0x2113bf0001a06,0x81ad03402081a04b,0x4d7c04000540025a,0x6be0269a08340d68,0x238a8f8db08a8020,0xa8f8c8281a0401a0,0x4004d3310120cdc1,0xa040540400000010,0xb00802001010000b,0x20080001f128,0x4200800820401,0x2010001400260082,0x6606b00003490000,0x86998801a100008,0x20080d020000,0x1d1600006b40d020,0xd0342068120101a,0x680016802a0200d,0x342a0342a33f19e]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x99a,0x89826304c1304c13,0x30c6b6d5c4c331a3,0xb671118cc4426098,0x260a821098665e23,0x2044606310996884,0x2161464083088426,0x302f88c261902231,0x988846628c81131c,0xf10a090240842209,0xdc88421335308ccb,0x441844d250cf44cd,0x50cec48120541335,0xc373538ccd5ccf44,0xd250cc44d244cd45,0x410a82c34d5199a8,0x9a48882692266acd,0x42e899a99b9899a8,0x84666aa332d13493,0x60ccd44d259a8013,0x33513632cb65ed1d,0x97b4765ed1dc6b61,0x68ed85a3b8d6c2d1,0xc2fb2f69acbda6bc,0x372ad85a685d6c2d,0x1d97b2f6c2e35adb,0x6165ed8597b61762,0xea5b3b6165ed5dc6,0xba565ed5dc6b6165,0xed85b7b6171a48e8,0x421a7a19da114435,0x765e8733b4331433,0xd43994238cd5b9b4,0x7733b4331434f437,0x9a357a35765ee1e8,0xd5dccedc7f28e6ae,0xcbdcced0cc597b5b,0x65ed5e8db597b57a,0x36f2111084cd44c1,0x8481228cec42a18,0x4213042120481082,0xd9b06a0a0210a941,0x504830a828305c12,0x4235046a0b4665e,0x241997b3f3505a35,0x5a1b4034904010d,0x3408009a6820241,0x98821a6ca0861ad8,0x200040100401a000,0x9a68202001015000,0x5800010040002c8,0x940002100ae08008,0x2040120100014002,0x6008266081842108,0x5144541442109861,0x182d882c899a899a,0xa19d884266b467a2,0xc3735199ab99e89a,0x4899a899a8842670,0x465199a89a4899a8,0x99a899ab350aa66e,0x6266a21199a88ccd,0x44d24c2333513632,0x5204010000100580,0x1004002020021a,0x68100134d040483,0x3104b4db410135b0,0x40100349839d0000,0x4934f01000692250,0x2008021004004839,0x31300d2412010001,0x400266a02099822c]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x52e38b14b8e2c54,0x1704cb45c571aa87,0x9170dc68ae0c52e3,0x5f17382971c58b82,0x13042508dc14b81c,0xc521704210946370,0x521305c1585c3785,0xc308c6370503705e,0x3705021213351704,0xca36f132de3b5150,0x5c5355170cc68ae0,0xc56633b1504c14a8,0xde44cb58ee44ca0a,0x82629aa8986632f7,0x562b30388a4265a2,0x1347109463305613,0x4c1404c3784c308,0xc671982819828198,0x28134b356503bb1a,0x1d18d558cbdaeb03,0xad1e9b1ccd19a86f,0x66ac6aae65ed5d8c,0xce8d5e8d5e8d5e8d,0x5d97b87a35765f46,0x5ecbdc6b2f6af46d,0xacbdabd1b6b2f6af,0x471a3f527a726bf2,0x6bede60db6ccefce,0x1e4d7dcf3eccee52,0xe726bf26bf0b071,0xf387939b7da52717,0xdbe939100d72f4,0x9afb24d7d9263066,0xc4c170421484ee44,0x268ecd437884a119,0xa28836899af1c18a,0x5c716266a2e29aa9,0x9a6999ab45706269,0x3c6be29099a899ad,0x42518ccd44d244c,0xd59a869133513351,0x3353784cd4c2318c,0xcd44d259a8033335,0x13493335134d2aea,0x328c6af46bec716d,0x5e71d18d858cbd81,0xae8cd434d1afb350,0xcecd58d85a6b2f63,0x2f71b465ecbd97ba,0xba36d65edc68e0d9,0x7b7165ee368db5ab,0xb2fa32fa0f289024,0x88869e24219d890,0x240a824199789064,0x399d888866224090,0x2221a78908772240,0x902a090665e24190,0xe676222031888240,0x842118c640882208,0x8260906f09021198,0x232044360c8140c8,0x14097508434f453d,0x422886aecbd0e676,0x80ca872686d28471,0x9ab9a6b9b4a1c9a1,0xa7a1a7d1aba1b4b2,0xf81286d3ca39abd1,0xcced0cc597b5b736,0x9a36d7369a3a91de]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x268e24084,0x2232d6622d084213,0x19a89bc08c213226,0x6acd44b888869e24,0x99ae1b9a9c67099,0xa888266a21099c32,0x8c2133523931104c,0xd59a88f134933356,0x9a21199aa8c2360c,0x2692cd403999ae19,0xa93551946519eb04,0xab57127466ec662d,0x5dd1b2f632f6091a,0x335a36966a23e8cd,0xd9a88d69ae5597b2,0x8e5e8cf68cde8d3d,0x97b57a32fa32f71a,0xec59eb2f6df46dad,0x5c02b2f6f2ec5d5b,0x2f71f46dad5d97d0,0x9b59e88b67acedc1,0x88910edbd9db6f67,0x6215b4b6972e20db,0xabcf6decedcbb3d6,0xdf1259eb6f67ae35,0xd5b6f6ae015b7c0d,0x176120481110d3c4,0x8433b12048170483,0x3848321ccec44433,0x1120481110d3c484,0x3b91204817048338,0x48321ccec44407f1,0x104810842318c811,0x441104c120de120,0x423304640886c190,0x2819028128a10869,0xe877284710d5dc87,0x33b4081434f43694,0x238cd5cd35cced0e,0x4d0d3d0d068d5d0d,0xa597c094369e51cd,0x5e8e6768726cbdad,0xb9b4d1b6b9b4d1d4,0x8ec02409025204a4,0xd7c120401204bcd7,0xc049331534b04800,0x9024090240002409,0x920fe2e0000900,0x240208c00020,0x48041024024850,0xb0241b83ac2409,0x210882408421335,0x308c811048433d11,0x10d3d41f448321cc,0xf444433711048120,0x42118c6408822088,0x266a266a6f099a88,0x4669a232044318cc,0xd44d24ccd44ccc81,0xd08434f434f42388,0x6aee4390cc50d3d0,0x1ed08e335739c843,0x4f434fa357a34165,0xee2dcdbd0cdda7d1,0xcbdc1a1c8662cbd,0xa2b2fa36d65f41b2]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x260982108,0x42133517043059a8,0xbf308c217a2a099a,0x8a8266acd42ab3f7,0x87872a665e260a82,0x1504cd44cd68e0cc,0xd3706150421704cd,0x4ccd446119a6b3f3,0x34d1349334d67ed1,0x44d259a80930895d,0xd3d0d3d0842382e,0xc5cb9ce40b7434f4,0x34f66ad5d9ab936a,0xad0dcf3dce3d0cc5,0xd5d0cd5c1b3569a,0x2cdce433de335706,0x77390d35a2b4d66a,0x25a6b551e2318c6,0x319a69a46934d716,0xa32997998a30b531,0x8c669a6919a6b4d1,0x66cfdb9b146318d2,0x3494cd4ca65e666a,0xa33bf786efd4cbcc,0xcd5a68b153553335,0x77f677ed2d4cbfce,0x2cccd5a68af33356,0x9aa77ea65e6a1428,0x982608421084c170,0x48633b308c2b0a82,0x609146ae260b9466,0xe24319899d889821,0x84cd45c1228cf4d,0x83324210b8241982,0x308cd1d9f99c2819,0xccfda28a0c686611,0x88869e2221a78,0x90815a240a82429a,0xa890670902420444,0x34f148421090a118,0x44409f1104810842,0x318c21208d3c4412,0x1822c523238211b8,0x6308c630a0642903,0xe424090242055890,0x86f224090a435b15,0x22419c2221988902,0x408886822421b389,0x24091c535b120ce,0x1110274441204210,0x9863184241198888,0x24304a8906430423,0x30c611b06140c852,0x8ed0840a7732295,0xd9d086b628d0e40,0xa1439343994238cd,0x44db9a5b9086aed0,0x5d1a1a0d1abb5712,0x686aee6aee379473,0x576c2e432f6b6ea3,0x6d73576b6d5c7808,0x4233168242408cc5,0xcdbc84209f233168,0x2ef48468248104eb,0x99e908466e42484c,0xa104662483311222,0x1492821afa19c17a]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0xa328,0xca31abb2f632f60f,0x5a335a33519b466e,0xcd45fb4d72acbd94,0xa519bd1a7b2f6af4,0x65f465ee35d8b2f7,0x1b46dacbdc5bb181,0x346dad5d97d06f8c,0xc318c6332f348d26,0x5ee2d9fb18a33197,0x8e3318c61966919c,0xa67ea65e672aa318,0xc691a4aa194cbcd4,0x5194d85dfa9979a8,0xa6c26a2bcefda5a9,0x97f9c59a8cbc799a,0x8cbddf994cbcd4a0,0xf124e318c6319979,0x906732f6dea3198c,0xbcc6318649906729,0x9fa8ca65e6618c64,0x190a65e65194cbcd,0x4536177ea6aa6a29,0x979a8ae3bf6966a3,0x2f35197b415194cb,0xcd41f81335130541,0x304ca3571305ca33,0x71218ced9fbb1130,0x4260a8210982e090,0xc676665e23319788,0x4210c717048360cc,0x1584217048330466,0xa0668ecfccc733b,0x140ce67ed1450619,0x82811a8efb42d01d,0xb601b06bf601ae56,0xd0b0eb80e9b42c39,0xe0d7ec395838ed01,0xc301b231602f45b8,0xb56ab08420c0d706,0x5f72ac72aed4664,0x4c130421084266a2,0x2088cd5a7984610e,0x11504cd444a33711,0x19ab4f30df130ccb,0xc4c1318213351104,0x8344130842110443,0x34d1184669b104ce,0x134934a20b4d1349,0x66a6110b89826084,0x21099a886eb351b6,0x22088cd5c9984610,0xd91504cd59fbc3c3,0x95332f130421335a,0x88266a6c184266a,0x266a22088666a230,0x8cd359fb73334d13,0x4966a02cd267edcc,0x4d259a984484cd46,0xbb351aa34c68b351,0x9ecc466ba3196d84,0x648c718acd59ab73,0x186d8da6b6f66acd,0x59ab35662cd5a6b6,0x369acd59ab3569a1,0xa5b1b4d66ad35b9b,0x35017145a6b73205]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x6a1a86,0xa1a6630663a836da,0x435073ba693a6630,0x663a6924159ab4bd,0x6b4db5b6e9b6e9a0,0xd34db74d7f4cc75a,0xa36dd51abe998d1a,0xbb5b1a7132821085,0x411044a34f330461,0x40421099a888241b,0x610a8260a826308,0x1889466e26308099,0x97e1ca99978a0c1f,0xe21088221a82308c,0xcbd9f99c2d1a4cfd,0xa28b543088184ca0,0xfd1305413044a337,0x1118d3ccec44c332,0xf1304ca084213044,0x1118d3cc230acc1d,0x62108435444120d8,0x3084211044330461,0x19a3b3f338503499,0xfb451418610fd884,0x263042a0882251a7,0x984614283a45410a,0x821f6210d3110483,0x3bf3084211044332,0xf11842a0a941f222,0x519b889469e665ef,0x8dad99978b546da6,0x65ef8cce168d27c6,0xcbc5aa18445c2a09,0x82a09822519b888c,0x69e665e261997898,0x21098c109822088c,0x69e611856108421a,0x2220906c18421088,0x221982308cd1d9f9,0x9c281a4cfda38a0c,0x30876c5413054130,0xccbc4c332f159803,0x454130541304ca08,0x9468222319899978,0x98665e2b30738842,0x10dd11042ecd8308,0x426088221982308c,0xd1d9f99c281a4cfd,0xca8a0c3088328ca3,0x197b197b07bd19ad,0x19a8dba34166a2e5,0xa6b9565eca51abd1,0xa0d1a0b2f6af465f,0x465ee35d8b2f71b4,0x6dacbdbcbb181346,0xdad5d97d06d05413,0x5413054130ccbc4,0xc332f15980345413,0x54130541304ca33,0x7332f130ccbc5660,0xe51084219e220860,0x9b06108422088660,0x8c2334767e670a06,0x933f72a2830c2206]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x842209dc88424,0x9021219a913308c,0xc11111104cd44212,0x4cd45c11b06609a,0x4888220a8cd5ab89,0xcd59e899ab35162,0x266a678626e62409,0x2e08ccd44660a0c,0xfdb9b3f68a666ae6,0x7a269346dacfda6b,0x3f3335134966a03c,0xcdcc4dccb5448120,0x4212048108c23204,0x41210e4c481205c1,0x30ce130481210e64,0x4210a86319127322,0x409026090668e240,0x846608c8110d8320,0x50320501b210a826,0x6a210a8220914682,0x669a2334d1405413,0x4210885888241b0,0x610a82a0a82451a0,0x889466e24519e999,0x78a828302b884220,0x886a08c2332f67e6,0x70b46933f68a2d50,0xc22201504c1504c1,0x504c332f130cc65e,0x2108421305c1218c,0xecc233056610f108,0x422122e0906c1982,0xb0842e0906608cc1,0x40cd1d9f998e6762,0x819ccfda28a0c330,0x501f4034904010d0,0x3408021a6da08025,0xa6be024198e1ad82,0x401005a043c1a,0x1004804833115,0x802c0000041c1,0x20104a0401001202,0x602000024020a001,0x33024638416210a8,0x260842150441128d,0x3cc230a021084cd4,0x441228cf4d834850,0x1505415054a10d11,0x28cdc48a33d332fc,0x35b141821088221a,0x82308ccbd9f99c2d,0x1bccfda28b543335,0x110d084210885888,0x488421319ab57308,0xcdac441c4cd44cd5,0xcc442c3735199ab,0x99e89a4899a899a8,0x842608ca33351349,0x1335133533731335,0x108ccd44666a2692,0x6c09a4b3520a666a,0x26c647c240902109,0x2408421335308c8,0x11048433d1210cec,0x4812054133553553,0x38c8733b1110cc44,0x8433d1204810b823,0x38c6408886822409,0x266a266a66aa266,0xa211b8232044318c,0xcd44d24ccd44e259]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x26fe73602799b8,0x3c0f01a4d8160781,0x6058188195339078,0x40109ab31000998,0x1a4809880978000b,0x12d2562252001232,0x33101004011447cc,0x80008d8000b48460,0x41c6c8c500802,0x6400106d00944d82,0x4090210882208421,0x12766a494c230891,0x8902461b9a9c669a,0x2f2198888266a210,0x99c328c269222088,0x266acd42a8886929,0xb18bc4108ccd4461,0x1b06134966a054cc,0xd444208421a7a1a7,0xa11c6121731c8662,0x869e80a684519ab4,0xd7390cc50d3d0d3e,0x8d5e8e4d97b8b736,0xf4331663ca39c1d1,0xc865ed1597d015b4,0xd6df41bdc63143f0,0xee68be19fe1b9b3f,0xc33f7610cfe43e08,0xfe1a4e1b9c41882c,0xff0cff0d8d9fbb0c,0xd59fb73c36367f43,0xf0d259fb7378630f,0xdcd9fbc3c37367e,0xe692e2f086e6cf59,0xfc41882cd71105d1,0x50cfdb9e1e1b3f6,0x7ed159fb2f67ecd5,0x9fb7367edcdb9813,0x67edcd9fb7367edc,0xdcced9fb73e37939,0x8110441204810842,0x10996b3523a61184,0x46c4866a14c48234,0xf11044133566a464,0x44c3731335351024,0x9186e6a7199ab99,0xd89026084cb78669,0xaa3504cd44233351,0x1846c184d259a811,0x308918c6338ce31b,0x6538c8538c8348c,0xe318c665ea65ecb5,0x4e320d2348cd34ce,0xc3c33394ef379321,0xcd5cc65335329c64,0x29c6433f67ea7199,0xab889a9c666aa761,0xb9a9ce6ce6e71b69,0x1389024088869e29,0x219d890822e240b8,0x2419c24190e67622,0x219889021110d3c4,0x812042120ce11902,0x2208a88824084211,0x8c64088220882609,0x6f090211b823204,0x4318c8140c81408b,0x448433b120484090,0x240982429aa89064,0x399d888866221204,0x8120481084833846,0x4088822a21204210,0x8c89084216a25090,0x640888662211bc23,0x2044c18c811111f2]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x84810902100,0x440088211842332d,0xbc2100421084c1,0x424004410b0611,0x9001100210840000,0x421a220084200802,0x3e200c2084c1090,0x2120421151109a18,0x846108cdac020622,0x1204240840110427,0x722108543084665a,0x112d1098011042c,0x28464005e0084210,0x1086e884c0084,0x210806508cc00817,0x880454265acd5b38,0x84c6084ca14f132d,0x108c233056601913,0x2da0982a0982251c,0x98996b2828a82618,0xa08986e32f6ba2b3,0x9588938882128c6,0x60a4220996884631,0xb8280882219a1898,0x668e23705e3304cc,0xc9ac4c12054108a6,0x89a18846119b588a,0x5899ad0908888732,0x24099ae1b9a9a599,0x9ab9ab8bcc6e2220,0x99a8842a50ca332d,0x134911044133566a,0x36c5466ad0ccdcc4,0xcd45413353335119,0x968ac669b86c6666,0xacbdae89a4b3505a,0x666a26c65a2cd4a4,0xb28d5d9428ec6874,0x6145632f6bac286c,0xd492b1a1d19ab636,0x9acbdaeb35673472,0x6c23b4632f69acbd,0xcbd19cd1a1d1c9b6,0x36874136cbc37b4d,0x65ed768e6d97b396,0xc6d7489cc265a610,0xd2318c50442308c,0x4a4c6700d23199fa,0x8ca708c83299788c,0x8018c6308c2000c6,0x1966060c0908c4fc,0x46118461189e9846,0x2f8118ccb442276,0x3c26308c8318ccbc,0x4665a633846418cc,0xfd46538464194e11,0x902318c611842118,0xc324c2308cee4c61,0x18461182d9846272,0x6118431021335109,0x210844108421330,0x2108481084277221,0x986119968848109,0x2160c2320022084,0x210802108431c461,0x840100416440195]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x240902221a7,0x8908676240902e09,0x6709064399d8888,0x662240902221a789,0x8772240902e0906,0x709064399d88882b,0xe2209021084cb4c6,0x3204411044130483,0x4048108cc1190221,0xb0640a0640a04b88,0x421a7a269a11c435,0x7721cced05850d3d,0xda508e335732e69,0xae6768726869e869,0xf46ae86aecbe04a1,0xb4f10e6ae8733b43,0x3165ed6dcd5e8db5,0xcda68ea478c12935,0xf048129024090200,0x9025e6be024998a9,0xad82400481204812,0x1204804915f17,0x480005a42300,0x800120124cc440,0x9000090082800581,0x20dc1e61099a8044,0x108ae8b02119b580,0x5e10902008821098,0x20089a8848008821,0x60c2320022004210,0x800008435c401084,0x10040a44018c109,0x21200220044108a,0xd8842608c2119968,0x5e1090210802208,0x4260802266212002,0x20858308c8008801,0x8420000210d5100,0x4210040102710070,0x8421204211042150,0xc233002120022084,0x810902160c232002,0x2004210842000021,0x10b1004210842a18,0x4011591080200812,0x8803122120424084,0x21084cd446108ccb,0x4421088213040113,0x11090212042c1846,0x4004410842100421,0x88488c210802008,0x118802f821004410,0x84215040112f1090,0x110424084240845,0x5e8b984640044008,0x4210842000020104,0x22aa210d31004610,0x4211533284665a0,0x13491004084401d5]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x8cdd9b91,0xa09084b101ab8846,0x6e466e4216f23312,0x4885b50cec84258b,0x591c466e42488da1,0x12221c59196f0552,0x8ca328c6af466ec6,0x9ed5df0b2f632f61,0x6ba335a335233466,0xecd429b4d72acbd9,0x4a519bd1a7b2f6af,0x465f465ee35d8b2f,0x6df46dacbdc5bb17,0x56cbdc7d1b6b5765,0xf420a10844434f12,0x424204241846408,0x882ce22090212102,0x118c640882209022,0x902a0906f090212,0x105a442a19c63204,0x4108ce332d320443,0x18c8168c81687684,0x812044434f1490ce,0xc4841691205c120c,0xe120c8733b1110cc,0x4481088869e24090,0x810848308c811105,0x944412042108c632,0x441104413048378,0x48108cc11902218c,0x640a0640a045a021,0x1988080210042331,0x100423310108cc4,0x10010cd1c0400080,0x20080210b3800401,0x859400209000008,0x210001080001004,0x2331040020100020,0x900048101205e433,0x110886c481204212,0x48108c232044111,0xd5c4443311704cd,0x4ce130c873571110,0xdc444120484084c3,0x18c8110441104cd4,0x4833431204233846,0x408868826409a499,0x26ba3f202119b80,0x8466e02008021004,0x1016010cd140401,0x8cc404000802008,0x200002090001004,0x480412004000802,0x10001080000e1008,0x400048008439863,0x1a46718c63394653,0x8c8538c8348ce338,0xc63294cbd4e3214e,0x320d2378c37ccec5,0x8ce53bce2cc8733d,0x3194d5548539aab8,0x33214e32220a94e3,0x163538c0cd4ec363,0x539ccecdce37923d]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x21,0x19b8084662020080,0x2119880802008260,0x802008021004010,0x4b371010cd2c040,0x10040108d9404010,0x401202600800100,0x2c210000b0040,0x20002b004a1f5237,0x1662ef480f484662,0x4306466243024617,0xf211cd91b891b2b6,0x523652371839d6ca,0x407ad2e8091cd908,0x5b484912d256868a,0x424073918413b282,0x38c18d2c7b90e2d,0x867acf508a319eb,0x55638b4219da11c2,0x52e73905f508a0e3,0xa32f733d721a0b3d,0x77bc439c3a1ccf50,0xcbda2ba85ec5f042,0x1204812048108c23,0x20441210e644210a,0x8631912732220882,0x20a8241997890240,0x902e09946ae6719b,0x8888666211a8232,0x44360c8168c8168,0x72042120481104c1,0x84265b46ae61199,0x68a024099a888266,0xa210982328ccb450,0x1510cf454433d120,0x48332f538d4733d1,0x410cc44411054a10,0xd150ccbc4cd44235,0x4665a2b1b06a0b5,0x406e666a2d12f888,0x869e2221a789082f,0x2240b82419c24190,0xe67624088869e220,0x9081084241846111,0x5bc441104c1115e,0x120c840842118c64,0x90211b82308c630,0xac610ee09082ee22,0x21a789086d224090,0x2419ca8906708880,0x6a22219888889a62,0x4090240902470ce5,0x44833844416d1104,0x4130445404832102,0x1084cb4c63204810,0x8ccb44611b06158c,0x2227417543434173,0x4210e550e4171434,0x143316357439972b,0x250e65ce65b4a11,0xc66a475cd55ce650,0xe678c7399696e434,0x772ae639d73951a4]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x1210,0xcf44240908676242,0xcc8842419c2321c,0xcec44121021210d3,0xc421090a10902408,0x42118c6408824090,0x26090668e240846e,0x8c8110c63205032,0x501dc1210cf4481,0x902409086762408,0xccbc464399e88824,0x902421a08902409,0x1c1214d6c4812048,0x10842618c6408824,0x9026090668e2408,0x46608c8110d83205,0x320502000108cdc,0x420080202c0219c,0x20004233d010042,0x3310100401000010,0x4800080200800480,0x2408040108cdc040,0x1012040cb9951204,0x800003bc02010001,0x480210f882c0b021,0xa040160120cdf0d6,0xc160020080200d00,0x241ce824024198,0x8a80002c00000090,0xc98940002101da0,0x4a0d7c041020000,0x24020a001604cc70,0x7740423370108cdc,0x423310100421910,0x1012010480100423,0x370100420080202c,0x219c0200840108d,0x404010040480412,0x40008000002100,0xb0040200029004,0x21fa2337662f5484,0x6824662431e634c5,0x924466283124233d,0x66e4234166242408,0x10dc4210b7909226,0x68410901d646104f,0xc8880e646706688c,0xc598bbd2119891a0,0x9204662c6de42108,0xcc59890902331710,0x8466e424898a1042,0x408791846632221a,0xf919c15e2108d05a,0x908cdf44682cbc8,0x423312167210861e,0x44bd0c21084683a1,0xd24a11a0c88867a4,0x968c2a19ed294154]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x3,0x70c665ee6ea668e6,0x3295c532f331ccf4,0xd23395318c6282a5,0x29c6696a68e661a4,0x6919979997ab4a6b,0x6a779bc990cbccf9,0x8caa194e3514d1cc,0xc533f538d4532f35,0x30d6cd4534773673,0x53866c96848433d1,0x204840844434f120,0x42109a598c640888,0x2fa2221a78908676,0x2420d08902e09067,0x19c64399d8888662,0x2209021084665a63,0x2044110441395138,0xde33842370464088,0x6319c2696a709c4a,0xa8421a7b6984e867,0x68471067dc8733b4,0x33167aef50d3d0ce,0xd08e13f739cced0c,0xc50d3d0d3e8d5d0c,0xf597b87433d733b7,0x1fc439c1a1cced0c,0xc597b45733da03b7,0x33da36f219133510,0x88cd5c9898210902,0x451ab8b82a1b1433,0x50a17b1104e5442,0x120481089e9b0660,0xa0220882a50ce891,0x467a2a0a86d61ad8,0x902408483504660a,0x665ecfda29a8e67,0xa2d501c99a2b3f35,0x5a67ed6c5a28494,0xa4d3e4d7e52f40cd,0xf9afc998f21269f2,0x6bf29789df9afc99,0x8f1d269f269fa1e3,0xa6dfc676e3e8dbdc,0xdbfd2e33b9331e38,0x7951abe81cd1a2b5,0x56dfa6de3ce6319c,0xe6ea6718ca329c64,0x399d9906718c6332,0xf5294e3214e320c8,0x320ccbcce550ce32,0x1cee4c6532f329c6,0x429c64299fa9c6a2,0x9c6a29c6a29c6a0e,0x70902409021110d3,0xc481084241846408,0x8866e2221a789086,0x9e240902e0906709,0x64399d888866222,0x908676210846319,0x1267622088220982,0x41bc240846e08c81,0x10c6320503205023,0x31084466ae4c4c10,0x8481228d5c5c150c,0x233050a3651104c1,0x848120422726c19,0x828088220a946ae2,0x4319d8a824519e9b,0x42a0b82408483504,0x660a0665e241a8e6,0x7a2d51b69997b3f3,0x51ccec5a3505a270]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x108,0x396838a865e6fd0e,0x3728352868283928,0x470a6947734b7210,0xd050d068d5d0d059,0x7b7943a941a9687c,0xa383bd1c865ed6dd,0x407eea0d18902409,0x2419978906439ae,0x8842420e38846119,0x2220d3890240842,0x130c632044120481,0x3048334712042330,0x4640886c19028190,0x280d20842420e289,0x2420c23204441a5,0x1104812042409021,0x50c6320441104823,0x411208d044841c31,0x50483684810a8670,0x8c873671105c150c,0xe3361321cd9c4443,0x6d33e33205a3205a,0x22b1204812107044,0x44331332f120c873,0x571110dc44212048,0x1210611902208824,0x842130c63204411,0x441304834048108,0xcc1190221b0640a0,0x640a038e665a6332,0xf69a6fccd1cc6521,0x96a997998cbcd199,0x9799ca98c63145c2,0x94e334b535b330d2,0x368ccbcccbd5a521,0xad8a3532ff379321,0x979bd31954529c6a,0x29a39a8a67ed854c,0xbcd4532f3530d6f5,0x54d453477367352,0x86ecabcc6339c6e4,0xce31946321c6ccce,0x338c631997a94a71,0x90a71906719c665e,0x6729b099c6439a19,0x8ca65e6538c8538c,0x8533f538d4538d45,0x38d4538d41ca1210,0x6dc4812106d44843,0x57121486b6d5c481,0x902409086862408,0xccbc46438d989024,0x842130c63204412,0x481304833471204,0x23304640886c1902,0x8190280f490d8b9b,0x6ba46e24352ccc86,0xbdb2b5d23716966b,0x60ac152387210d59,0xd490d390d291868,0xc842171212452ca1,0xa1a290901ee46105,0xca080eb0634b1cf]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x1210da44,0x81110d5c4444d312,0x1075c4812382419a,0xd8906439ae88886e,0x2242042420ea8902,0x1184640888086220,0x9021084c318c8110,0x441104c120cd1c48,0x108cc1190221b064,0xa0640a047e21204,0x81210d3c48119a68,0x8c87369110441204,0x81204210a8631902,0x2088220a8241b424,0x90240b82419c240,0x8883a6211a823204,0x4360c8168c816872,0xc48433d120481204,0x812048a090665e24,0x190e6ce21090867a,0x2408461190222198,0x890240842130c632,0x441204813048334,0x7120423304640886,0xc19028190280f588,0x42421b48902120c2,0x3204443411104812,0x4240902150c6320,0x44110441208d0448,0x41d1150483684810,0x8ce1190220b82a19,0xc66c26439b388886,0xda67c6640b4640b4,0x40c2421b48902409,0x2221a0888866224,0x7048332f120c8736,0x71110dc442120481,0x2102308c81104412,0x421098631902208,0x822098241a024084,0x6608c8110d832050,0x3205020912102409,0x21199688c811044,0x12105cc4210a946a,0xe631912732220888,0x6822421cc890240b,0x82630a499c669664,0x39b3888839e22088,0x2a090665e2408466,0x6a232044360c8168,0xc81688c848435711,0x10d0c4841cd1214d,0x6c48321cd7444437,0x112102420e589021,0x1846408883562209,0x21084c318c81104,0x41104c120cd1c481,0x8cc1190221b0640,0xa0640a03fa212048,0x41c71204669a2321,0xcd74441204812048,0x10842a18c6408824,0x902a090665e2409,0x240a82419978902,0x2201e8846a08c811,0xd83205a3205a1cd]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x1204812042,0x209021084c418464,0x882221a7888869e,0x240902e099a99c67,0x190e676222198888,0x240842e08c632044,0x1104413351335378,0x4cd4423335119022,0x18c666a2692666a2,0x6c64664211a79084,0x23312331941b6a20,0x4239d2108cc48cc6,0x4d251c2124d7dc5e,0x9b6ea9a68326be46,0x632221bc934d974d,0xb68cf74cc68cb467,0xc4812048120ccbc4,0x8338444331120481,0x110d044443311204,0x81238665e2419c22,0x20c1888240842130,0xc6308441104c110d,0x21204440846608c2,0x360c281843c2841d,0x5434f434f67b09d0,0xda51441b565edd50,0xe6ea8662869e8676,0x8470a894f7347721,0xd3d0d3e8d5d0d05,0x97b79433d4331677,0xc439b7a1c865ed6d,0xd4082ea0f7084222,0x1a78902121024090,0x86d22120c2320444,0x1811104812042409,0x2118c6408822090,0x469e2411a7890867,0xa2a0906f0902120c,0xe1190e676220b82a,0x19c67190e6762221,0xa099f19902d1902d,0x12c199698d269af4,0xccd1cc631997a948,0x65aa7190cbdb4a9a,0x3998cbcbf999799c,0xa98c63614a719ca6,0xb6661a46f1997999,0x7aaca435b152a65f,0xe6f26432f67a632a,0x8a538c853473514c,0xfd97a9979a8a65e6,0xa61a5e99c9a8a68e,0xe6766a50ed96e008,0x47ae0200840108dc,0x404311a5b7101004,0x100423310100401,0x4c0100401004010,0x401004909802000,0x400000b0840002c0,0x1008000ac01286f4,0x42409024084665a2,0x320441104810842a,0x18c640882221a089,0x8732240902e098c,0x2926719a5990e6ce,0x2220ec888220a824,0x1b4240846a08c811,0xd83205a3205a1f6]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x370c,0x6939c599c6318cd6,0xd4a429c6429c6438,0xc49a46718c63294e,0x538c8538c8348d23,0x3b13355c594d554e,0xf38b321ccf4c6532,0xd329ccb43c990a71,0x90cfd4a71a8a6aa6,0x6b786ab86aaa7399,0xd9b9c6f24de22090,0x869e2420ef884241,0x9c2321ccf4441104,0x8120421084631902,0x2088220a8241bc24,0x842120c21110774,0x4237046408863190,0x2d1902d0d9090240,0x9021104810842418,0x4640882221a78908,0x676240902e090670,0x9064399d888866e2,0x221a789021084631,0x902221a088822098,0x241bc240846e08c8,0x110c6320503204e2,0x1310902409086ae2,0x2090868224084812,0xcd3446439cc8882,0x4090220902108543,0x18c811048433d121,0xcf448120ccbc483,0x21ccf44443311104,0x41228d0448368481,0x8d41190221b0640,0xb48096640b44c646,0x6e466e4662cc48cc,0x48cde0d948cc5cdb,0xc8cdc843ba466246,0x6246824910e9a19e,0x908466e4248aca10,0x42402b9184663222,0x1af919c1a5120481,0x2042221a78902108,0x48308c8111061c44,0x434f1110d3c48416,0x91205c1157338ce3,0x21ccec4443371104,0x812102108c632044,0x1104410fb120de12,0x423384640886319,0x20926409eb922a1,0x869eda613a19da1,0x1c41d1721cced0cf,0x50d3d0d3d08e1557,0x39c8662869e869f4,0x682867acbdc3a1e9,0xb99db8fe21ce0d0e,0x676865ed15ccf68e,0xa36f1d71084466ae,0x4c4c12048a35710b,0x8265a2a184660a14,0x30a220982408ab8a,0x82108a999df99828,0x91467a24519e888,0x220a941f22a1b42a,0x90241997be371a8,0xe67a2d21a08b8233,0x2f11982819f1b5b3,0x505aa0473505a298]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x33,0x45319a398c6c195e,0x3595c318d8536157,0x9b0b873514d1f863,0x1b0a579b09a8a328,0xca65e6828d8f51bc,0x9bd8d1999b7b6c74,0x5b1d016c6d0db9b,0x856c6d75b1b5d1fc,0x108421084230b861,0x84210848328c210,0x842c28c212046118,0x46e61a2d1f68b585,0xa2d3968f4d5a2d27,0x6e6dada2b6b16c12,0x486357109822099,0x6884260996b0a499,0x9688ccb4561204cd,0x44ca1e7132d433b1,0x2048332f538cc733,0xd159814444133510,0x84c1335328ccb456,0x11044131840c4c63,0x433404d2c4c130cc,0x119968ac668f8696,0x6634767228302799,0xa58a05b6cb596949,0x631b3b198b2d76ac,0x65ad1dcbb2d68eed,0x596b71633561e565,0xad0d8cb5a3b4568e,0xce5969e363416399,0x63197b4565ee0d96,0xb876331633168ed9,0x68eada3b67634776,0xac6e2cbdd5b1d592,0xd119b9198908cc48,0xcc48cdc84910eca1,0xc5908cdc8cc48cc5,0x989198919bc9bcd8,0x28a19ed99d919891,0xc990926928411989,0x198c07f91a1b1e79,0x198c8886be46707c,0x444434f1110d3c5c,0x120ce120c8733b11,0x10cdc484088869e2,0x40842120c2320444,0x18f1104810842318,0xc8110441484c120d,0xe12042370c640886,0x319028190280f588,0x42221a7890240902,0x40902120c2320444,0x18d1104812048120,0x48108c6320441208,0xd3c48234f1208d3c,0x48933d1504837848,0x1704833848321cce,0xc44433117054338c,0xe321ccec44434131,0x8c8168c81689c508,0x434f3bed0d0ee508,0xe20ebb90e6768322,0x664c5a1a7a0bca11,0xc2b6e7399da19ca1,0xa7a0f0d07ea1a1b2,0xf686815bca383cb9,0xcced0ccd97b45733,0x9a04d7339a3331fe]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x1004,0x20200080f,0x16000005180404,0x8cdc04010160784,0xcb4c800010008000,0xa0612a8ded9ab91,0xa36ba343a433a407,0x6c2e246d00020004,0x3c0100000,0x800000a10,0x10007a40011ed,0x13391339139f13b9,0x13511407538914e5,0x294a67eac29b0e15,0x84288a533fc61585,0x32fc215ec2b0d855,0x85610a2619fb3fd2,0x99fa19f9318e6196,0xe2d21dbdb73722dc,0xda1bc36a2dce03b7,0x36a6dcdb58f48842,0x10842150c2308421,0x842c2a421098230,0x8c2108da119968b1,0x832054adbdb4d722,0xd36b3b4d8eed3603,0xb736a6d36958be08,0x4211846178421084,0x265a61184cb44210,0xb0a308f4884665aa,0x308d868be30accb5,0x9bb473d6d1d99b59,0x6eed1da8b47666e5,0x5a9b476663540000,0x1e900000d0800,0x10000034a6c2600,0x100000a61800100,0x168c25339702cd,0x59cb3573ecd42eb3,0x57a2cd603b637123,0x18210b8210844110,0xca69661084210882,0x4614610842208981,0x18422219b891867e,0x690b1cf345776d15,0xf8b45686d1dedb45,0x666d6dbeb4566636,0x63345318d802bc0,0x128c6318c6360c05,0x7806b28ca0288230,0x80a1000014800537,0xd533953395339534,0x3c35153335333171]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x401200,0x11a3f20018000024,0xd0340000c204812,0x680000800d02467,0x9968a801504d1db,0xdb35722cd5a1b356,0xd6cd5b5b356a6d1d,0xa88dc80000780030,0x2c0f02c0018,0x1f50024001842,0x65a0108409084cb5,0x87dd8ccdacb77637,0xd6333635368ed445,0x9400000003ea0023,0x4cec003000090340,0x3080006800018400,0x8020084ce5c0b35,0x672cd5cfb350d2cd,0x5b5b35712d35e88b,0x982409000004800d,0x60024090200d0,0x3c0919c240240078,0xf00ce100120004,0x10042e381e339e3,0x39e06766adaf8e25,0xcf7c6241e003c000,0x1e0480030800078,0x12000c20001e0480,0x10b408024001858,0xf6996b7b65ace596,0xb3969ad0d96b5d65,0xae15a6b5d18a318d,0x265e6318c665ea32,0x9c6432f3e26632f3,0x19a398c6333fc29c,0x63daa65e6618c665,0xecbcf5994665ea71,0x90cbd9e9996c8c65,0x32fc29c6429a39a8,0xcfda2b2d53473519,0x79f3532f3514d1dc,0xced4cbdccf49e804,0x2337010040100401,0x4b008260080000,0x8400000010400008,0x210000b0040,0x20002b004a41f143,0x33437743b9435164,0x3d696d746a004010,0x401004b3370104c,0x100001080000041,0x200000084000,0x2c01008000ac0129,0x7bd0ccd0e4514f5,0xe1590f5a5b5d18a]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x1005,0x810058d673b50581,0x680200000c000000,0x4000610000008020,0x848635963f77359,0x63436333635d7385,0x15200200b401a019,0xc000010058006000,0x6100100004004010,0x401013010100424,0x51bdb9c8d03bd199,0xd199d1a9b9c28b28,0x340b0200b19c0b00,0xb400030000f000,0xcb40030816000161,0x2c20084861fd633,0x3739163436333635,0xd7385157002c0048,0x340000c00000,0x1968012000061,0xfa80023f6,0x26722672273e2772,0x26d6271266a229e0,0xf69b88016d000c00,0x6003da0201a020,0x1c032d0381a33808,0x30900000061,0x2039beb99cb99,0xcb99cb47686ccda9,0xb9a88cb69c7a34d9,0x50c65ae8391ad6b4,0xe433dd6b5a7235a7,0x6999b7b6eace5bab,0x390ded0daeb5d6ea,0xe144b40000000d00,0x8024cfc0000000,0x681e0699fe01a00,0xf024200812130,0x1a133f67ee67ed56,0x8ab7b66ae459ab43,0x66b01d9ab5366ada,0xde1b511c20000000,0x1a0594000000d03,0x44519c0000008020,0x2008026035a3f223,0x394e539aab7b66ae,0x459ab4366adad9ab,0x5d66ad75aab85190]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x8466,0xe02008020080202c,0x209802000021000,0x410000200000,0x840002c01008000,0xac0129081d0ce50d,0xdd0ee50f7d927da5,0xb531a30100401004,0x580413004000042,0x10400008000,0x210000b0040200,0x2b004a420543394,0x37743b943df649f6,0x96d4c5e8c6318c65,0x61ada8ca41886319,0xa2995851b8a41886,0x33e37c6a32906233,0xf329aa988a43556b,0xe6233f332d67ecb4,0xd6696e05a5b910fa,0xd0da5b51786df5a5,0xb5369680c8100401,0x8000004100,0x40100401010078c,0xe120040008000042,0x2080000a401,0x90e050ce50ce501,0xed0f7d9ab7d73891,0x8e94a4d7e50b3b5f,0x49d694a1cf49c884,0xbd264992632d79ee,0xede7b770f2d0dd5b,0x7d666d4de7b3912c,0xe738e2dc1f28c3fe,0xcb78d559c6bee0f9,0xc76b43f6cb78d55c,0xd15c1f1afd0fbf19,0x6f1c1b2fe383e379,0x716cbf8cbd97b457,0x74402d15c1b2d70,0xed15c1b556de3de0,0xb59b282c0802c0b4,0x1604016359ced41,0x605a000400001800,0x8000c2000001,0x401090c6b2c7ee,0xe6b2c686c666c6a6,0xe7be3280b59b282c,0x802c0b401604016,0x3381600016800003,0xf000cb400308,0x1600016102c20084,0x861ff6333737763b,0x96333635d7351199]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x401000,0x10c800004b4de4,0x4001004010045361,0x310000001e008c00,0x340d080000b4012,0x99cb7b66ace59ab3,0x966a23d9ab5166ad,0xadb1b891ba010040,0x42e000016d21,0x510004010040101a,0x83310794d84c8000,0x10002d200a860001,0xa068400005a0094c,0xe5bdb35672cd59cb,0x3511acd5a8b356d6,0xd8dc48f680802008,0x4426020240209002,0x84010040000020,0x8000000000840000,0x410000148021219,0xca1dda19ca045a1a,0x8b199b9a98c21084,0x2588cdd969084212,0x4441e82109241684,0x4888716465bc6768,0x459db39672ddd9db,0x51666ccde7b53143,0x100401004233701,0x41300401004010,0x4220f0100401242,0x6008000000058420,0x2080000ac012,0x90ccd0ccd0e45022,0x50d458ccda5b531b,0x82108441a4230842,0x1092d20943452120,0x46cac24a086cb063,0x4b666dedacb916ae,0x21dabb856aeccdd4,0xb5d1480100400000,0x416000016d209100,0x4010040114d84c8,0x10002d2150c00,0x340d080000b4012,0x99cb7b66ace59ab3,0x966a20d9ab5166ad,0xadb1b891c410844e,0x84210b82e091c40,0xe610a5c10b821084,0x2e090651b8290842,0xa085c120c2e0a441,0x2386a08dc148ccfc,0xdc168ce5345371cc,0xec5ee3793705a1cc]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x211b880003,0x11a5800001080000,0xc40000400000b084,0x20004b21b00002b,0x84a422943594391,0x4431446563596970,0xc45f404000802008,0x200000000000010,0x1080400080200000,0x10c4010001084a45,0x87452344f340a343,0x85a4f36c33cc5700,0x3c00004000000,0x580044600014200,0x10c80489c4c,0xe44ce44ce4506c4d,0x44506d506c4b0100,0x200043c89416002,0xc001a0006bc88412,0x30812058000,0x42043cde412000,0xd040b42a37b66ace,0x68ce68d76826e8e1,0x5a6b5d1a60000401,0x44600001ed221,0x1000406800000160,0x8c02008020080d4,0x19883ca6c2640000,0xd034ae0000168025,0x3396f6cd5c8b356d,0x6cd44bb356a2cd5b,0x5b637123ee000000,0x2009605816100000,0x4012c87412058,0x400000402190010b,0x89409008000ac013,0x2dc1058e310fb199,0xb59722c6a2c87ac6,0x66e55a98db008020,0x80210040104c010,0x401004010887404,0x100490082600800,0x58420000020,0x80000ac012910f50,0xccd0e4502550d458,0xccda5b531b721084,0x43642308421092d2,0x154345212046cac2,0x4a086cb0634b666d,0xedacb916ae24dabb,0x856aeccdd4b5d148]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x1304c108421,0x842466d8d189846,0x65a2f09b1d1b789c,0x2a09a2e1b9a9c665,0xad55cc8bcc66e210,0x8426c74c28ccb44d,0x244213631194d278,0x66c6dcc423335519,0x968ac6c19968ad86,0x6acd48f8000108cd,0xc040100400000218,0x20080000000084,0x2119b8080241098,0x80000043110000a,0x421090eed0ddd0cc,0xd02b50f6e8df5ccc,0xc69108434f6d2842,0x28845ad5508662cf,0x508676847113b9ce,0x4219ea28cf50fa11,0x4399ea1a7f28e706,0xe72197b4575117b9,0x9eb5567a32202008,0x2119b80846e2020,0x84010040124020a,0x8020080200000001,0x108040108cdc040,0x100483310104cb40,0x4000002080000a00,0x12910fd0e450ccd0,0x2ad0d4690f5b0b53,0x2150100020080200,0x8000004300800000,0x21008001004,0x21880200021,0x948a528a468a528,0x1528ae74b0ad8679,0x8ba808020000211b,0x8800001004313800,0x4200003100001,0x2c210080012,0xc8740000ac212908,0xb50d650e45126513,0x358d65a5c9919f01,0x4010042008020a,0x8020080200000001,0x108040108dc4040,0x100483650104cb40,0x4000002080000a00,0x12910fd0e450ccd0,0x29d0e168ccdb0b53,0x1c8210842125644a,0x868a4222b2120d94,0x8dc6842120466f42,0x4a086cba634b6b2e,0x4599b7b6ae295abb,0x856af0f5d4b5d168]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x842008,0x4212842320022084,0x21000230802019bd,0x99ac99ac99a19acf,0x9999a9ae991a8860,0x84cb442108021084,0x21084230846e0052,0x1080200040100cdf,0x4cce4cce4ce7ccd0,0xccd454d4cc8cc4d4,0x4cb44260842108c2,0x37052132f1084a31,0xb8290842128c6e0b,0x4211a08368c6e0bc,0xccdbdb63672d8dcf,0xb63686d75c2b636b,0xad8d188cd8a82609,0x9446e260a82629aa,0x8986432f67622319,0xb8994150421084c3,0x8c8110421084251,0x8c811042108c6220,0xccf0846e18c8110c,0x6332d1114880e40a,0x8260a8260a826199,0x7898665acbdb3888,0xc66e2a0982a0982a,0x982650ccbc4c332,0xd65ed9c446371108,0x4210919a8c640ac2,0x1084631106640423,0x30c640886c199688,0x8a4408668ca328c6,0x5ec65ed9d8dc68d2,0xe88d68d8d18b7369,0x6d6dccb1ced294a3,0x2f6c2db5c1b2f753,0x269465ed5db0b2f,0x6cf46cacbdadb2f6,0xcf46cad6dabb571d,0xa1084215042a0982,0x150c2320441084c6,0x5a2128c64088210a,0x82a084631106a784,0x2a199798c8110541,0x50ccbccc733d3219,0x7b3b16a8d9cc6330,0x4452343a62609821,0x84210848d4c2320,0x441504e1504d154d,0x2c4c321aab3b1118,0xcdc4213196884a31,0x90220842118c4419,0xa6f8423355319022,0x18c665a2229081d1]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x2c00,0x4000902c08000010,0x12f3790481a9000,0x308128024005800,0x1081e0484cbc1000,0x4080b40a37b66ac,0xe68ce688ee8d0e8e,0x15a6b5d1af121021,0x842120ccb446408,0x8212042108c63204,0x412048433b120481,0x704c6247338ce321,0xccec44424510848e,0x8c240888108dc11,0x902218c2d20c8168,0x7584812048424312,0x54120cd5448321c,0xcec4443371210240,0x8421090611902221,0x1f884810842318c8,0x1104212382309022,0x2042370464088630,0xa08320501d612048,0x1210cf4481204833,0x2f120c8733b1110c,0xc448120481204812,0x48e19978906439b,0x3888847a21204210,0x9863190220842430,0x461204440846608c,0x8110d81410640a04,0x1e842120a10865e8,0x7367403d421cca11,0xc66a8edcd2dce650,0xccd08a3576ae865e,0x86ae86dad5f94735,0x7a39b3a1b2b2f6b7,0x46dad5dcd5e8ea46,0xcc8cdc8cdc8cc48c,0xdc8cc48cde0d7c8c,0xc5cdbc8cdc8447e4,0x2331234124088f58,0xdbc84233721248e5,0x82120d7c8c23319,0x410d7e0ce0cf8982,0x40842108421319aa,0x3b308ccb448e44cd,0x68da4481204cd70d,0xcd4e332d733b1798,0xcc44266a21099c32,0x8ccb45ea3391084c,0xd59a88c266a2692c,0xd4423335119968ac,0x6c09a4b3520a666a,0x26c64bc210a82108,0x4261846408821084,0x2128c64088210846,0x22042378c8320443,0x18c815997bbb6aad,0xdd97b4365ef6d97b,0x7d6aad4d97a37199]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x93c0000000,0x2699b88000000006,0x8120094000004100,0x4802d030d8702,0x4619cb8166addd9a,0x8b166af459ac3d66,0xadadb9b531a10000,0xe00002008006840,0x1004000420,0x1001000d180020,0x8000a4004016338,0x5cc784d15c0b356e,0xecd457b357becd5b,0x5b356d6d15a98e08,0x16002c0903c0000,0x29000004bce2c1e,0x5a4000042048120,0x2c000840f024265,0xa0b000204056031c,0xb199d1bbb123b1a,0x1b1a8b476a635c00,0x8466e020080000,0x20800200800100,0x420100413004,0x490804000521,0x84877686ee84868,0x68687b74666e6a63,0x884219ea108a212,0x5b2f42198b3d4219,0xda11c492e7399da1,0x9ba114706865e867,0xa8682cf7947383a3,0x99da198b2f68b449,0xacf5ccf68dbc69c0,0x4010040104c01000,0x108000800010000,0x2c210000b004020,0x2b004a424b4333,0x4391434343856333,0x696d745700020004,0x2008015000000040,0x808400080000,0x900080400050009,0x486f687228482866,0x688674666d85a98a,0xb801e00080010000,0x80000000b000400,0xa1000000000124,0x9133913391339134,0x31351136b538912f]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x580404000025,0xb00000d080080080,0x200808035e6bea68,0xa668a08001000200,0xd0a8600000910400,0x5a00a8a666e059,0xab5966ad659a8bf6,0x6af7d9ab6b6c6e24,0x7c800000004b2000,0x12d35f100002000,0xa6c2600000078023,0x200002d004a67,0x2e059ab3966ae7d9,0xa85566af459ab6b6,0xc6e2462004000800,0x208002000000,0x4aa200000b00c,0x2400800480240800,0x148021212ba19ca1,0x9ca19ca1a8c1b836,0xe80a2e2005800200,0x400000200020000,0x400080000004aa00,0x2000000000091,0x8c00000200000109,0x99899989ac89ac88,0x5d89ef8999a9a98c,0xf02c020200001298,0x20020020080202,0xd79bca9b099a28,0x2000400080342a18,0x21a10000d0b4,0x1514ccdbdb356b2,0xcd5acb35172cd5c2,0xb356d6d8dc48f418,0xc6318ca336151948,0x310c63194a5190a4,0x18863614a3290622,0x8caf194831306e29,0x18b355702d55bbb5,0x5686d2defb7380ed,0x55a9b556d635c210,0x42108021090a000,0x40c080249e61005c,0x3251333333773351,0x341b340f67ed4cd0,0x3c44c42109021085,0x4308c21084210946,0x9084212142320421,0x1bc2320583190273,0x81737770b3757569,0xadadaab53756d162]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x3c0000004d32d4,0x26710000,0xf08c27762672273e,0x21a627a22672288f,0x11dc489480000000,0x8000000090140,0xa6d89c0899c899,0xc88688a6d89b5a9a,0x98720000000004b2,0x8000000000132,0x8000078400280000,0x230a238a2389ac,0x89cf886789e88a23,0xa9a98a0000000009,0x9400100002000a6c,0x26000000781a1180,0x1001e0785a00b8a,0x65f11dc0b356b2cd,0x5cfb3519acd5e8b3,0x56d6d8dc48c40002,0x1085c00058100420,0x8024c6010040126,0x133bb3339339f30c,0xb33d13447c353333,0x91135294a4bf2d55,0x85361c2b0a529f1b,0xe3c2b0a65f856b0a,0xc2b0a261f1be3d29,0xf1be3c61b0e31a67,0x2e05b9b776e630e6,0xdbd16e701db9b536,0xe6dac70800000000,0x4b60000004b3,0x8500000004000042,0x1092e899989ac89a,0xc89a88a0d8a07e20,0x2893801600080010,0x80000020000,0x400080000004b600,0x2000000000091,0x8c00000200002133,0x313331359135910c,0x11351137d53531a3]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x13b,0x8000061400000000,0x94a1279133313591,0x3591351141b141bc,0x405108002c000000,0x10000000000,0x13b800007800908,0x280000002309b,0xe899989ac89ac886,0xe89a88999a9a98ae,0x82c0040000275000,0x40000800694d84c0,0xf0342300020,0x3c0f0b401714cbd,0x99b7b66ad659ab59,0x66a36d9ab8566ada,0xdb1b89197000004e,0x6050000000000480,0x500026722776267,0x2273e21ae27a226d,0x6a7121de00000002,0x710001e008000000,0x2405000267227,0x762672267221aa27,0xa226d6a712210000,0x3c200000228,0x2020004,0xe044ce44e7c442c4,0xce44f44511d4d4c4,0x1c00000001000000,0x2c00014000000100,0x24de26722672273,0xe221227a226d6a71,0x21fa000000008000,0x99440001,0x497cc00000230002,0x3ea012936a6b672c,0xe59cb39672e7e6db,0xd181f03e07c05165]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x400,0x100000013a80,0x94c4a002c000ac0,0x132dc0b0d558a158,0xccdacb9164656333,0x643172b0c4520000,0x908000000005,0x81205840000004b2,0x104a0000015802,0x65b81638c506c666,0xd65bbb1a8b1beb19,0x9b956a62d2000000,0x484000000002c20,0x2650012d894,0x2b004cb702c,0x355628163336b2dd,0xd8d458df58ccdcab,0x531610001a058000,0x2009009066e2000,0x98c120104a,0x90800002402,0xa00133024639487,0xed65bbd13fd1a8d1,0xbed199b5b6a63360,0xd001a05800010048,0x3370020254000000,0x4010004c2250000,0x8009066e00104a01,0x40005000200b09,0x96e382e6290fdacb,0x77a0f3a351a333a3,0x7d6b6d4c78c00000,0xb000004a0e2c40,0x34000000f00460,0x80009860004000,0x5000954702cd5bb,0xd2c1d086d1a8d1b5,0xb617122da0000000,0x20000000,0x842127d133313591,0x3591351137d140f8,0x1f0143bc42108481,0x42109df8802108,0x2118023400f8c40,0x5184640049ecce04,0xcddcc37ccd44cdf4,0xccce20b5333d7156]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x68160000,0x802402419b88000,0x27104804128,0x1242000100480,0x41414266048c728f,0xddacb77a0fda4afa,0x37da3336b6d4c680,0x421519a898210854,0x17048a33d30850a0,0xa8260842126f1704,0x8360d41405415048,0xa19978a82d504217,0x4835046a0b4665e,0xcfcd4168ce67ed14,0x5aa2913505a1ee15,0x4c1504c1504c332,0xf130421084260b82,0x61842b3087884212,0x6d10906c1982b084,0x2119823305033476,0x7e660a0667ed1450,0x628f330501aca328,0xca3143d19bb140b2,0xf6302bb81a27da27,0x94d744ba95d28b95,0x65eca529465e7de8,0xcbe8cbcf5bb165f4,0x51acbdd8baba28b6,0x86cbe834e0000000,0x200000400000,0x1348012000825000,0x421084f,0xdc4d644d6443ec4d,0x444df44ccd99b891,0x590001a058000020,0x902020000000009,0x9c00209400000490,0x8000024014002660,0x58e523cb596ef451,0x346a346fb4666d6d,0xa98c08000d02c004,0x903c080800000,0x9a41000012133f0,0x9e000400004c77,0xe09004c009dfb4ba,0x4796b2dde83e68df,0x68d468ccd99b531a,0x3058160000005816,0x1000000040000004,0xee0025512800b000,0x2b004cb702c35562,0x8763336b2e458d45,0x8ccd8ccdcab53170]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x10b,0x8014802108421005,0x200a421084a11840,0x1080010240508c00,0x19be999c999c999c,0x999c99a1a9a89a41,0x8a68b8214996b5f1,0x484c1084a1184290,0xa82128c6a085a159,0x54f37914842534b3,0x1a8cbcc23095a169,0x99b7b69ace5a6b5d,0x69ace5a6b436c6e1,0x5a6b5d1cb3347318,0xc6360ca332f518c6,0xc32f328c831b0d6d,0x4a329065194cbcca,0x32b18c794ab02ded,0xb1b896c6ce5b1b43,0x6e6d45b1c076c6da,0xc678040100400000,0x80020080200809,0x3c2409a28080010,0x4842000001000,0x12002521bda1aca,0x1aca1a1a1c2b2d66,0x6d75ae8c583c0078,0xf02420000,0x3c0928c000000,0xf0242302441005c0,0xb86a32d6f6cb59c,0xb2d6734686cb5c2b,0x2d6bad75ae8c2008,0x200000000007840,0x10040100454a332,0x11800068,0x200002e004a65ae,0x596b3965ace59ab,0x4365ad4596b7d666,0xe2465400b0016003,0xc0003c0959c58bc0,0x34007880009860,0x78101180010,0x1e0785600b8a68a,0xc702c6facd5bbb08,0x1b1a8b199b4b6a63,0x4a02009666e00580,0xf00000585e00080,0x20200f119b808020,0x200f79c589064000,0x1a1180000244,0x100001580265aa63,0x81633366addd8405,0x8d458df5a5b531ed]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x21a7a10cf50,0x867a8e21b3b9b7a1,0xcdda7a10847196b,0x9ce676866e84510c,0xbd0e67a866fc439e,0x7a1cced0cc59dbbd,0x65ed15cced0cc5cc,0xef8d7c7040000000,0xb0004002c0100000,0x200000001600,0x93c000000a1084,0xa544ce44ddc4ee44,0xd444dac4daf0d4c5,0x6004000800100025,0x99b80ccb40020080,0x2008020080248041,0x32d0100000000908,0x4000002000024014,0xa437d43394391434,0x3435165adad99b53,0x1ba21084212cdc48,0xa4c8421092f37943,0x2f213446c2495907,0xe6cd85b0b336f6e6,0x5c8913686e65c2b9,0x96d6d75ae8ac8888,0x66e2208424084230,0x9a29842208824119,0xb890ab0902108463,0x191e10942308d834,0x844509ceedcce5d3,0xbdcd0da2bdb696df,0x5d20c68418b019f8,0x85868a656000c02c,0x2c2300b0006c384a,0xc2b001099f885811,0xb18533f8f2cfd99b,0x3f976efda1b3f666,0xcfda8b3f666cfe41,0x8d18056008400080,0x400804109a283021,0x9420084601b0600,0x9969a3c99ae9a5d9,0x9a19a3999aeb3f66,0x666ba28c01580210,0x8001008010082134,0x5060421284010858,0x300d83004cb4d1e4,0xcd74d2eccd0cd1cc,0xcd759fb33335d155]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x40002000000,0xf0004000,0xa64000284000040,0x129b133913391339,0x13391351136b5389,0x1350581205800b00,0xf000200340903c,0x9199782c0d00003,0x816b02c0132d100,0x200b40637b63396,0x6ace58ce584758e1,0x5a6b5d18c0100400,0x2000006840010,0x4010040401e3384,0x8010002001200902,0x2080000a401,0x90e050ce50ce501,0x4d0f7d9ab6b73891,0x98000000014c8000,0x4b4d7c400008002,0x9b098000001e008c,0x340d080000b40,0x1299cb8166ace59a,0xb9f66a4659abd166,0xadadb1b8919c0008,0x400000b0800,0x433800200000,0x4200000b084000,0xa401090e050ce514,0xcd0dad15ed8dadce,0x24558c6349c6318c,0x6728ca71906438c6,0x718c6329dc538c83,0x18c944d83394e321,0xccf4c8918ca65a65,0x38c8538c867ea538,0xca554e329753b0d5,0x54e733b539ccf479,0x4a108c6532d5181,0xe3181e1284a418c0,0x308c6c6046c29499,0x8c8529a5e21fe1c8,0xe1a1e1c2b3f66786,0xa7866786ba2ca421,0x1989084911b8a084,0x21092f21042408c2,0x4ac871e865bc676e,0xed9db7722ed0d9db,0x396cedf599b53141]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x199798cc,0xbcc6360ca32b8691,0x9979b0a332d418d8,0x528d4570d2519465,0x70d0c68d8e63cccd,0xbdb63672d8d9cb63,0x686dcdc2b63712d8,0xdb58d6294a67ea7d,0x5856142c200a2294,0xa508061014200040,0x10818673877787e3,0x8686cfda8e203e1a,0x9e1b589e294cfd4a,0xc36156142c200a22,0x94a10146101584be,0xa10144008021030a,0x770ce70ddf0ee672,0xb51c407c353c36b1,0x5b5294a67eac2858,0x65a05114a5299fa9,0x58c2858401443184,0x508001004210144,0xc333c333c391c343,0x67ed470ccf0d4f0d,0xac5f94a5299fab0a,0xc32d5114a67f8c29,0x97e14cbf0857b0ac,0x361561584289867e,0xcff4a67e867f6c63,0x9cc32dc59b0b8766,0x6dedb9b916e6d0de,0x1b856e6dadb9b536,0xe6dac8000290042e,0x84200a401484210,0x8421284610812008,0x1201842019be999c,0x999c999c999c99a1,0xa9a89a418a18a4c6,0xf2290b8215042128,0x4610a9a6f2292a9e,0x6f229084a332f332,0xd4084a318461184a,0xd0999b7b69ad75a6,0xb3969ace5a6b436c,0x6e15a6b5d1b71204,0x2108421184830848,0x1090210842318c21,0x946308c2308ca75,0x1f75277339753968,0xb4d5b1b6b736b144]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x902c0f00,0x160000001ac005a4,0x9024090200b02de,0x6f20900000184000,0x21000200b42637,0xb635d69ace58ce58,0xd0d8e15a6b5d1950,0x4000020000002,0xa300142000000259,0x3004a944ce44ce44,0xe7c506c4d44506d5,0x1443800b0000000,0x1a000000000002a3,0x3c004800100000,0x180000800108026f,0xa26722672273e224,0xe26d626a267122ba,0xb00100000a841a0,0x4800100129001a33,0x2f1001a0781a0004,0x20004cbc00f0242e,0xa82d0199b7b66ac,0xe59ab9f66a4959ab,0x6b66ae15a6b891b5,0xb0200200020,0x160101a00000d0,0x8c00001280980010,0x404010f379120cd,0x1c0080a00131546f,0x6cd5c8d090d1b5d1,0xc2d1b5b6171235e0,0x9024090012000000,0x800f024665e0902,0x52000c2000001080,0x1005a071bdf19cf,0x19cf19cb1a1f1c2b,0x4d6ba2b0a5299fca,0x35614a528403080a,0x1000200840c339c3,0xbbc3f1c34367ed47,0xdaf0d4f0dac43cc,0x665e631840318c63,0x18d8328c25700691,0x8421080200040537,0xd533953395339534,0x3c3515353536b13a]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x3c,0x7800d001290800,0x3c007812c28000,0x7800f02425001207,0x8101005c00b98a32,0xdb16cb59cb2d6734,0x686cb639b2d6bad7,0x5ae8cc0252716090,0x2526be09020090b8,0x902400480000252,0x10000000c2000001,0x800100480715af1,0xbdf19cf19cb1a1f1,0xc2b616ba30c2e49d,0xa885c9084acc4211,0xad210842518dc148,0x421094637052108c,0x681b828715899c63,0x705e68accda2b596,0x8ad64a2b4368ae15,0xaeb5d68accc6fc16,0x937904816935f048,0x1005816f3790481e,0x2c00000035a400,0x6100000084000,0x8028098d758ded97,0xb396339634363856,0x5ed746705c937910,0xb9210a82108c6108,0x42518dc14842108c,0x637052108c637050,0xe2ad33846e0bcd15,0xbeb45672d159c941,0x686d15a8b336a6d1,0x59c8d78000078000,0x800040008001,0x2000a10000000,0x1a008000000,0x98c020004eec4ce4,0x4e7c4abc44fc4d44,0x4dad4e2461404010,0x580000012f2ad,0x1000401004011528,0xcc80000007a42300,0x55601000017002,0x532d776cb59cb2d6,0x72aa5a1b2d6a2cb6,0xdc1b83636a02100,0x200040000004bcd,0xe446f00000101eb3,0x3702b860000007a4,0x1180002a7008c00,0xb8012996bbb65ac,0xe596b3927ad0d96b,0x5165adf599b531c9]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x3c007800d000,0x1000007800f0258,0x50000f001e0484a0,0x1e0404017002e6,0x28cb66eb2d672cb5,0x9cd1a1b2d8e6cb5a,0xeb5d6ba31c020080,0x211b880866960200,0x8401000008000000,0x48420000010000,0x15802521aca1fba1,0xaca1a1a1c2b2d666,0xd2dae8b700002000,0x400001000080,0x28c000000002000,0x1a002420000011,0x84dec4d644d64453,0x44ccc4e144ccd4d4,0xc58400f0004003c0,0x4000000000160,0xa300000013a80,0x4612bf13331,0x3591359134313851,0x36b538914e949c5d,0xbde971dafa526f36,0xf7a5ce7ade9739e9,0x32d871c7f9dab7b7,0x6accdcbb91292d0d,0xdab856bad7450810,0x4812f2bd048caec,0x1204a4e2c1290200,0x4000000308000,0x42000401201c67,0x3c9bbc673c672c68,0x7c70ad75ae8b982c,0x80200802d006802,0x56600001a0480030,0x8000781600042000,0x4007812170101301,0x46f6d65acd1acd0a,0x3d199d1c2b5d6ba3,0xc0f49bc8240b49a,0xf8240f02425720b0,0x3c005800b4000100,0xa84000184007800,0x10800102c265a062,0xb76333672ce58ce5,0x8d0d8e15aeb5d1ad]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x802000,0xb0000003c200080,0x203c466e026251a9,0x3c00004a0000,0x9a40200002e00586,0x5aeed96b3965ace4,0xabb4365ad4596b7d,0x666e246d400003c0,0x80004000800,0x1000028400000000,0xf0040000099c0,0x13bb1339139f12c,0x911551351136b538,0x9162048000024000,0x25e6f20010400480,0xf59c58012f030a7,0xf78009004a04,0x80000b02e01,0x96bbb65ace596b39,0x2a6d0d96b7d65ad4,0x599b891c80000400,0x3c000010100,0x40002000a3000,0xd0012,0x10000008c26f626b,0x226b222a2266626a,0x226faa6a62fe0078,0x7800200000001,0xe002c20000000000,0xb00005180000009d,0xc000000230963899,0x989ac89ac89dc89a,0x889b5a9c48bb0010,0x20005a0004a0d7,0xc1a00a800001a000,0x610000f00001080,0x100001004c051c0,0xb39673473f429f48,0x8f47a311da98be02,0x527160902520481e,0x4812f2c50485c04,0x812938b002520020,0x400000030800,0x42000401201c6,0x73cb1bc673c672c6,0x87c7bef5dc48da02,0xd26be0b03d204812,0x481e0484b0c1607,0x800b001680000100,0xa8c000184007800,0x10800102c265a062,0xc1637d672ce58e7d,0x94158d45aeb5d1bb]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x40,0x10000580000012f2,0xbd10004010040795,0x28cc80000007a423,0x4e6010000170,0xc2532d776cb59cb2,0xd672575a1b2d7b6c,0xb5b5b6b71236aa07,0x8c05194aec02018c,0x6c60c642b0d84062,0x2946101401000207,0xa1030eef0ce70c,0xe70d0d9fb51c36bc,0x353c2d7169010040,0x160000004bcb14,0x40010040101e529f,0x320000001e908c00,0x13880400005c309,0x4cb5ddb2d672cb59,0xc95b686cb5edb2d6,0xd6dadc48da824090,0x12002526f200481,0xe00b8004a4e2c009,0x308129000000,0x420400000800008,0x24038def8ce78ce,0x78df68d0f8d4599b,0x5319f00004000001,0x160014000,0x9640012d313391,0x339139f13b913d11,0x36b5389108108421,0x2c30080213042160,0xc232002208420080,0x21005e00802019dd,0x999c99cf99a199a8,0x99b5e1a9996a8a48,0x848109021084212d,0x3118421084213002,0x262212042160c232,0x220842100424da,0x2009a488401004b4,0x44014f1204810844,0x608421098b1d6098,0x422b2e044a950cf4,0x4812048c29d538cc,0xb5ccf45e43311094,0xd8842670ca332d17,0x842126f4f29ac461,0x22717882118fd88c,0xcb456360ccb44b3d,0x66acb3339136325c]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x10,0x8444084810902408,0x4830844408481210,0x2118c64088210902,0x4219e8a823090221,0x42419c232044433,0x117054338ccb5ccf,0x4c8733b1110d04c6,0x3205a3205a1f0210,0x8cc4842488dc5042,0x1084979082120461,0x256438f432de33b7,0x76cedbb969686ced,0xedb676faccda98a0,0x8902408422204210,0x848308444090240b,0x82419c24190e6762,0x2219b88481210211,0x8c6408821093e88c,0x240884108ce11902,0x218c640970990268,0xa384210842128464,0x8821090210b8633,0xc81104210942320,0x44108ce358c87365,0x1119fb3f3205642d,0xf737b73917343735,0xd68eccde1b5d735d,0x1b10000000004010,0x2596f8800002c0,0x101e00042000100,0x100010004b337010,0x120099688cd145c6,0x7f6131c0b1c89636,0x86c6a2c5bac6fad1,0xda98e08842270421,0x85c17048e2db308,0x52e085c1084ce194,0x6e0a4210a8217048,0xe33d30b829104217,0x4835046e0a4667e,0x6e0b46729a29b8e6,0x762f71bc9b82d0ee,0x8466e020080200,0x80202c0209802000,0x210000000410000,0x2000007842000160,0x80400056009485b,0x6866686ee877286a,0x2c666d2da98d4008,0x20080202c020980,0x2000021000000820,0x400000f084000,0x2c01008000ac0129,0xb650ccd0ddd134d,0xf7d8ccda5b5317f]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x40,0x108cdc0020004200,0x8000082400040100,0x40108cdc04010100,0x104cb40400000002,0xc210000010400005,0x600948702866686e,0xe82ee87bec666d2d,0xa98eb808466e0200,0x846e2020096010cd,0x2c04010002000010,0x90840000,0x200002b004a4359,0x43f7435944d343df,0x65accda5b5d19701,0x40108dc4002100,0x802080021000,0x2000010000058060,0x1000003c210002f0,0x4a42e7433343594,0x35943df65accdaab,0x5d19000080010802,0x4c000802008021,0x1b88080202002099,0x6808000000058420,0x2080000ac012,0x90ded0ccd0e4505d,0x50e158ccda5b531a,0x40108dc404334b01,0x40008000040000,0x242100000080,0xac01290d650fd,0xd0d650d0d0e1596b,0x33696d7456800200,0x40005e00000010c,0x100400000b0840,0x410000158025,0x21bda299a298a0b9,0xa1c2b298b4bad629,0xa0211b8800420000,0x1000420004000020,0xb00c02000007,0x8420005e009485ca,0x866686b286b2870a,0xcb599b556ba2d000,0x58160584000,0x2c0902c2000,0x2990008250000,0xac0132dc0b1c62,0xe363336b2ddd8d45,0x8ccd8ccdcab5317d]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x802,0x802008466e0202,0xc020000200000008,0x6220000000010800,0x4000052108486,0x66867286ee868687,0xb6c6fae6662f4869,0xe8433d4211c42ed7,0x210cdda7a10cf508,0xe32d739cced0cdd0,0x8a2197a1cced0cdf,0x8873834399da198b,0x2f68ae6768662e67,0xbc6be34002119b80,0x8020080200802008,0x24804132d010040,0x80000400008000,0x121080000040000,0x56009485da866687,0x22868686a2cb599b,0x4b6a636802008020,0x802008265a02008,0x10000080001000,0x24210000008000,0xac01290bad0ccd0,0xe450d0d0e1596b33,0x696d745dc1200252,0x7160058000080090,0x240948120781e078,0x121701e002400480,0x108000004200040,0x1581c667c673c723,0xc6d6cb5a1f1a8b47,0x6a63532949afcade,0xf499e949bcfbce2f,0xd2e32d87bd2633d2,0x65b8d97cccdbdb97,0x722e5db5b57686e5,0xdc2b8d6ba2980211,0x9b80802000401000,0x8200080202002,0x19c0200840000010,0x8000008200002908,0x4243bb4339433941,0x7943db637d735318,0x9434f676842108e2,0x173b90866eced086,0x2e34355433b733b4,0x34f4238a6dce733b,0x433be21ced50e434,0x768ae62e97355170]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x788cdc0407,0x8800100000840200,0x80f11b883c0903c2,0x65a268a000000048,0x5e100000084000ac,0x12996bf765ad659,0x6b59696d0d96bdf6,0x5accda5b531d4210,0x8cc4842488dc5042,0x1084979082120461,0x256438f438b65bc6,0x76eed9db77342d0d,0x9dbdb6cedf599b53,0x14c0000423310100,0x4200800080020080,0x2008000010108040,0x1004800826008020,0x80800824008000a,0x12910fd0ddd0bd,0xd067d0d468ccdb0b,0x5d1bc4210d3db4a1,0x9da11c42f7721cce,0xd0cc59ea1a7a19da,0x11c55ee7399da198,0xa1a7a1a7d13fa19e,0xb2f716867a866ed3,0xf8873834399da198,0xb2f68ae67b45eae6,0x7b46de4064211a09,0x8465a4210849795,0x6a1a290906e24612,0x5643b5b32d696d9e,0x1fb59722bcda1b67,0x99ad9d99c999322a,0x8000340b00000120,0xdc4120120cdc4000,0x15582402094,0x901000004804,0x1400266048c7290f,0xdacb77a2f1a351a3,0x7da3336b6d4c6ad0,0x8434f6d2f850ced0,0x8e2179b90e676866,0x2cf5dea1a7a19da1,0x1c552e7399da198a,0x1a7a1a7d178a19eb,0x2f70e867bc439c1a,0x1cced0cc597b4573,0x3da2ef733da36f1f,0xe00000b000020090,0x66e0040400000001,0x40015389400000,0x4128040100014000,0x802c265b8e0b98a3,0x816b2dde86768d46,0x8cce8df5adb531b0]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0x4010040008000,0x40010040108dc40,0x40481e1204d14000,0x1080002421000000,0x800009001610fdd0,0xd650d650d0d11cd9,0x6b336bad74680000,0x108cdc0401080000,0x4001004000800001,0x10804010160104c,0x100400200100800,0xa0012911e50ddd0,0xc0d070d11ce8ccdb,0xb5d19e000002008,0x200801000001004,0x80840010002,0x800200808008265,0xa0200028004a437b,0x439141c143014385,0xa3336c2d4c629084,0x210d9db3a1a3a10d,0xc5b3a10847196ab5,0x734b736743714228,0x865e87367436de31,0xcead886cad9da3b5,0xb63656cf075cd9d8,0xd946604217842108,0x4acd46309a388421,0x50c621844a084213,0x2d3189e308946ca2,0x11b4632046c50c2d,0x359722d34dfb4d66,0x6d35c2b4d87adcda,0x9b4d6f638a0f79b8,0x8080f780068e0000,0x42040040788dc41e,0x581e334b1345000,0x246f08000004,0x2000561094cb5fbb,0x2d6b2cb5acb4b686,0xcb5c2b2d666d2dae,0x8ed0000211b28080,0x2100400040010040,0x1004000008084020,0x80241b280826008,0x200808008240080,0xa0012910fd0e45,0xbfd06f50e168ccd,0xb0b5d1c721088ac8,0x4232d2108424bcac,0x50d148482fd23092,0xb21dad996b4b6cf0,0xfdacb915f6be5b3c,0x656cecce18c31154]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x1004231,0x5019b08000010000,0x10108000008200,0x104000050009,0x486f68ad28396866,0x6870b46fad85ae8a,0xf008020080000800,0x800200802008080,0x866960200800000,0xb08400000410000,0x15802521bda1aca1,0xaca0e4a1c2b199b4,0xb6ba314210a82108,0xc621996888210842,0x12b9518c81345108,0x423188d2ccc1118d,0xc442340c640ac6c3,0x47332d15997c3f6b,0x2fc597b4365ee159,0x7b336b6d4d97b131,0xe100000100000004,0x800001610800,0x580201000158025,0x2187a199a1c8a218,0xa232b199b4b86225,0xe00100400a800000,0x8084000004,0x1000000082000028,0x4a452d437741c7,0x43334385a3336c2d,0x7450c4812048120c,0xcbc4810848408461,0x88834e212042109,0x863190220842608c,0x2408886ba2119823,0x2044360504311320,0x501764210c3e96a1,0x865e8403d61a842,0xe54238afd5bb9a5b,0x9cca199a11450a86,0x5e845286bac2f947,0x1fda39b3a1b2b2f6,0xb74612c1d82ba0ad,0x1d48dc8000000800,0x80068420008001,0x800104000084000,0x8466e00104000082,0x40000d090213e343,0x7741c54333447343,0x5d66b27daeb5d19b]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x10040000001,0x41000000040000,0x8000016108000580,0x201000158025218d,0xa199a1c8a199a1a8,0xb199b4b6a62ae242,0x19e8902409024090,0x2451ab890665e240,0x8424204211846408,0x8866221204210986,0x3190220842608c24,0x88873a211982320,0x44360c81410d94c8,0x14075d08431b6d28,0x42197a1cd9d00f59,0xea10b9d08e2c7582,0xe696e73286668451,0x43a197a116a1c3b4,0x1e51c7fe8e6ce86c,0xacbdadb9b3d184b5,0x760ae82b47523b20,0x2008020004000020,0x80200846e20202,0x40f090268a000084,0x1210800000400,0x4800b087ee86b2,0x86b2868688e6cb59,0x9b5d6ba340000084,0x66e0200840000200,0x802000400000808,0x4020080b00826008,0x200100080400050,0x9488f286ee8632,0x83a286a34666d85a,0xe8cf0080219a5808,0x210040000200000,0x1210800000400,0x56109486b287ee,0x86b2868686bacb59,0x9b4b6ba29442118a,0x908465a421084979,0x5ea1a2909023092b,0x21dab4765ad2db3b,0xf76b2e44e6b436ce,0xd75b3b336bad7453,0xcde319b098c65188,0xa65a6218c63294ae,0xd4668aa41bc6360c,0xa3114cb4c4533f54,0xca441da9ad8c34b,0xc32dc59adbf76b2e,0x45adb43762e15adb,0x336b6d4dadb171f2]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x80210,0x400a80000040100,0x2021000001040,0x100404004132d01,0x14002521bda1c,0x8a0daa199a1c2d19,0x9b616a62f6240902,0x4219e89024090665,0xe240888662240902,0x4090240902470ccb,0xc4811108f4424084,0x2130c6320441084c,0x1184811102119823,0x204436050431f320,0x501e10108cdc0401,0x40124020996808,0x210002000010000,0x90840000020,0x2b084a435943f,0x74359434343d765a,0xccda5b5318c2108c,0x8484232d2108424b,0xcb150d1484811849,0x590ed5a3b2d696d9,0xdfbb5972275da1b6,0x76bad9d99b5d6ba2,0x9e2908481084a319,0x96888210842170c6,0x68a640bc21084a31,0x90220846808c883b,0x515b183205668efd,0xda3b916b6d0da3bd,0xf68eccdadb5368ec,0x8c6fc00200802008,0x4642000082400000,0x1000000101080000,0x820000001040000,0x500094870286b283,0xaa866689e346fad8,0x5a98bd8902409086,0x7a24090241997890,0x64399d8888662240,0x9022204812048123,0x8665e2408883a621,0x2042109863190220,0x842608c240884108,0xcc1190221b0640a0,0x863e640a0414210a,0x82108c6332d11042,0x10842586a3190268,0xa210846313866088,0xc6e2211a06320563,0x60c815997c3f6b2f,0xc597b4365ed4597b,0x336b6d4d97b1d1c5]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0xa3a8dbd946518c7,0x597b998b2f676c66,0xf4751a2d16ab5573,0x55676c6634a528cb,0xdcd05c7b2f6dee1e,0x8cde9465ee0dccbd,0x9dd198b2f68acbdb,0x3d198b5567acf47c,0x8040100401016010,0x4c01000010800000,0x4100002000000840,0x2c01008000a421,0x90c9d0ce50ddd0e,0xe50f6d8df5cd4c5d,0x421528210842451,0xab8b824519e98428,0x50426084212d3170,0x48360cc158421504,0x81528a0c4830a82d,0x5042170483504660,0xa0665ecfccc733b1,0x68ce67ed145aa24d,0x3505a21206810068,0x100434d941a0120c,0xc454040000420000,0x2402419880048365,0x10000b0000900800,0x2d1128000420ccc0,0x4040041020090080,0xa001300413303a,0xe2221a7890242193,0x8902e09067090643,0x99d888866e242044,0x4084210906108883,0xba212042108c6320,0x4443371084c11848,0x1108211b82320443,0x18c8140c81387ac4,0x2152821085c1228c,0xf442451ab9842851,0xc0884c1085c12042,0x59a6c1a8280842a5,0x1418902a09061505,0xaa0b8240846a08d4,0x168ccbc48332f67e,0x6a399e9a82d0f9ea,0x1a6db0d434d7e0cc,0x5c0ea0c7d84b05a4,0x3505d3a5c3a6bf06,0x63a59eb2d4bb4bd6,0xb4db546e99be946e,0x9a0d348bf4d7f4cc,0x75aa201d51d5e998,0xd0f9b5b1e34210d3,0xdb4a108e218cb90e,0x6768662cf5086768,0x47164b9ce676866e,0x869e8a289432f433,0xd433769fc439c1a1,0xcced0cc597b45733,0xba325733da36f1cc]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x1,0x2c02009066e00,0x10178000008020,0x684600000910,0x400100404010f38b,0x120c8000500098aa,0x38166adde879e8cc,0xe8d468df5b0b531c,0x3002c005800f03c0,0x959c5800290000d0,0x3d20004c10000f02,0x84000800f024,0x2e09968ac0638163,0x7d66addd87958ccd,0x8d45a3b531a00481,0xe003c00780000052,0x240903c0909968,0x3c0003d200042003,0xc000840008161780,0xcb5c0b2d656cb599,0xb1bbb2d686cb5a8b,0x456a634684210ced,0x8e21abb90e67686,0x6e8433d4238cb5ce,0x733b43374228865e,0x8733b717c439c1a1,0xcced0cc597b45736,0x94331733de35f195,0x423370100400,0x104001004000,0x42058041300,0x4010800080000a42,0x1090eed0ddd0ca50,0x7850f6e8df5cd4c5,0xe842120422088211,0x84d1cc8108422090,0x2118c61104411042,0x508c812ac24199f9,0x9125347139ddb9f8,0xb9a1b999b47672d8,0x5beb9998cba1c5a1,0xcf50847196b2373,0x9c1b99da19ba1084,0x7196b9ccedcced0c,0xdd086b6e6aae733d,0x4337e21cf3d0e676,0x8662ceddeb5b68ad,0x1db3a198b55676d7,0xc764842108495908,0x21344a1084911c3a,0x92821afa19c67ad,0xdcefb4367ace59eb,0xdb6aedf5b7b53126]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))) (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c224) (appendSafe (cs c232) (cs c240))) (appendSafe (appendSafe (cs c248) (cs c256)) (appendSafe (cs c264) (cs c272)))) (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (appendSafe (cs c304) (cs c312)) (appendSafe (cs c320) (cs c328))))) (appendSafe (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (cs c384)))) (appendSafe (appendSafe (cs c392) (appendSafe (cs c400) (cs c408))) (appendSafe (appendSafe (cs c416) (cs c424)) (appendSafe (cs c432) (cs c440)))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk book p11u2d2 p11u2d3 448 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem c0 : R 0 8 (p64 [0x2344588910ef4c4,0x28837a70a440c7b0,0xff53c3ec5d0f61e4,0x3bbd30eaf4c39871,0x7a70a43786d0d737,0xe038697a6f4de9c2,0x97a70d6038458070,0x1de9c0707722e03c,0x3d7a601e03c7d917,0x2c5e980772f01e45,0x93f3c90ceef61ac1,0x5a9ee45fcbbd722f,0x4c32863832e45e4b,0x910c302e3fb9182b,0x2e05c410bf15de1,0xbc9816ef5fdc35a9,0xeef61abd37f61742,0xdbbd7f6f25fdc3d8,0x82f4de4c4f792f25,0xdec07836f25e9805,0x792fee0cbfb29fe7,0x38e2f90379c703c7,0xa6e05f5f02cc410a,0xee678e65ebf02af1,0xc5f220f38e0600b8,0x1883c816e6624b99,0x7afc8a7c717c7cee,0x25e9f220b817d6e1,0x614f1dec417f6e86,0x45f220b8977afadc,0xcbd3712e65ebf229,0xba182ee6620b8983,0xae6610c49836e65e,0xbbc97f2e065abeb8,0xa2e6620b898066f6,0x8421d1a1c8a1dea1,0xc8a11ca3d3751ce4,0x50e550e8d0e45102,0xd014d0f4d1c802e7,0x6e72288d2877aef,0x428a1deba386a87c,0xe8746e25e9b897a6,0xe85f7b897a6e8603,0xa1deb9debc97f687,0x2aef5fbb8977afad,0xd0c07439dea1caba,0x1742e85e9b8983ae,0x85e9b8994e650fac,0x27beb8faf5e06bd3,0x9a12df6bd7832f0,0xe0dcad7ae125f5cc,0x17af365e984783ef,0x5e2bc2183713debb,0x8d7a6115f5c4f7db,0x1b5f5c4f8331c5f5,0xc4f80efae03c0783,0x713de980383713df,0x6caf83713e0cc3d2,0x89742e0dd0c27707,0x35d0b83742e0e03,0xbb7706edde4b8308,0x701c20bb77c2e0c1,0xfba172ee0e3cba18,0x76e861dcab75eede,0x10c3b07aede03b83,0x70ee8613ba183ae8,0x603c07076e8603bb,0x7916e8603bb7792f,0xbe3eba177b01dfdb,0xa1742ede03bc776f,0x85d0bbd76ef85d0,0xbd382f06df6bb780,0xee85e9c07002ede0,0x3ba1806eddf0bc97,0xf2ede03bc9072856,0xe268e25cbd206b89,0xa38977b4722e268f,0x4dd0d1d0837a0357,0x12e5e911dc4c0171,0x302e8e45c4c01067,0xedd7ba17a74062e,0x25e9b897a6e25e9b,0xd305ee25e9b8977a,0xf4dfdba1916e25e9,0xb897d6e25deb8971,0x2e85e9b89742f4dc,0x4c1d74301dc4bbd7,0x4301e0bba17a6f25,0xfdba17a6e26019bb,0x2d0560a41382504,0x6085fb81f03b0740,0xd81902eff40aceb0,0x2707408c1d87e03d,0xc6c1d01a02c04c75,0x83b0760eb8700f07,0x403c1d85b00e0e80,0x583b0e60ebf783b0,0x75e9803952f4e34c,0x389ef4c00c03273]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x1c7c7b71f036,0x58e5722e3e238e3,0x1c3185c7bc371e37,0xdc8c3571f1ee238d,0xd71f05630ce971f0,0x55e1c159a702e05c,0x4114f08611bc382b,0x2e0ac41722f0e6c,0xbc3786e463cbff78,0x711c09bc38c24ba8,0x421d1a206a06da10,0xef50367887a6e439,0xc8a06ba1d1a205a2,0x5c0be401743b739,0x1445f43a343a343b,0xd7470d50ef605bfb,0x712f4d102dd0b974,0x40be21e9ba10a1ce,0x450e579105c4bd37,0x42187707de4bfb73,0x91792fe5117ddec2,0xd7430edd02dc4c1d,0x740b7130accad0e4,0x50e450843a3440d4,0x23881aae439c7a06,0x9a1d1bbd7f68746e,0x463df1e9a029b868,0xa1c8b9c7bc97f687,0x16e4608a1d1a205a,0x205c0be401743b73,0x8f445f43a343a380,0x21d5102e24b97440,0xbe21d0850e71e870,0xb0ee1dba05c01022,0xe81712615979f39c,0x717c81bce381e3d3,0x702faf833e208cd7,0x33c732f5f832f8e2,0xf91079c80311e20b,0x99892e65ebf229f1,0xc5f1c5b897a7c7a6,0xe05f5b85853c77b1,0x5fdba1917c882e0,0x78e0620f1deb997a,0x7c732f5f8f35d0c1,0x7732f4dc4c1d7330,0x8624c1b732f5de4b,0xf9e45377b0b5ccc4,0x171300cda600b911,0x92e46008c718ae5c,0x61c0d1822fe008bd,0x1762e45b8b576e2c,0xddf8b115f00456bb,0xd157005cbb9182b0,0x5dec010a715454c,0x497870eddfbc97f7,0x5c6b9171b0062f,0xc0114f00600c0188,0xf1061dc4987707e0,0xb8d802e5e00c5f8,0x224c39871802e5e,0x2ab9780217e00c01,0x87611e24c3b77f00,0x641c3b8ab0eddfc0,0x101a0cc05c3b71b1,0x55dfa15b9ce7bee8,0x1ae739970a5752e7,0x52f25c28dd4bc370,0xa173df7421739ccc,0x3b75308604ba9786,0xe816e7bee7bf0ec3,0x5ba10be99bee8aee,0xa5e4bc58fae77b08,0x5fdb9973a983ee75,0x3085d02dd4bc3739,0x1956e7dd4c218762,0x7dd4c21876025d4c,0x577d315dd4bc3792,0xfe5ccc417d7144d6,0x50e450e450843914,0x38f4238813ae439c,0x8a1c2a1c8bbd8fe8,0x77a8723c7a68722e,0x832872287228816e,0x460aa11c802e73a0,0x5bdf82a872287234,0xd28816e0e30a205,0xf10e7ae873914395,0x706e65d02e80c5d0,0x2e8f0ca51c4d1c48,0x9ba099713471347a,0x6e25f5d1c8bd37f6,0xe868e85c3d04bb89,0x12b488ee2600b898,0x224dc4beb802246,0x1dbaf742f4e8e1dc,0x4bd3712f4dc4bbd7,0xa70b5d0c8b712f4d,0xc4b89712fadc4bbd,0x742f4dc4ba17a6e2,0x60eba180f05dd0bd,0x3792fedc4c1d742f,0x260bc1b713075e98,0x8f742f4dc4c03392]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x739c717c7afce,0x5223bd37334732f5,0xf8f378e2f911f9c7,0x3005c0bebe13f73,0x2ed5ccbd7e3cde38,0xbe38b712f4dc4bd3,0x702fadc2c29e3bd7,0xd6fedd0bf1712f4d,0xc0f1c0bebe3bd732,0xf4f8e65ebf1e6ba1,0x76ee85e9b8983ae6,0x5e4bb7836e65ebbc,0x97f3c84eef49eba1,0x7a6e26019aa2205a,0x1c8a09dbbd272872,0xee45cba09ba1c8b8,0x326a8722e70ef25c,0x6a099b9103a82628,0x25e872a4b5cba206,0x92b81a8252824f48,0x8ef4dc190f447573,0xbb20aec503bc7e8e,0xd439740e342382f4,0x5db9cfba15a1c3a1,0xcaa1cad042a1cbb8,0x372e80cbca3826d1,0xceed0ee5c1baf738,0x7a01b738da387387,0x24a48c9091f23ae5,0xc8d91922eff48abb,0x122644474b9788e3,0x85e98d57a62e45b8,0xa58eb01dd889d70e,0xf4dcbbd385af4c41,0xbd372f00dcbbd30c,0x6f4de9c070972a60,0x3bb17a71ae03c038,0xeec5e981980f1a6,0x1bb12947409739e,0xfc21982e786e7399,0x70643dd4b91812ea,0x5e1b9c8bc91d6e7b,0xee8c2e739916aea5,0xd4ba9792e21aea5e,0x1b9c8b9efb9efba1,0xfae860cbb77e2ea,0x60cba9792f163eb9,0xdebc9216e65cea5f,0x6b9d4bc973bd752f,0xdce45dbb9f752f2,0x5d090976f065d081,0x77d3065d0c19752f,0xde4bf9732fadf59,0x73a8739cf8e10cd,0x373c3739ccb882ba,0x9739c8bc97f2e7c6,0xe786e7399166ea5d,0x4ba9786e722ea5e4,0xb881b9f1b9f1ba10,0xf6e792eddf6b9e4b,0x9c8bc381ae65cea6,0xdb9d4bc37391752,0xf25cef5dbb9f752f,0x25d0837752f25d09,0x1752f25d0c19752,0xf25d0c1930c440b4,0x391439177b0d50ef,0x50e468f4d0e45d4c,0x1943914207fa1c8a,0x1c7b9181a877a8e2,0x7eb9e4a1ce45e4b,0xf94391438f42382c,0x5ce7391438543914,0x391a079439170718,0x50e478873d7439c8,0xa1cab83732e72340,0x6ae72347865763ee,0x40b85822e561fbf7,0x72afddc2c111f31a,0xdc281d786e35c2c2,0x972a3dc7ab9587ee,0x1479b951e2e15e68,0xef1dae4475b8572a,0xe146f8d71a632c57,0x8a171ee55ca8970e,0xee55e1b950c2155c,0xab91092e541fbd72,0x894210e8d0e450ef,0x50e4508e2074b90e,0x722872a8816e3e0a,0xa11c802e739c8bdf,0x82a872a87468746e,0x244aa205ba183288,0x16877a877bc7d6e2,0x473b9e4b9e4a1cab,0x9171bc439f5a1ce4,0x50e55d0b99740b71,0x2055d02dc4bc92ac]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x76ee7ddab9,0xf80ae7dd7bb973ef,0xfdd7bff73eed5cfc,0x578ef1df8b9f836,0xebddb95f78ee7dd7,0xbb575eff5dabc175,0xeed5d7bb580aee5f,0xc7176aee5d7c058,0xbb015e0bb575ef5d,0xebbad79eeb622c03,0x72f22decc0376300,0xdd6c03762596a702,0xae294a5393562ca7,0x78516176e57f0a5,0x715c726cc381c59e,0x3bf153a1e38fc3b7,0x78e5755c529c9e31,0x678efc54e870eddd,0x7e158561dba9cee1,0xdbab0a7276742fbd,0x56c3b7726e4dceab,0xe65dbb8d79f155c,0x6c5571b155cbcab7,0x4b155dfc5577f155,0xdf98d21debbd43a3,0x439142388262e812,0x8738f439543a3440,0xb4239005ce738f43,0x9543a377b0d50e45,0xc8c1543bd4391e3e,0xba3ab2b6565cf25c,0xf0dce3de4bf94395,0x72255d0e8d0e8dc4,0x88d4397742fbd0f2,0x78873eb439c7a1c2,0xba1732e71ae2416b,0x9e4b8979261c8746,0xef5cba1d1b9181a8,0x2aa54ca8a1c8f1e9,0xa1c8b8a7a1c8b9c7,0xbc98568716e4608a,0x1debbd43a329ae5d,0x103508e2097b90e7,0x1e81ee3fc7aa1d1a,0x72a11c18ee739c7,0xa1c6a1d1a1d1d045,0xa1cbb8372e80cfc4,0x3827a1ce3d0e15c1,0xb99738da02b738da,0x38731d420a6a1c8b,0xbd86a88168e2096b,0xa10a1ce4610bfb43,0x9543a3439143bd41,0x4b4238315ce73914,0x39543a343a371226,0xd0ef5d0bef43bd43,0xbd43bde3eb414973,0xc943bd439572251f,0x8873eb439c8a1cab,0xa1732e77ae2414b9,0xdeb8979258e877a8,0x722877a872347a68,0x722e0e0ca1c8b9c8,0xbc97f28421c8bbd8,0x6a847104adc87391,0x43857223cd0e450e,0x3d08e0c3739ce450,0xe150e450e4682650,0xe45c1c614391e21c,0xf5d0e722872ae0dc,0xcb9c8d013b9c8d1e,0x194d210874702e3f,0xa1c8a1c8b8fe2094,0xb90e722872aef478,0xa1d1a1c8a06da10e,0xf505178305ce0dce,0x450e550e8d0e8d0e,0xf5d1c3543bd77a50,0xdc488943bd742fbd,0xef78873c9439c8a,0x1caf1f5b89282e79,0x2e85e4b9c8bc97f2,0x87ceef616ba1742e,0x77ae2412b9deb897,0xe66c88168722874,0x6ef61aa1d1b918f7,0xc7a68722e7928722,0xe71ef25fca1c5b91,0x8228421d1a1c7a1c,0x8b8fe2093b90e71e,0x870a8746871e8470,0x5fb9cdb9c7a1c2a1,0xd1a1d1d043a1c8b8,0x37b68723c439e1a1,0xce3d0e15c1b83739,0x1a0237391a3872e1]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x11c591,0xc591c291c291c291,0xc5d9dc91e2b81776,0x470a47164716470a,0x42e6470a47176772,0x478ae05dd91ff908,0x424bc8e109023092,0xb21f1d9c0b9f71ee,0x1dc7b8771ef9421b,0x9771ee95ddc9170e,0xe9c985c5b8b70a5c,0x5c2b8b772f1638bb,0xb7fef9df3b85716e,0xe5f7b8f7d6e15c5b,0xc17ceff5f3bb3772,0xe3e51bb9776ff5c3,0xbcf82af9420b9782,0xaf6636c91762ec47,0x90421084c1304210,0xa8611902251f3898,0xe044210b0a3204e7,0x4421504611902251,0xf38982a0982a19cd,0xa9da990e6dc78b54,0x2de211a8a32044c7,0x3ce85e7c3b7cae85,0xcbba177ee8643ba1,0x8b6f1deeba177e4e,0x38c63104f0e4f0f1,0xdc9e1c9b9bc31c9b,0xb0878ee3f18826e4,0xdc9e30eddc0b9376,0x1dbbc72d2e4f0e4d,0xe3e1c9e1c9b9bc51,0xc9b9fc21e3b8f727,0x4e09b89c4137370,0x4e0bb93741343937,0x336726e6dc9bc778,0xefb5c9b9cdb8f726,0xf1de396b70ef3e55,0xbe5956e5ed9c3395,0x716e55ba7956efe5,0x5bbf38df38bf38bf,0x7ac5b6deb79f7b81,0x706e75cab9d70b67,0xbe7176773e7deed,0xcb5ba171ee75ced9,0xdcfacee7cedcb4ba,0x1b39d73a595cebb7,0x73b6b3817d6e85c0,0xbb771af3e0fb8d83,0xee341eb9783ee960,0xfc5b77ef74a2a8ca,0x30b3d19463ab706c,0x706c7574651c4d1c,0x4bc773ee0dc4965a,0x51c1d1c1d1cabdba,0x51c1bab76ae0e8e0,0xdd7be17b6e0e8f05,0xd5bf770ef55d6bcb,0x80e0ee03ba580ee1,0xe01ba780ee1c8f05,0xc1705c6163170447,0x2e1444e38bc3af1,0x70ce645c17382e08,0x4211044329cf9842,0x1084220918518421,0x882260461088871,0x622604690b1cf399,0x71ae6607b9988ae6,0x5cbb9b74ae65c3ba,0xf7a2e65c3935a9db,0xab8a76aae39380aa,0xe62cebddca89c70b,0x8732ebdddab8a76a,0xa73ea76aa73ee4e0,0x2a9cfe2cebddca88,0xe7dffe1cfbafc3af,0x539f529c9e304539,0x9c28b0e1585620a2,0x61585393239b78aa,0x261c9be972705639,0xc75eeb5d7bad75af,0x95d7b9780ae95d7b,0x8775eeb5d7b87343]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x1eb98f31a6,0x2dffbb97ff025f6b,0xf1782facc29817e2,0xffdf5bc1782f05e0,0xbff782eade0bab77,0x7275c3bcf75af942,0x5b97962e1dd8bb19,0x62f646e1cebe3e3b,0x373bc702625cef0c,0x3beb30ae674e678e,0x75e6b9d766e74c1b,0x9d766e6611f1f5b9,0xd73ae7604bc173ae,0x75ccf1ce97b73ae7,0x5ceb9973ae25ceb8,0x9702e35e7c7771b1,0xddc684772f1dddfb,0xbf7bb1ddd2945fbd,0xef39d7181b7acf6f,0xcf8dd4bbde73ae77,0xd09dc5ba9742373b,0xeb7acf6fcf35d4f9,0xc4f9c4bab73a5fdc,0x4b9b75308dd4c238,0xc2f560fbcb83ee5d,0xdfc5b83ee9e0fc2b,0x8c30cc88750d40be,0xea0f074f6e0f8de0,0xce7d41c1c350d39d,0x2f7a782e74bcb9d8,0x383713a79af6f5aa,0x6a8eaf54a51d5e9e,0x6d1d5d1d5b877aae,0xb5e5bd308af4de8b,0xd370ef4dd3c0774a,0x43b6b6a10773678b,0xb3b5737073707e3,0x678b0b42c5dd8e6d,0xf6e9f0d9edeadad3,0xb570707730773084,0x5772f05dabb5756,0xf3dd6c45952e5dd5,0xbb1756f65d5bad95,0x2ec480c040580000,0x1607800003d62ee,0x230340402d07e20f,0x11c58200229db990,0x2c0f0000b4846,0x71207420f0000742,0x518160580072767,0x3aa531e7b1c6b1c6,0xc4972ec77ec74ac7,0x7f125df9218a8260,0x9c0b1dd89c089827,0x3875e26190e6dc7,0x888e05c589c0b811,0x30421084e04c2320,0x44702e2c4210842c,0x28c8178421304611,0x902238171621198a,0x32044c73ce6dd6b9,0xb896e6dd6b8372ee,0x6e43b9b70eebdd3b,0x9b70e5542a098260,0x982631dd89867062,0x6190e6dc7888c70a,0x21098c1084261846,0x4088c2e621381108,0x42c28c8116d1084c,0x61671184c3204463,0x85108cc519022639,0xe7065d5c1b8775af,0x2dc1c0d706e95c1c,0x9175ee9dc1b87295]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x471,0x64716470a470a470,0xa47172766478a871,0xe470a47164716470,0xa433e470a4717276,0x6478a871e4836421,0x92f23842408c24a,0xc87c76702e7dc7b8,0xd71ee35c7bcb0b2e,0x5dc7d957773cdc3b,0xa7255716e2dc299d,0x70ae2dd9bc58e2e3,0xdffb857cee15c5bb,0x37dee3df5b857cef,0x5f3bfd7ceecddcb,0x8f946ee5ddbfd71a,0xf3e0abcb0aee5e0a,0xc338db3cdc3ba71e,0x4238b238b2108421,0x25e7de8e11ca91c5,0xb9933647164211c5,0x925e4708473ae75c,0xcb9db11c0beb2381,0x702e3deab8f71ae3,0xdc685372ee3dd2c1,0xf7a2e1dee8f0888e,0x5c28ac210842702,0x240846c3c73085a1,0x404e060ee448238b,0x138183b9111c9c04,0xe04421205c138111,0xb0670321204810a0,0x9c13308ce6448726,0xe05cc99cc8ace4c4,0xe6deab9b94ee6e87,0xb8372ee6e53b9b74,0xb2ae53b9b9ae57c4,0x2108e148e148e2c8,0x4911e0a084211c29,0xcc909273a84108e,0x8f5a72b4d11c291c,0x2e9e0e9dcd1c7a1c,0x8e89479a4a71debd,0x58d2f2dde85177b2,0x9ddeba57a729de4b,0xa720d93cd93b383c,0x193b3f42393b373e,0x384665e4ece4f35e,0x6c9c7ca16327e93a,0xd29439e9391097a4,0xc9324c70308dc6c2,0x381f08dc684f72ee,0x1de8b8774f08dd28,0xf4c9e6c9d9c1e0c9,0xd9f9edc9d9ba11c9,0xd9ca52766ece1632,0x3e93ad293df8189f,0x49c8817d97a4ecd9,0x2766c9318f5ccabd,0x771ae35e5bd781ae,0x1de8bd774ef0dd28,0xfa21f1d9d9c1c8d9,0xd9c1ffd9d9ba11d9,0xd9c1ebd8c9c1ddd8,0xc8c204bc183ffb3f,0x173ffb40985a1c30,0xeeb39108420c8320,0xc703025ffb877fee,0x1dd6be509ae5dffb,0x8770ee9dffba522b]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x4238b0108e2c,0x40100421cd0101a,0x10ce01004200847,0x1602008020000010,0xc001004000000004,0x20108e2c0401206a,0xc040000021888000,0x521084871a881e87,0x1a870e80ce874b47,0xa2e70e49a4211c2b,0x9582242120470ae7,0xaf8c84211c2b952,0x109021c571084716,0x4248dda10470a483,0x8536a6a492821d9a,0x19c72272dc8b8d71,0xaf2dc8b87722e95d,0x6bd1786e1c80c040,0x100421c90108e140,0x40108e1404010c47,0x6a71c04010040108,0xf6c0423b90100421,0xc5010040124676a0,0x2008020000000101,0x80423c50100481b,0x3010000008622000,0x14042521d6a1d6a1,0xf2a1c3a032a1d2d1,0xd6bb570e55a4210e,0x1bf13824772421bf,0x211da9bd211f791f,0x89084249ce9b9439,0xb23c17731c48f6f4,0xf05e09b123c12134,0x4782ed5e0bd79690,0xf05c1d1dabad79ee,0xb5f2bd3762f4c31b,0xd37b2f4dd6ca9762,0x4a8060080003d678,0xa0d0006ec000020e,0x74dca80073ae74db,0x83c4716073a02008,0x73aa76e6403c073,0xa00000084846039d,0xb3ef0780e75ce9af,0x39d0000e740e754,0xe7780009ce984a71,0xaf3e00b8d802e360,0xbbf80217e00ba58,0x2efe24bdd2ddd43,0x5036ba869cac0d9b,0xc1363a767078af06,0x38d21a869cee9f3b,0x9d35fa766e74d6b8,0x973fad69e0e9cabc,0x1d3c1d3957830469,0xad427d395d3b3d38,0x5a3c1d51d5baf72b,0x4776ebdebb8779ee,0xb5f2bd30baf4e43b,0xd3922f4dc3c0374e,0x596e54d5b9570a6a,0x5cab8579a69cd2b9,0x170ae55c2be77cf0,0x9cd1bbd71ee55cab,0xc172afdde1b9584e,0xe55c8c3972aeadeb,0xb8d7aae35e5bfb0b,0x6fedd2b8770f0f5d,0x38fd024090240902,0x9025e7660249c2,0x8a80900009480000,0x2409009233e20001,0x2000000480411800,0x400090082048049,0xa00160483738687,0x8e378f2f903790ce,0x93cf8e35d7ba7223]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x7b4,0xf5bbd722ef5c8bd3,0x3d279e0cb91792fe,0x5c89e5816e460ac0,0xb816f4cf1c21786f,0x260ac0b71aef5deb,0xd37f713ddec1977a,0xfeddec2d7f7105e9,0xbc989ef25e4bf977,0xafde03c1b7a623df,0xdbc97f70661e93f0,0xa82609943c2260a8,0x2629d48986438371,0xe2231c5899415042,0x1084c308c8110421,0x842518c81104210,0x8c440846f18c8110,0xc632056706e35c1c,0xf753115c1b97706,0xe95c1bd1752e9dc1,0x9d924f1504c1504c,0x1504c3383130ce05,0xc1bbb1118e145413,0x54130541304ca19,0xc18986702e0ddd88,0x8c78a21084211dd5,0x18c8139910842311,0x211a0632044360c,0x8159c1b87706e1dd,0x6bcb706e5dc1ba57,0x6e1dd7ba770675c,0xa9a8ca328c706c70,0x6eed8f168e7e877e,0x8edcedbc773ee0dd,0xdb9f8374a528ed5e,0xbd7a51c1bc176ae,0xdddd1dcb8375ee0,0xdddd1dcb8779eeb6,0x22c0372eec5ecc03,0x70f00dd3c033aa45,0xa210842a08541304,0x2a1846408821098e,0x442518c81104215,0x54108c440854338,0x33190220a82a19c1,0x998e7226438371e2,0xd51c898c640a0e85,0xeabb5796e85cbba1,0x866e85c6ba18b6ed,0x5d3ba13a64c02609,0x8210842108477cc2,0x320441504e1504e6,0x54e7c4c321c1b8f1,0x11ce2c42131c0884,0xa319022084211888,0x108cea4c64088631,0x902b39f7aae7dc6b,0x9f7e7125cbb9f74a,0xe1de8b9f74ee7ce8,0x9290982608421084,0x211dd76e76cc2338,0x11784ede8f0c4e15,0x4e670f1d4e33817,0x6e3c5e738510842,0x13b7a6146702273a,0x2109db894e778211,0x9cea8ce0456360ce,0x45671af562ab8d8,0xaafce2ab9771ae96,0x2abbf8aae9e2a9cf,0x2b3792765e4bc37c,0x2ffdfe9d73ab065e,0x1c197f2f0e08bc97,0x8674ce8c0339f15d,0xe1c1982af0e1fbe1,0x79300de4c197930b,0x651c1987b3a601be,0x17fb13de4c197f2f,0x85fbc0383706636b,0xe17ef065fdbfb268]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x47,0x1647164210882c84,0x920940e8411ca91c,0x291c291c5b9d782e,0x75f7b902a1c791ca,0x908f048e75e6b9d7,0x1280504239d73af9,0xdce764e7505e50e2,0x78e35eab8d71ae35,0xc68910dae3619bbf,0x77eefdee93508421,0x203108427122e090,0xe25c79846a0a0210,0x84213891704e25c4,0xa01c3b7b08424389,0x72623505a1085c12,0xce7446a09ceb937,0x8ee4cd4139d7127f,0xdc9b9f726e64d473,0x8f139d7127f5c3bd,0x5876f2e1d86b8770,0xce1dbbf876efe55b,0xa7876efcbc404200,0x8020000000041780,0x200800100000042,0x108e2c042385010,0x423850100404810,0x81fb120480100415,0x40000490804000,0x52008487aa879687,0x1a83da872e874ae2,0x5c3b9d3919808471,0x60211c5808020084,0x3f2020340209c020,0x840108e2c040100,0x41000401000,0x2000000840200826,0x80000921008000,0xa401090e35103d0e,0x3507ad0e5d121e8e,0x1dce9c8b48e2c8e2,0xc8e148e2d8f0c8e1,0x48423852109021f5,0x610847164248f8a1,0x4241d9918470b28,0x21d9c19c7227ddc8,0xb8d71af2dc8b9772,0x2e95c3b87786e9c7,0x60040100423db010,0x8e14042395010040,0x1054010040100423,0xdb01087d40401004,0x100490a80200802,0x4000008084020,0x826008000090100,0x8000a001290e1d0e,0x1d0f9507a50e5d12,0x1e8e1ddaba726621,0x8f6c87d487cc842,0x50847de47e2423f1,0x2124e74f7a1cd91d,0xc91edd1fe91e0909,0xa782f06847832d21,0xe0ea8ed5c3bcf75a,0xf95e99e77a6e5de9,0xc877a6e1e54bb120,0x40040001e01f10,0x20e74f7880,0xf69f783c4716073,0xba7ce02008073aa7,0x6e6403da7de0f000,0xe740004242302c0f,0x9db81ce800073ae,0x744073a0009ce804,0xa71af3e00b8d802e,0x36009e3802e5e00c,0x87802efe24bdd2b0]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x1,0xa0401a05a08f41a0,0x401a040540401a04,0x1a05a08ec1a0401,0xa04010d3b3150100,0x10d8240422,0x2500002484000012,0x1050009981230e7,0xe8e1e8e1dd6bcba0,0x81a3a5a3d1a38775,0xee9c95350d411dea,0x1a83c1a4350d39dd,0x39d433a766e7507b,0x8973fad69edbcda6,0xb5ad3b3d385a3c1d,0x51d5bafa38f75eff,0x5c3bd575af2de987,0xf7a6e95e9bd17a6e,0x1e01ba7202158427,0x122608421505c138,0x1a38fc42c2108421,0x21717048360d4139,0xf10854a1b06a0b54,0x472210b8241b4235,0x5a33837266a0b46,0x736e4dcc9a8e71e2,0xd511bba1926eb5e5,0xba10fae85d2ba17a,0x2e85c3c1774ee85c,0x394e80000401a040,0x3409009a70a2,0x2160000073a090,0x9a72a2500002685,0x400340d0340d691a,0x825a7660269ca8a8,0xa76a00024020b401,0x53024638e25eac01,0x796e244ab8977ee2,0x5d2b8977ee25dfbc,0x77ba4fc080200000,0x8cc00001ce82402,0x39d7162003408034,0x73a0969d9808e75,0xc589188200002160,0x1ce824020a4a800,0x24840000120104e,0x24027132544892ae,0x25c3bd5802eb600b,0xad8021d600ba5802,0xf4600b8770ef74a6,0xc100400000117800,0x73a045ae751582c,0xf39d7de20034080,0x34073b878ea73e00,0x73ba0580e744,0xa0000e75ce880073,0xa073a0b02c273a01,0x389c3b71381c3b77,0xef3e00bad802eb6,0x873802e9600bbf,0x802efe2abdd2aa73,0xa8a5cea2744a88d1,0xa1f43ae750dbb34,0x330e50bb8373ae75,0xc2b9d73aedd0aba1,0x73ae75ceb9d73af1,0x5ceb89742e75cebb,0x773ae75ceb892f6e,0x85c4bb771af55c6b,0x8d71afcc49871a5f,0x95dfbbf77ef749f,0x8100400000109800,0x39d0480845cea0,0xf1001a0401a039d0,0x680e75cea0dc3c75,0x39f06800d001a039,0xd039dd3cd1389500,0xf484000012039d,0x139d009c4e04e271,0xc70ef5600bad802e,0xb60086f8030ce00b,0xbf802efe2abdd2b2]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x1a04010d24f040,0x1a04012d3b30120e,0x2c4ebc1004340d02,0xc00001004804838b,0x100000000044e090,0x825000024840000,0x1201050009981231,0xca3ada44b75aeb68,0x22e8e968f468e1dd,0x7ba724a003408680,0xe7400068120134e5,0x44e2400003408000,0x22504804128000,0x134200340d034026,0x9ed825a7660269ca,0x8a80d000090082d0,0x54c0918e3897aae,0xb5e5b89136e25c3b,0x8974ae25e8b8970e,0xf1dd393c83408034,0x8034080a8080000,0x8680000200900907,0xa200200b0000022,0x3048041281004004,0x8098080000900828,0x4cc0918e5126d1,0xc3bad7974133474b,0x47a3470eebdd390a,0x42d0b42cecd9685a,0x1685920c1d9d91db,0x2d0467045e886084,0xd05a0375308420c2,0xfb061677d2c7d302,0x525a4970ee1dd6bc,0xb8c6e95c3bd170ee,0x1dc3ba71db0000e7,0x410042c006812013,0x4e14400001a00340,0x48e0021f04804141,0x30001a06b4914049,0x8000024020a8006,0x81ad24304b4ecc04,0xd3851521bbb51521,0xb8910de8e2666bad,0x796e2444b8974ae2,0x5c3b897a2e25c3b8,0x774e54e0d0200d02,0xd0200969d98090,0x7162a02000001604,0x2c0040120120e2c4,0x10e82402,0x940000921000004,0x8041400266048c32,0x8e368f55c6bcba08,0x7a433a3d1a38775e,0xe9c8bc1a0401a05a,0xecc1a040540401a,0x401a05a09041a04,0x10d02da7720241e,0x28a808000000008b,0x4120209128000120,0x2000100480414002,0x66048c39fa387a38,0x775af9682168e968,0xe1e8e1dd7ba725ad,0x435047fa8521a869,0xcee9cea2bd3b973a,0x81dc4b9fd6b4f05e,0xd35ad3c1d3b9d3b,0x9a3c1d51d5bafa3b,0xb75eff5c3bcf75af,0x95e98837a6f65e9b,0x877a6e1e01ba71f8]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x179ccbc51110e,0x2c5c1204c1204e04,0x4833991205e732f1,0x444732f6c4e6c4e6,0x44e6c4e64498c4e6,0x54e65cf99cf89cc8,0xa02209cc91e28bca,0xb19cc8842118c97c,0xccf084a11846c1ac,0x2702a539f70ee7dc,0x3b9f70eeb687b9f7,0x2ee35d2b9f70ee7e,0x6b97eb9978affe38,0xb997b6e85ccb9b73,0x2985ccb9f732e6de,0xb997e2f1e0dbb98,0xe2e65e2b9f772e66,0xdb9b732f1ddbb9f,0x742975dbbfd7dee7,0xdcdb9f736e7dcdb9,0xf78ef1df8b9b7dae,0x7dcfb8779f1d5d8b,0xada1f1d5cbbb17b3,0x1d5c3c757625ac6e,0x1906f39b7b66f18c,0x6360ca325f742975,0x46379d0bef33a143,0x8f320c8c3815714e,0x85dba5b320ce74ce,0x770e86cfbcde53a1,0xb3ef33a131b0f1d4,0xa742ed54e85dba8c,0xa742651958c39d33,0x89529c6bcf892e36,0x24bbf892e3624b97,0x8aae9624bbf892ef,0xcc2c842108423b92,0x3c5610842108ee48,0x966564ae873e4716,0xe2f44a125043bbd4,0x9dcc1dca1ddbb57c,0x2c75eeade7c697ca,0xf4dcbbab7b2eadd8,0xbab94eec5d88ef91,0xc591c59084210922,0x2594108e148e148e,0x148e2e4ecfc9550e,0x3d0e3c8e148470a4,0x97908211ce91c491,0x10f8c8e078e3deab,0x8f71ae3dc6c0b72e,0xe3e19b877a30adee,0x9040080200000000,0xb03c007ac95c400,0x1004010040588e14,0x1eb255c4fb538100,0x581e05a42503,0xd2039d00800009c0,0x80160584e054e845,0x863d5638d638d802,0xe5d8e958e358efe1,0x5bdd243b5a108385,0xb38585a16772c842,0x1070b64ab0b42cc7,0x37a72ba72b0d69e0,0xea9a8385838563bb,0x706e460f7e0c777a,0x63b5756f5634be57,0xa6e5dd5ca775721d,0xd5ca794ee9c83810,0xd001000000d02402,0x69c58ac000000001,0xce824020940d0210,0x7e20d0200d02104a,0x60969d982104a22a,0x29cf800024840000,0x120105a00a981231,0xc712f5600bcb712e,0x1dc488d712e95c4b,0xd1712e1de3ba727e]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x4812,0x481204c1214ea44,0x8321ce3c44438510,0x84840842120c2320,0x4410902108464484,0x2120312848320444,0x385108de11902260,0xc640936b93ab9c6b,0x9e5ba06b9d2bbf8b,0x6ea5d3ba1591d890,0x24090240902429cf,0x8906439c78888716,0x2409024090240902,0x470ce6c48321ceec,0x4443c51084210b86,0x6784210942320441,0x8ce119022630640,0xac84d6e70ee70ee7,0xcae72ee866e6dc3b,0x8774ee8564dc8421,0x84273439dda1e2a,0x108471c0beb76eff,0x5f7a10e250f1d0e7,0x768783c638c0b1ce,0xed0fc5e3bc773bb6,0x3f17da9a5c3bcf8f,0x2f9452b978f2f663,0xcbbf762ec63cbb12,0xd238b238b238523,0x85238b70a9c48e2e,0x4ecc8e2d0e3c8e14,0x8e2c8470a4238524,0x88f150e3c8421092,0xf21042408c248887,0xc64671c7a6f71ee3,0x5c7bcb146e5dc7ba,0x5776f45c3ba7228b,0x5a09b6168385b38b,0x85935bf14d2c76b0,0x73b0b41c2d9f7c1d,0x9d98ede1673af05c,0xeb9573a7fdcebc77,0x6f070b070b076706,0x17f83c72d6f1debb,0xc77daf1dc6bcf88e,0xf944fb9788ee9623,0xbbf88eefddfba727,0xc1110e2c44438b12,0x48121c0a67120ce,0x6448321ce3c48111,0xe2c441210240842,0x309cc98422088241,0x1c5888ab09021084,0x63191e10942308c2,0x34844509ce35d03d,0xce35ce35ce5dccba,0x573ef45d35c99844,0x702e14441084c10b,0x9c30931984220882,0x702470a2209c091c,0x2890e05c7b93809c,0x884270221705c36,0xce064210b824413,0x11846119cc8ac673,0x934ca67322b21c2b,0x93139b81ee6dc6b9,0xba86e0dcbb9b74ae,0x6dc6b877a2e6e6b9,0x63889c7162221c58,0xb82409c089067322,0x419cc8902271c588,0x8210842e70c27326,0x1088220b84716222,0xac2e0842118c6e48,0x42508c2308d61794,0x2732e35ccbd5732e,0x35ccd43736e5dccb,0x8d73ef45cccd726b]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x1c1f9f,0x7809e7160f03c073,0xa0d01c1d9f783c0b,0x1c182c020000000,0x59d0a9f53b5f0,0x20020080e29da990,0xb48460000e,0xc0200002d184a76,0xeefdc6bcf76ee35d,0xbb8d76ee5de3ba57,0x6eefddbbdd283010,0x40000053a0b03c0,0xa6dcea991001,0xe73ae14040114edc,0xc8001ce82c073a00,0x21211800039d039,0xd13b7002c0f01ceb,0x9d41a0f09c099d08,0x273a0129c6bcf8,0x2e3600bf38022b6,0xbbf802e9600bbf,0x892f74a8884211c2,0x91c291c590928297,0x440844ee470a44f6,0x4269ceb894109ad3,0xe7a3c373a470a471,0x7a783a7df471e872,0x32d21e6ea9c77af5,0x5c6bcb77a2addebb,0xf77ae95dfbbf792f,0x748901e0781e0100,0x25e52a20,0x2c0f29db83c0f39,0xd70a0203ca76e640,0x3d211800039,0xd00800009ce804a7,0x2f3dc0b8d702e35,0xc0b8d802e5dc0ba5,0x702efe24bdd21a53,0xb752935294a726ac,0x2948bb751f8561c0,0xabca76ea76ee4e0b,0xe1e3a9d0bb7502a5,0x393c61dbb9fc29d0,0xe1c0abd8561dbab0,0xac381539dc393726,0xe754e4dc0b93b630,0xedf0e071671af3e2,0xab8d8aae362ab979,0x56e962abbf8aaf76,0x2abbf2dc76ea367d,0xa8b9f6ebde3a8950,0xf36ddabc771f3ddc,0x5bb776f05de3bc77,0x6ef1ddba5b78ee3d,0xdbbef9f6edde3a15,0x76ef1ddbbc771eed,0xdcabc782f05cc1bb,0x782ee3e0bb8578ef,0x1caebc7776f1df8b,0x8d79ee35f28a972e,0xe35d2bbf8b6efdd3,0xbbf77e5ee6f3837d,0xe6f1b86418c6360c,0xa3285742a0d4633a,0x173afbcdec3a1b3e,0xf378c83230e055c5,0x3a176ea04c6c294e,0x85cca8ca329d0994,0x65630e74ca538d79,0xf125dfc4971b125c,0x6c4972f155d2c497,0x7f125df93d03c0f0,0x8020000027f0000,0xb39d4fa20008e75,0x3d809e7160b03c07,0x3ae753c83ca76e07,0x3a073a44ee020080,0x229db9900d39d040,0xb484e24c0001ce,0x81ce8800009ce804,0xa71af5600b8d802e,0x3600b8d80229e00c,0x33802efe24bdd2cb]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x4f3,0x85013ce2c1e07816,0x780b5ecfbc07c44,0xb541a010040001ab,0x5963ac11000,0xa748e14040100452,0x8b320004fe0002d2,0x11800022345e8840,0x201bb00046240252,0xd35a2e35c6b8d71a,0xe35f98c381ae35d2,0xbbf77eefdee95f80,0x80200008001ef001,0xeb2bf10004010162,0x38501016238507ac,0xb3dc9cfbc3810001,0x6002c0f02d216000,0x580b34087c02000,0x2702005816b2cb1,0x381726e844e4d903,0xd8e358e3460b9763,0xa5638d63d170ef74,0xa1404f38b013ce2c,0x1e07816078160784,0xe041e01004000000,0x7bc004bcf3440010,0x40100453af37000,0x1e908c00010e8,0x400005c0094e05c,0x6b8179ee05c6b817,0x1a2fdcbb8171ae05,0xdfbc774e4aa0f79e,0x2809e7160f79c583,0xc059203e20b03c27,0x207060f79e2809e,0x57a0f03c0b016382,0xc0f03d67de270207,0x42080080203ca512,0x6732000000f58460,0x8b4101001e078,0x5c00b8a2c2e05c3b,0x8170ee05d6b8175a,0x2f5cbb8174ae05c3,0xb8774e5d927bf09e,0x9bca4ecdd9ca0b16,0xde972d27bf09e4ad,0x6509e4b0fcfbecb0,0x7cafe4f378a9eca7,0xd4dcbd2522a17d6f,0x4b897fd23bb0e187,0xf3877a2e35c6b8d7,0x1ae35c68bb72ee35,0xd2b8774e479e78be,0x57be7b7e576ae6de,0x702e0dcea97f3f1b,0x3b9f3ef76ea1dd0c,0x1bb39db7acfbddcb,0x817436f39d456e74,0xf7bb773b67df67de,0xe05f5d9c0beb76e5,0x7dc3bcf83eeb60fb,0xad172e5e0fbd983e,0xefddfbdd27584ead,0xd5ac27872ad559ab,0x155eab555aa9532a,0x55f7c2751ea0df7a,0x7d7df09df5a5d4af,0x9ced9b97d6614bb,0xb8779ee35c6bb171,0xa2ddcbbb17b2ec5d,0x88ec891e71e27022,0xf084c10842171c0a,0xa753b5f090270224,0x9189b6a719c0b9c,0x78bce05c28842109,0xc0f0ca3381178421,0x21711946702254ae,0x551884673223381,0x158d83381159c0aa,0x173703dcdb8d736e,0x345ab97736e95cdb,0xd170ee9dcdb8d2e3]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x21084211c42,0xe9721ce3d0e2d084,0x38f471c0b9ccbd77,0x38f438b42118a1cf,0xa1ce3d0e578c7423,0x736e15ce3e11c394,0x38582ee6dce3d8b9,0xde1bd5786f2c68b9,0x7786e95c3bd18eae,0x9de1c2b247048120,0x48120401204bcecc,0x493851501200012,0x90000048120124b8,0xc4000240002d2118,0x40009009270a2,0x48000480414002c,0x906e7172f1c3f1e,0x5f206f1d2d1c3f1c,0x3baf74e466471647,0x16470a470a470a47,0x172766478a871e47,0xa47164716470a45,0xc6470a4717276647,0x8a871e47d6421092,0xf3df470848118491,0x10f8c8e05cfb8f70,0xee3dc3b8f79633dc,0xbb8f74aeedc3b877,0x4e4c0e2dc5b855c2,0xe15c5bb378b1c5c7,0xbd770af9dc2b8b76,0x6fbe3eb8f7d6e15c,0x5bc1782ff5f3bb37,0xae3e51b85776ff5,0xc3bd582af2c66b97,0x82b0ce36b8770ee9,0xc7bc0e741e07acb7,0xc1e52dd0781ef38b,0x7800b00000025e5,0x6a20008020080f29,0x49990000000f4846,0x8a40200002e0,0x4a702e35c0c0f70,0x2e35c0b8d192e5dc,0xba5702efddfbdd2,0x2e2395238b238b70,0xb0448e2dcf0c8e2c,0x8e2c8472a4212c45,0x7ae048421092f210,0x42408c24ac876767,0x3c71ee35c7c0f71,0xee35c8b9771ee95c,0x3bd1786e9c77804f,0x38b013ce2c160781,0xeb2db0781eb3c507,0x84e041e013ce2c04,0x7bc0b00000025e5,0x8620008020080229,0x46990000000f5846,0x89c0200002e0,0x4a702e35c0c0f70,0x2e35c0b8d18ee5dc,0xba5702efddfbdd2,0x8a01004b395002c0,0xd58100001eb3ef13,0x20080b11c283c,0x471602008a9f6640,0xb03c0002d2118,0x22500800b03c0,0xb03de5b227020742,0x9c0804a63cf63,0x8d638d18ae5d8e35,0x8e958f45c3ba726c]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x45f,0x245ee45ea4211799,0x8e7c84772478b07,0x8247e2e7dfe91f89,0x1e0bef2124e753ea,0x1cc909023f173e49,0x410fc5cdb1cfb877,0x9f11dd6bad75b11c,0x70c477b311dc3c75,0x762431a86a0bc750,0xd41e0e9d9c1c5bc1,0x853486a1a73ba73a,0x9e74ecdcea7b712e,0x7f5ad69cabc1d3c1,0xd3957830469ad6b4,0xecf4e168f0754756,0xebe8e3dd7bd770ef,0x55d6bcb7a6375e9c,0x337a6e1de9b87806,0xe9c9cc0401004238,0x50100423850108e1,0x4100105401000010,0x8020004010002080,0x10042000210000,0x2008470a08004020,0x4120009020240b,0xc870a212177a1c6a,0x1e5a206a219a1c6d,0x22dc2b74e49a4211,0xca9084716e8e4477,0x2821084238b70b2b,0x21c0908426894210,0x8e15c2aed941dca1,0xc7b250438f63c563,0x1c8c0f722f2c6db9,0x7722e35c8c2f756f,0x45c3ba71ed238b23,0x8b23852385238b70,0xabb48e2e4ecc8e2d,0xe3c8e148e2c8470,0xa4238b7164911e2a,0x8421092f2384240,0x8c248887c64702e0,0x5c7b8d71ee35c7bc,0xb1b2e5dc7b8d776f,0x45c3ba72340108e2,0xc04238b010040100,0x4058041399010040,0x1000010800000410,0x40101201048010,0x20084000420000,0x8cc0201000120021,0x2175a1c6a1c6a1f9,0xa206a1d2b877a30a,0xdee9128084716021,0x1c58080200802008,0x209c08080211e28,0x8478a0200802008,0x200802484e04040,0x10040481e1201e00,0x42001210800000,0x400004800b0870e8,0x70e875a875a872e8,0x74ae05c3b8774e4b,0xc478a478a4210842,0x381211e091e2c9dc,0xf9f7a174f9e29084,0x78af165e84e876e4,0x239d21df24ac87d7,0x6702f1dc3bcf83ee,0xb60fbad1aae5e0fb,0xb183ee1dd8bb11f1]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x8e,0x2c8e2c8e148e148e,0x148e2e4ecc8e150e,0x3c8e148e2c8470a4,0x2124461682108e14,0x8497908212046124,0x443b32338e3d86b8,0xf71ae3de5b9172ee,0x3dd2b877a2f0dd39,0x380802008020084,0x70a0211c2808020a,0x8020080200802008,0x4772021185808020,0x921300401080000,0x1e10800000400100,0x40481ef3071204e6,0xc0014002521c3a1c,0x3a1f2a1cba215a1d,0x2b1c3bb574e4c442,0x1084772461242508,0x4782fbc84959f7a1,0xcd909a2508477247,0xb7277367defbd82a,0x1ddb837c32821f6c,0x28ed5c3bcf88ef94,0x74b9788eec623bd9,0x88eefdd8bb11f5f7,0xbce2fce16d0b7ade,0x60efbd82b81879c5,0xf9f7d9cebc1b7acf,0x17ce05cde9cae9ca,0xd9c2f9c5d1ddb837,0x236f691aea8e76d6,0x702faed476ae35e7,0xc1f7cb07ddf8e772,0xf07e43c1f77eefde,0xe92691c5b8582247,0x1767724716e78647,0x164211c290849117,0xea08421092f21042,0x408c248887664671,0xc7b8d71f03dc7b8d,0x723035c7ba570ef4,0x5e1ba71c70108e2c,0x4238b0108e54040,0x108c0c0404804120,0x40108e2c0401080,0x2008000004100040,0x1010010ce0100420,0x84000004100,0x14802121c6a207,0xa1c6a1c6a072a219,0xb1e8b9d391e91c5b,0x8b8224238b72a421,0x2c4716e211c5b8b2,0x10842488bed04212,0xcbc48e238b21249f,0xd089110f7c8e078e,0x3d80b8f71ae3dc6b,0x8d71ae3dd2b877a3,0x8dd38f400845fe0,0x211c580847ce0200,0x80211c58080209cf,0x8080211e280845fa,0x20080200845f602,0x802484e7c04010,0x404004339f01004,0x2000005842000002,0x80000ac01290e1d,0xe1d0eb50eb5038d,0x10cd8e1dcfba7293]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x381766e0,0x68ef58c702e6dcfb,0xdf639f6381638154,0xee6dcfb9b776e058,0xfb1c0d28e0ddab9b,0x7774636eed8bb18e,0x6dffb1cdbbb63b97,0x36ebdcdbbb63b97c,0x324dd6be521ee5df,0xba57c2e1dc3ba77,0xc2e1c9c48e2dc5c1,0x1238b238b7164238,0x521092f31f4208e1,0x48e148e2dc2b1d23,0x8b93b3f385438f43,0x8f210849790e3d04,0x239f43912221f191,0xc0f1c7c0f71ee35c,0x7b8d21ae5dc7ba57,0xef45c3ba724a210,0x8e2df3c112385238,0x57ce470a42488c6d,0x4238b2385238523,0x852124a950823852,0x38bd3c12395a3c32,0x3952385238bd2392,0x395a38f23959110f,0x3494e3bd81ee35e5,0xbbd632ef485bbd74,0xae1de8bc974e4f6e,0x2dc5b857eee15c2b,0x8b766f158bb8f70a,0xe15c2b85716ecd51,0xb8f71ee15c5b1572,0xaf0dcabb370ae3e7,0x3b85776f5dfcc0f7,0x1af2d89b977f2e95,0xc3bd170ee9c7becf,0xc6d0783085a0e16c,0xf15dcc7183b3b3b9,0x639f773073f0b41c,0x2d9c2c2ca858e7e1,0x6d311d395d6a8ed6,0xe160e161070ac77,0x7063bb75ef5d8f5d,0xd7bab926eb5f2909,0x72eeadd2bab70eea,0xdc3b8774e4da0211,0xc580847160200802,0x1187808080086239,0xeb8080211c580802,0x80211c58080b00,0x8021004000800008,0x6238000000010800,0x4000052108487,0x1a870e871a871a87,0x2e874ac7a2e70e49,0x211c5808470a02,0x80200802008623,0x998c202008020080,0x2008478a02009678,0xa020080200802008,0x20090311cf80000,0x16108000004000,0x561094875a870e8,0x75a87ca872e874ac,0x75ae7dc392f11e2b,0xff85247fe4210842,0x39f8c2f6c847de47,0xb6478247724836ee,0x63891e2c20dbb923,0xff2108493a153e87,0x3242408c24a087e2,0xe6d8e7dd6bcf8eae,0xc5d6be58eae5e6fb,0xd98eaeb63abb1247]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x23ef7de42108e0,0x5f690845ea424bd0,0x9dedc3943a123b92,0x3b97e31c48ee48f1,0x64ee7cecde2ab743,0xbb74306c84d12849,0x590f5ece05dbbed7,0x9f07df2bed762495,0xcbbed7b2fb5c3bb1,0x762486478245ee46,0x8aee5a191e2b9f68,0x247b647defbc8cfc,0x8423812108424bca,0xd50e648481184959,0x63ece05cfbad75a,0xe1e25bad75a48dcb,0xbb17b2e1dc3bb176,0x23d84233f233966e,0x46624a3272108477,0x2467a42495dab343,0x9b213443e74211dc,0x91ede9e091edd1dd,0x91f0cb4831baa3b5,0x70ef3dd6be524247,0xdc3b87762f65c3b8,0x770ee9c82c8fbc8b,0xdc8ee48f158cec8e,0xe484233966e42308,0x422f32124ae558a1,0xcc909047e4610dfc,0xa083170639f66acc,0xdc3b8775af948eb9,0x7762f65c3b87762e,0xc4780842331211e2,0xbc56108423b9211d,0xc9197cacabd09848,0x47b64772465ba250,0x9283b943bb849dcc,0x1dca1ddc057c2c80,0xaeae66bad7ca46dc,0xbbab98eeadd8bab7,0xeec5d890591ed91,0xe2919591e2b81776,0x478a42108478af15,0xc090842125e55a87,0x3242408c24ac8813,0x6702e7dddb29776f,0x3dd6be5232e5dddb,0xd9776e1e2eba71cb,0x702fb5c0d193b18e,0x5cfc617b7473ec7,0x2c702aad39b9f73,0x6eedc0b256529470,0x6ed4deb9b7774646,0xeed90b18e6dffbb5,0x736eed8ee5cdbaf7,0xfee6dddb1dcbe192,0x6eb5f291772ef85e,0xcbe170ee1dd3be17,0xe50e47de47b6478,0x2477247feee63891,0xe290842108e7e30b,0xdb21084938355287,0x3242408c24a08772,0xe6d8e7dfebb175af,0x3dd6be57fae5e2eb,0xd97faeb5febb11e1]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x8471642108e,0x5f690842125e84e,0x873647724772fc63,0x891dc91e2c9dcf9d,0x9bc556e8776e6e0d,0x909a25092b21ebd9,0xc0bb57daf3e0fbe5,0x7daec498b977daf6,0x5f6b87762ec48700,0x4238b0108e2c0401,0x423c501004b3c5,0x104e04040108e2c,0x401004010041381,0x100420080200802,0x967b6270202000,0x121080000040,0x560094875a870,0xe870e875a872e874,0xae05c3b9f74e4ea4,0x716f1614915e91e0,0x917e91adbb96b247,0x8b67b6ee48af5c0b,0x5723db23ef716423,0x552108e048421092,0xf2c3439921204612,0x564193b38173eeb5,0xd6b87896eb5d692f,0x72f0ae19b8770ee1,0xdd3929108e548470,0xa472a463ab210847,0x7247de424acfbd0e,0x6c84d128423b923d,0xb83b923db63bb23e,0x19410eee0c76aead,0xe7bad7ca4b5cbbab,0x70eeadecbab70ee1,0xdd38fa0084716021,0x1c28080200802009,0x678a020980200802,0x8470a020080209,0x8020080200840100,0x4012426008001000,0x2c210000b00402,0x2b004a4353438,0x7438743cb440d43a,0x5638773ee9c9448e,0x15e2c1121f523ef2,0x2fd23b923c583b97,0x7243eac6a2477242,0x11a7b952108c2108,0xbec8492c75828732,0x424120918438b282,0xc8c18e7da6b4b70,0xee1dd6bcb257035d,0x8ba570ee1dd8bb12,0x462108f9c84238b6,0x108423b9211dc91a,0x4cacafd098c8423b,0x92347d12849410ee,0xe127730772877701,0x5f0b202bab99aeb5,0xf292972eeae63bab,0x762eadc3bb17623d,0xe4716f161491e291,0xed91e291dc91e2d9,0xe2bb923c5702eec8,0xf14842108f15c291,0xc090842125e79a87,0x3242408c24ac8813,0x6702e7dddb8d776f,0x3dc6be524ee5dddc,0x33776e1e2eba7231]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x238b23,0x8b238b2108424bd0,0x9df7a38470a47164,0x70a47172767e7de8,0x71fc71e421092767,0xe4708473ae75ccb9,0xd9110f8c8e05c0b8,0xf7aae3dc6b8f71a4,0xfdcbb8f74b07e2db,0xbf7ba45602008021,0x1e2808673e020084,0x7160200802008270,0x2020080200802008,0x200921381010000,0x908400000200,0x2b004a43ad4387,0x438743ad439743a5,0x702e1dcfba720d01,0x40108e14040105,0x401004010040108d,0x3c0423b90108f140,0x40100490a8020000,0x2008000010108000,0x82000802020020,0x9c0808000a001290,0xe1d0e1d0f9504ed0,0xe1d0e968e1ddaba7,0x248211aa908e15ca,0x91c291c5b9582247,0xce4d11afd1de9084,0x238523852124b256,0x2a1842688e568423,0x85238bd3c123dba3,0xbb23959110e44947,0x6aef5eabad796ef4,0x9cbbd70eef5d2b87,0x7a2e1dd392a80802,0x80209802008020,0x8470a0200826008,0x200802008020080,0x2484c01000200000,0x5842000160080400,0x56009486ba870e8,0x70e87ca872e874ac,0x70ee7dd38fa10847,0x2a4211c5b8523852,0x38b70b0a64477282,0x108470a42385238b,0x9590e0484716470a,0x472ba25092838543,0x8f849d9c1dca1c7b,0x1c8b202b9181ee45,0xe593772ee46cab91,0x71aeae79b8774e49,0x4e05f6b8163ab631,0xc0b1c0bbb736e663,0xbdb736e3dc0b8b7,0x770a68e7d8e058e0,0x5cfb99736e3dc0b8,0xf65294706ed4e3b9,0xb777472aeee08b18,0xe6dffb9b736e3d8e,0x15cdbaf776e6dddb,0x1dcbe1926eb5f293,0x572ef85d2be1922e,0x1dd3be170e5c8020,0x8020080211e2808,0x200802008020086,0x239f70a020080200,0x8020080248ce7c04,0x2c2100000,0x80000ac21290e1d,0xeb50eb50f950e5d,0xe958eb5cfb87201]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0xb0,0x2c0802c0241c58a8,0x800008400000090,0x77209009070a2000,0x16000005ae090082,0x50000800808411e8,0x820400004804140,0x266048c728dae8e,0x1dd6bcba40da3a5a,0x3d1a38775ee9c8fe,0x8ea3c36519463517,0x6e70ae0dc7b1c5d,0x1d473345aaea5ce0,0xdc7b9c7d294a3837,0x3957c6e0de1d1cab,0xc38234a3837b6e70,0x6e3e8e15c1b99706,0xe3e8ee60cc0f71af,0x2e0cb977fae95c3b,0xd1832e9e0cb6f276,0x108e2c04238b010,0x8e14040108db4040,0x4804120040108e2c,0x401004058041380,0x4010802100000082,0x400000108000,0x5802010001480212,0x1c6a1b3a1c6a1c6a,0x206a1d2b1e8b9d39,0x1ea1dea1c8a1dea1,0xc8d1b5a1c8b83832,0x87228421c8b91423,0x8869ae421c2b911e,0x68438f4238b4dce7,0x3914385422892d0e,0xd0e450e55c8c3fe,0x21cf5d0e722872ae,0xdccb9c8d1b4b9c8,0xd1e19243bd6ceef6,0x1abfb722ef5c8beb,0x6a6d2de4b9172251,0xdeabbd722c0577ae,0xb5cab453abc37930,0x55c8b8d77aef526a,0x4977b065de9cb77b,0xa61a9a177af24ca,0xbbd792fe5debf72e,0xb06de4bf96cad8de,0x4b8d8330f4a248e2,0xc8e2c8e2c8470a42,0x12446928211c291c,0x591c5b855da47172,0x767e59e871fc71e4,0x211c5b8524bc8e10,0x891c8e6492221f19,0x1c0b8171f03dc7b8,0xd71ee34a2b9771ee,0x95c3bd1856f74900,0x84238b7cf0448e14,0x8e15f39084911a3a,0x847164716423852,0x124b35082385238b,0xd3b92395a3c32395,0x238b26922928472b,0x2221e6929c77b03d,0xc6bcb77ad85de943,0x77ae95c3bd1792e9,0xc912d683c1841c2d,0x9e2bb98e30b3b383,0xc5b3b9642108385b,0x2cf83b9b42cb2d89,0x974e574e5616d243,0xd535070b070ac777,0x15c8c1d9c18eee0,0xc80b185d5ccd75af,0x94a0b97756e1dd5b,0xa5756e1dc3ba7266]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x84211c2,0x91c291c5909223c1,0x4108472a470a4716,0x424ac84109a25084,0x70a47172766472a8,0x71e472b2221e6929,0xc722f55c8bcb77ae,0x5dc8b79722e95e9b,0xd1792e9c7f08e148,0xe2e4ecc8e2d0e3c8,0xe2c8e2dc591c2908,0x4911ada08421092f,0x21042408c24ac87c,0x68703c71ee35c7c0,0xf71ee34aab9771f0,0xbdc3bd170ee9c720,0x842395211c291c59,0x1c291c5c88ee5042,0x108e148e2c8e148e,0x2e5643812385238b,0x23852395d128493b,0x32385438f238593b,0x383b9438f6391631,0xc8c0f722f2ca9b97,0x722e35c8b8d75767,0xe15ba725a716e2dc,0x2b716dae15c5bb37,0x8ad65c7b0f70ac0d,0xc2b8b766b6dc7a67,0x70addd279f93c273,0x5d9bb971e65dbabb,0xb2c6e3607b8d7965,0x45cbb8d85ee1de8b,0x8774e3de87be8439,0x14211c702d5dce7a,0xee71e871684211c7,0x2e738f738f438b4,0x21d7b9d4b9ce3d0e,0x57887423439c7c23,0x32e870aebdccb9c7,0xb1dcbc381ef0de59,0x4f72ef0dd2b877a2,0xe1dd3bc36e649842,0x385238572adc4922,0x39543912108470a4,0x2125642084d12842,0x12447b682488871e,0x4671c8bd5722e34a,0x6b97722e35c8d457,0xef45c3ba71b1238,0xb238b238b2108e54,0x84911f7a08470a47,0xa470a4717276647,0x16871e470a470a42,0x125e42084811c491,0x10f8c8e078e3deab,0x8f71ae3dc694b72e,0xe3e19c1f7a2e1dd3,0x906908f6c8e2c8f1,0x5edc71211ed91f89,0x2cf148f6dc0bed21,0x1c591c5908424bcb,0x650e6c8e548e548e,0x148e2dc0bbb23952,0x134f6c9424ac87af,0x6702ed5f6bcf75af,0x95f6b87292e5df6c,0x877dae1dc3ba7267]) = true := by decide +kernel
theorem c200 : R 200 2 (p64 [0x1e717e7,0x8af1638fbcf16d6b,0x7acf17cf7de2ab77,0x2eeede717e7df06,0xff670b670be716e0,0x5ddb9971f673b6f5,0x9e2fa13b817336f4,0x129c0fdb1cdd9e2d,0x9e2b818136703025,0xcfbff776f3dddb87,0x83ef94adb97776e9,0x5ddb8770ee9cb1de,0xfbdf56eecdd9d377,0x8af15e2bdf813275,0xe2bb384edf5bdbc5,0x7bf02604bdb7e2f1,0x5d9bd77aef15d9bf,0xf77702673bc593af,0x55c3bd189ef2cacb,0x9793ae95c3ba71fa]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))))) (appendSafe (appendSafe (appendSafe (cs c104) (appendSafe (cs c112) (cs c120))) (appendSafe (cs c128) (appendSafe (cs c136) (cs c144)))) (appendSafe (appendSafe (cs c152) (appendSafe (cs c160) (cs c168))) (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (cs c200))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk book p11u2d1 p11u2d2 202 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem c0 : R 0 8 (p64 [0x7443,0xf9fb47a94d699a94,0x167ecd487d3f66a5,0x1887b0f2774d4a73,0x52a6a529a733529c,0xd39a670ee8d4d29f,0xb48282d699fb47a8,0xc5208750e67ed209,0xfb3f68c4fda413ba,0x9055ba6746274532,0x9d13ce7fcd09e934,0x277d6599b5960356,0x59b93827956b99b3,0xd38e71cf08713c2,0x71cf79cd4fe7bd26,0x9c70dea1c369eb42,0x2785339e138e7bd4,0xb9ef50e71d4a9eb5,0x1678533a314ce7bd,0x26a6748285d339d5,0x416934f5aed3aa6f,0xd0b9eb452a35319a,0x13c6c7cef80b356c,0x7d23b2f60ec7cd09,0x9b376596664cc9a9,0x3526a50599944a6a,0x4cc9e139a9fcd29c,0xf3526a4d4a533321,0xacd4a7f3327854b9,0xa50d27ec3399947a,0x7eccca314627d518,0x9bf5026a5059d541,0x6934dfa813526fcd,0xfa0f3d29f4fc8093,0x5683d5da0f372cbd,0x5dabb376580adc32,0xa0d0c6ac43085f58,0x293560afb452a1d7,0x685d0b6a1d86ae70,0xb299561a65582995,0x62a6561aa04d09e9,0x34277c039ab33679,0x4cd9bb7866e470cc,0xc9993526a4d4a0b3,0x32894d49993c2734,0x2b9a534a6a4d29a9,0x4a6665129a933278,0x42a9a534a94cfda0,0xf3328f4fd99957a7,0x44ee9d13aa9fcd4a,0xb3aa6a4faa0b4ca,0xaf4ffa0f3d26852c,0xad735683ccda0f37,0x2704f2ad733656a8,0x4299bf0a26fce79,0xbf39ea04faa113ea,0x834e784f50213425,0xa5b37e8ccdfa3309,0x2a24faa2946611cd,0xf9e73ce114f3a173,0xce7d5069e7482a05,0x699bf37e7d562abd,0x3ea8a4dfa0b42eb1,0x56199b3c6704fc80,0x5356cc54db3154a6,0x6cddb313365d87fc,0x219ff3d66fce7a01,0x4167ad069f50820f,0xd179eb3fe7ad2da3,0x346694cf5a2942e0,0xf5459eb3ce7fd00a,0x633fe9050b9ff45e,0x7fcdfa0b41eb4cff,0xa0b42e6fcfaa653f,0xe85d62ac33427a4d,0xa596a66ad989b96,0xa666ce09e56a666c,0xb2c1d83906e6ac1a,0xa210660c41782d05,0x60a5288273420941,0x1821356ba40f81d0,0x360640b8155e2b5d,0x1f813342b2cd5acb,0x77a04407acb356c4,0x4d5acb01a02c04ad,0x700eb5d6b9a1596f,0x402b535ae684018,0x15ae6858899b2aa]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x71ce39,0xe121a784e39ef39a,0x9fcf7a4d38e42d43,0x9093d68bcf0a673c,0x271d4bac750e7ad4,0x59e138e8c5189ef4,0x9a99d20a875a685d,0x339ef3c27bd439e1,0x4167ad769e137e85,0xcf5a2951a98ccd9e,0x963e77c0c9ab63e9,0x1d9799b63e66ccd9,0xbb2e159289483905,0x59240c808ff1fa3e,0xd4b8f91ee3d4798f,0x11de3b4758e94a6a,0x5d05ac90d639c728,0xe3452a5c70a97592,0xa5d63a8746632c62,0xac914a28c488830e,0xea5d4ba330ba1551,0x983d34278cd09a13,0x426840b9ab3426e4,0xe99d33a67c4b58d1,0x9a334a37cd29a33d,0x63746d9d73ba75d0,0x69a31b26950f9a53,0x467ad19a354c6b54,0xd29a313a87d35a35,0x3ae8350fa413d669,0x4eb85b34a75d149a,0x54a6125459d74529,0x6c6b9a13d2bc4ef8,0x15356bc5239d34de,0x8fcddaf147e56a68,0xd12a0d5a668d1e9a,0x51aa694d18d31a2a,0x24678cd3ae68cd2a,0x4134694d19a29416,0xb4cd1a255129fcd1,0xa2934a68d19a5551,0x632d1aa635aa96cd,0x2a8934a75cd2a8b0,0xd2a2d439a54a6a24,0xf59a13d2bc4d09a1,0x6aebc4d59a137266,0xcf2af15d65d8664c,0xc9a93526a4cc9a94,0x16665129e139a324,0xd29a93526a4d4999,0x35282ccc8c73c231,0x4d2a5b3f68f524a3,0x13f67d4fd9e13f66,0x95069fb3c2934ea8,0xc334a834dfa0f37e,0x79d079e934277d65,0x9ab41e6e5079a157,0x6ecd1f9bb2b51822,0xfc5e8bb1722dc5aa,0x311662c518a4d15e,0x89456ad315684454,0xaff46229d188a514,0x68c5268a113e2754,0x4a314628c520a654,0x2e8c518a31462935,0x18a0b3ce1655e9e7,0x8a85cf3a0d42e98,0xccd9e938277c0880,0xf5766e4cd9e53366,0x6ccd9bb2ec136264,0xfda3d35225cfd9a9,0x3f66a51889512677,0x4d4a7352a6a529a7,0x335294d39a734622,0x450f9a53f682cfda,0x3d3ba944fda413f6,0x7ed18a414ca774fd,0xa414ce8c4e8a653a,0x279cff9a13d2684e,0xfacb11eb2cd5acb5,0x3666ccdad7376596,0x774469dd3ae7d509,0xa11116225169d745,0xa834eba253ba75c4,0x388542e20d359d74,0x5a834eba293ea775,0xb9dd3ba9055ba17,0x3ea845619dd42283,0x4eea0b42e8bd08a0,0xd45e98cd09e93427,0x7d889ab3426e4cd9,0xe56226ed888812b5]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x7bd4a96d20a5acb,0x496712e734b29d94,0x4a73cb196141a7bc,0xaf95d2b6734ac957,0x2aa734a99d92a273,0x563a7f39e4fc9993,0x125a484e691339a3,0xe47b8dd19e734f78,0xb312a22c3d9cd39a,0x73c309cd39e104cd,0x99b33666ce09f905,0xa6acd09b933666cc,0xd9bb30d29e534a59,0x4928e514a1941256,0x47d3f9114fe3d479,0x8db19a325618b112,0x62243ca7f4fea042,0xf8575020fccd9e33,0x827e4159ab38a7b4,0xcd99b38a714738d1,0xa29346695079a534,0xa68cf59cf27e75d5,0x8a9134a75cd29a33,0xd63c4eb9d73ae834,0xd193d34a68c559dd,0x45a774eba0d3a24e,0xd069393d6694ebac,0x134a75d069a54167,0xd5179d741a6fc9ba,0x51446684ef829356,0x944dc99b3ca66cdd,0xa513425c27454a99,0x947a6a5209994166,0xa506a0b5a666512a,0x114fe665069a526a,0x6a4cc9a933284c99,0x9313aeac5489a933,0x2804ffa2f1de774d,0x19a9352844d49d73,0x52844e79a549a695,0x89eb4a266cd09e9,0x34277d289ab58a6e,0x4e09e54a266cb2cc,0xc9993526a4d4a0b3,0x324bcd49993c24b4,0x959a53529cd20a95,0x352664f0a9734a69,0x4d49991529cceea7,0x335282ccca3d3c29,0x354b92934a834e8a,0xf3c26a4d2a29352,0x12cff9a13d2ba4ef,0x821356ba51fae937,0x274d37a3f3e256a6,0x651299924e9cc929,0xa933248cd49995fe,0x4848f9d73326a505,0x99944abfc8e9994a,0x675d289994a69cd2,0xa954e69cd338e14,0x3e68cd49a95fe6a5,0x299d735299cd49a5,0x50e6952d9eb3427a,0x5749a13426857481,0xf5d291ccd9e55e26,0xecb2ccc99935246c,0xd49193326a505999,0x22e784e6a7f34a80,0x4d4a73332a55299e,0x152e695199a93326,0xa505a734828c5398,0x874e6784d4a7f34a,0x8a4d49e150e7553f,0x9a545296d63a0f63,0x66fd2d9a13d2ba4e,0xf81d356ba523ae93,0x42cbd37a3f3765c2,0x67d1299f44a67ccf,0x99922a664cf9c722,0x6444d19ff332904c,0xfa2538e9fccf86b3,0x4643ccfa253329cc,0xcca954a671d649a3,0x4aa664cf8a74e621,0x5399c733268d7399,0x94668ccd09e969e6,0x85a79a10366ada79,0xb93367951f9f12b5]) = true := by decide +kernel
theorem c24 : R 24 7 (p64 [0x33e8f51e999,0x352664cf9c73de57,0xcd1a2934a6653999,0x933e71d649a334a6,0x65059a941694d699,0x9941667d129c749a,0x7bd2699332268d06,0x9a5452664cf8c113,0x6774e89c733268d5,0xb9994027fd149e96,0x9e77d149a10766ad,0x149b9336794cd9bb,0x2ec33263ccf92733,0x2634c598933e894e,0x3a7f33e414d19873,0x3e8f4cfa3d47a664,0xc297b33267ce395d,0x2b668c9a99924a66,0x4cf9c720668c6a99,0x933e2fc4c88d0fe7,0x1ccc9a30ca664298,0x43342684d0a23342,0x6841c9ab3426e4cd,0x9e53366ecb58cc99,0x930a6a505a0b3529,0x4cc9e139a564d2a,0xf3526a4d49a9416,0x664c19a933278480,0x9a534a6a4cc8bd3f,0x6774fd9a94166651,0xe9e149a814c09a54,0x1a7ed079e1352695,0x69a937e7fd079e9,0x34277c1b9ab41e68,0x5079b9336794cd9b,0xb2d6352a54cc9273,0x5282ccca252fe9fc,0xcc8973ae5f4cca0b,0x3525ecd4a0b4166a,0x4cc9e12ae554d299,0x93526649191b22a4,0x347f8df3466a4d48,0xbb1726a4eb9a90fa,0x1c4d49a50c66a428,0x9eb2f25dcd09a134,0x277c1aa213426e4c,0xd9e53366ecb58cc9,0x99352904d499944a,0x894f09cd2a6694d4,0x9a93526a48c99935,0x282ccc9753c23f4d,0x28d3352664d4a0b3,0xf65cc5b9fb3ea7ec,0xf09a934a834d49e1,0x49a754b89a541a6f,0xd079bf37e83d119a,0x13be0ccd5a0f3728,0x3cd099b3ca66cdd9,0x6599f52a67d12999,0x41667d129c74fe67,0xd129a341a67d1299,0xf33e664cc99944a8,0x94e39d92a268ccc9,0x99332664cf9c71f6,0x68c6899933e2d4d4,0xa1335271ccc9a35f,0x6664e79cf41a6850,0x69e934277c189ab4,0x1a684cd9e53366ec,0xad4e39c73c2784f0,0x9c739ab1d3f9eb42,0x67857f9e138e7bd4,0xb9ef49a71cb79eb5,0x12784e3a314627bd,0x26a3b482845189ef,0x3c27bd269e14167a,0xd589e137e7d4f5a0,0xd3ea98d319e93427,0x7c179ab4c66e5979,0xe54c6684cd9bb2aa]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk book p11u2d0 p11u2d1 31 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem c0 : R 0 1 (p64 [0xf43b0e4370d4330c,0x42f0b42b0a427094,0x230841f0741b0641,0x79a41504c1103c0d,0x2dd702407014031,0x2c9312c890045512,0xc631148f114651b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [15, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723148886294742050 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127896__k14

open PEqualNP.Outside.V_meta_127896__k14 in
theorem PEqualNP.Outside.V_meta_127896__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723148886294742050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723148886294742050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  refine ⟨upper14, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h10 : b ≤ 10
  · apply ExactFront.close10u3
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
  ·
    apply ExactFront.close11u2
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
